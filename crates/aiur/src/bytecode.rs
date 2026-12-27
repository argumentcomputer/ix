//! Execution-only interchange format and its one-time validation/linking pass.
use crate::{
  field::{FieldBackend, NativeField, PrimeField, PrimeField64, Word},
  value::IoType,
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

mod dead_code;

pub const VERSION: u32 = 2;

fn default_runtime_check() -> bool {
  true
}

fn is_false(v: &bool) -> bool {
  !*v
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Type {
  Field,
  Tuple { items: Vec<Type> },
  Ptr { target: Box<Type> },
  MutPtr { target: Box<Type> },
  MutSlice { target: Box<Type> },
  Enum { name: String },
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Constructor {
  pub name: String,
  pub fields: Vec<Type>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Enum {
  pub name: String,
  pub constructors: Vec<Constructor>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Binary {
  Add,
  Sub,
  Mul,
  Div,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub enum Instruction<F = u64> {
  Literal {
    dest: usize,
    value: F,
  },
  Copy {
    dest: Vec<usize>,
    source: Vec<usize>,
  },
  Neg {
    dest: usize,
    source: usize,
  },
  Binary {
    dest: usize,
    operator: Binary,
    left: usize,
    right: usize,
  },
  Guard {
    tests: Vec<(usize, F)>,
    message: String,
  },
  Branch {
    tests: Vec<(usize, F)>,
    otherwise: usize,
  },
  Jump {
    target: usize,
  },
  Call {
    function: usize,
    args: Vec<usize>,
    dest: Vec<usize>,
  },
  Store {
    r#type: Type,
    value: Vec<usize>,
    dest: usize,
  },
  Load {
    r#type: Type,
    pointer: usize,
    dest: Vec<usize>,
  },
  Hint {
    #[serde(default)]
    channel: String,
    r#type: Type,
    key_type: Type,
    key: Vec<usize>,
    dest: Vec<usize>,
  },
  AssertEq {
    left: Vec<usize>,
    right: Vec<usize>,
    message: Option<String>,
    #[serde(default = "default_runtime_check")]
    runtime_check: bool,
  },
  Ret {
    value: Vec<usize>,
  },
  Fail {
    message: String,
  },
  PtrEq {
    dest: usize,
    left: usize,
    right: usize,
  },
  Alloc {
    r#type: Type,
    values: Vec<usize>,
    dest: usize,
  },
  Read {
    r#type: Type,
    pointer: usize,
    dest: Vec<usize>,
  },
  Write {
    r#type: Type,
    pointer: usize,
    values: Vec<usize>,
  },
  MutPtrEq {
    dest: usize,
    left: usize,
    right: usize,
  },
  AllocSlice {
    r#type: Type,
    init: Vec<usize>,
    len: usize,
    dest: Vec<usize>,
  },
  SliceLen {
    r#type: Type,
    slice: Vec<usize>,
    dest: usize,
  },
  SliceRead {
    r#type: Type,
    slice: Vec<usize>,
    index: usize,
    dest: Vec<usize>,
  },
  SliceWrite {
    r#type: Type,
    slice: Vec<usize>,
    index: usize,
    values: Vec<usize>,
  },
  SliceSub {
    r#type: Type,
    slice: Vec<usize>,
    start: usize,
    len: usize,
    dest: Vec<usize>,
  },
}

impl<W> Instruction<W> {
  fn map_constants<F>(self, f: impl Fn(W) -> F) -> Instruction<F> {
    match self {
      Self::Literal { dest, value } => {
        Instruction::Literal { dest, value: f(value) }
      },
      Self::Copy { dest, source } => Instruction::Copy { dest, source },
      Self::Neg { dest, source } => Instruction::Neg { dest, source },
      Self::Binary { dest, operator, left, right } => {
        Instruction::Binary { dest, operator, left, right }
      },
      Self::Guard { tests, message } => Instruction::Guard {
        tests: tests.into_iter().map(|(r, v)| (r, f(v))).collect(),
        message,
      },
      Self::Branch { tests, otherwise } => Instruction::Branch {
        tests: tests.into_iter().map(|(r, v)| (r, f(v))).collect(),
        otherwise,
      },
      Self::Jump { target } => Instruction::Jump { target },
      Self::Call { function, args, dest } => {
        Instruction::Call { function, args, dest }
      },
      Self::Store { r#type, value, dest } => {
        Instruction::Store { r#type, value, dest }
      },
      Self::Load { r#type, pointer, dest } => {
        Instruction::Load { r#type, pointer, dest }
      },
      Self::Hint { channel, r#type, key_type, key, dest } => {
        Instruction::Hint { channel, r#type, key_type, key, dest }
      },
      Self::AssertEq { left, right, message, runtime_check } => {
        Instruction::AssertEq { left, right, message, runtime_check }
      },
      Self::Ret { value } => Instruction::Ret { value },
      Self::Fail { message } => Instruction::Fail { message },
      Self::PtrEq { dest, left, right } => {
        Instruction::PtrEq { dest, left, right }
      },
      Self::Alloc { r#type, values, dest } => {
        Instruction::Alloc { r#type, values, dest }
      },
      Self::Read { r#type, pointer, dest } => {
        Instruction::Read { r#type, pointer, dest }
      },
      Self::Write { r#type, pointer, values } => {
        Instruction::Write { r#type, pointer, values }
      },
      Self::MutPtrEq { dest, left, right } => {
        Instruction::MutPtrEq { dest, left, right }
      },
      Self::AllocSlice { r#type, init, len, dest } => {
        Instruction::AllocSlice { r#type, init, len, dest }
      },
      Self::SliceLen { r#type, slice, dest } => {
        Instruction::SliceLen { r#type, slice, dest }
      },
      Self::SliceRead { r#type, slice, index, dest } => {
        Instruction::SliceRead { r#type, slice, index, dest }
      },
      Self::SliceWrite { r#type, slice, index, values } => {
        Instruction::SliceWrite { r#type, slice, index, values }
      },
      Self::SliceSub { r#type, slice, start, len, dest } => {
        Instruction::SliceSub { r#type, slice, start, len, dest }
      },
    }
  }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Function<F = u64> {
  pub name: String,
  pub params: Vec<Type>,
  pub result: Type,
  pub registers: usize,
  pub code: Vec<Instruction<F>>,
  #[serde(default, skip_serializing_if = "std::ops::Not::not")]
  pub is_mutable: bool,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Table<F = u64> {
  pub name: String,
  pub r#type: Type,
  pub rows: Vec<Vec<F>>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Map {
  pub name: String,
  pub params: Vec<Type>,
  pub result: Type,
  pub input: usize,
  pub output: usize,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Entry {
  pub name: String,
  pub function: usize,
  /// Only entrypoints retain source IO descriptions.
  pub inputs: Vec<IoType>,
  /// None means the result contains a pointer or opaque type.
  pub output: Option<IoType>,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Program<F = u64> {
  pub version: u32,
  pub modulus: F,
  #[serde(default, skip_serializing_if = "is_false")]
  pub no_memoize: bool,
  pub functions: Vec<Function<F>>,
  pub enums: Vec<Enum>,
  pub tables: Vec<Table<F>>,
  pub maps: Vec<Map>,
  pub entries: Vec<Entry>,
}

#[derive(Clone, Debug)]
pub(crate) enum Layout {
  Field,
  Pointer,
  MutPointer,
  MutSlice,
  Tuple {
    items: Vec<Layout>,
    width: usize,
    shape_checks: bool,
    /// When `shape_checks` is true and exactly one tuple item requires shape
    /// checks, stores `(item_index, word_offset)` so validation jumps straight
    /// to that item without scanning every sibling.
    single_check: Option<(usize, usize)>,
  },
  Enum {
    constructors: Vec<Layout>,
    payload: usize,
    shape_checks: bool,
    /// When this is a multi-constructor enum whose constructors all have
    /// `shape_checks == false`, stores each constructor's flat payload width
    /// so validation runs non-recursively without walking `constructors`.
    flat_widths: Option<Box<[usize]>>,
  },
}
impl Layout {
  pub(crate) fn width(&self) -> usize {
    match self {
      Self::Field | Self::Pointer | Self::MutPointer => 1,
      Self::MutSlice => 2,
      Self::Tuple { width, .. } => *width,
      Self::Enum { constructors, payload, .. } => {
        payload + usize::from(constructors.len() > 1)
      },
    }
  }
  pub(crate) fn pointer_free(&self) -> bool {
    match self {
      Self::Field => true,
      Self::Pointer | Self::MutPointer | Self::MutSlice => false,
      Self::Tuple { items, .. } => items.iter().all(Self::pointer_free),
      Self::Enum { constructors, .. } => {
        constructors.iter().all(Self::pointer_free)
      },
    }
  }
  /// Whether each word of a value of this layout may hold a mutable pointer
  /// (`Type::MutPtr`) or mutable slice handle (`Type::MutSlice`), used by
  /// static validation to forbid `AssertEq` on mutable pointers/slices.
  pub(crate) fn mut_ptr_words(&self, out: &mut Vec<bool>) {
    match self {
      Self::Field | Self::Pointer => out.push(false),
      Self::MutPointer => out.push(true),
      Self::MutSlice => {
        out.push(true);
        out.push(true);
      },
      Self::Tuple { items, .. } => {
        for item in items {
          item.mut_ptr_words(out);
        }
      },
      Self::Enum { constructors, payload, .. } => {
        if constructors.len() > 1 {
          out.push(false);
        }
        let start = out.len();
        out.resize(start + payload, false);
        let mut words = vec![];
        for constructor in constructors {
          words.clear();
          constructor.mut_ptr_words(&mut words);
          for (out, &is_mut_ptr) in out[start..].iter_mut().zip(&words) {
            *out |= is_mut_ptr;
          }
        }
      },
    }
  }
  /// Whether each word of a value of this layout is always below 2^32:
  /// pointers (ROM/RAM addresses, below [`crate::budget::MAX_ROWS`]), enum tags,
  /// and enum payload words that every constructor fills with one of those
  /// or pads with zero. Values breaking this are not values of the layout.
  pub(crate) fn narrow_words(&self, out: &mut Vec<bool>) {
    match self {
      Self::Field => out.push(false),
      Self::Pointer | Self::MutPointer => out.push(true),
      Self::MutSlice => {
        out.push(false);
        out.push(false);
      },
      Self::Tuple { items, .. } => {
        for item in items {
          item.narrow_words(out);
        }
      },
      Self::Enum { constructors, payload, .. } => {
        if constructors.len() > 1 {
          out.push(true);
        }
        let start = out.len();
        out.resize(start + payload, true);
        let mut words = vec![];
        for constructor in constructors {
          words.clear();
          constructor.narrow_words(&mut words);
          for (out, &narrow) in out[start..].iter_mut().zip(&words) {
            *out &= narrow;
          }
        }
      },
    }
  }
  #[inline]
  pub(crate) fn has_shape_checks(&self) -> bool {
    match self {
      Self::Field | Self::Pointer | Self::MutPointer | Self::MutSlice => false,
      Self::Tuple { shape_checks, .. } | Self::Enum { shape_checks, .. } => {
        *shape_checks
      },
    }
  }
  pub(crate) fn validate<B: FieldBackend>(
    &self,
    words: &[B::Element],
    field: B,
  ) -> Result<(), String> {
    if words.len() != self.width() || words.iter().any(|v| !field.valid(*v)) {
      return Err("incorrect value width or noncanonical field element".into());
    }
    self.validate_shape(words, field)
  }

  // Width and canonicality were checked once over the whole value. Recursion
  // only checks constructor tags and padding; it must not rescan every word.
  #[inline(always)]
  fn validate_flat_enum<B: FieldBackend>(
    widths: &[usize],
    words: &[B::Element],
    field: B,
  ) -> Result<(), String> {
    let tag = field
      .try_to_u64(words[0])
      .ok()
      .and_then(|word| usize::try_from(word).ok())
      .ok_or("enum tag too large")?;
    let Some(&ctor_width) = widths.get(tag) else {
      return Err("invalid enum tag".into());
    };
    let pad_start = 1 + ctor_width;
    if pad_start < words.len() {
      let zero = field.zero();
      for &v in &words[pad_start..] {
        if v != zero {
          return Err("nonzero enum padding".into());
        }
      }
    }
    Ok(())
  }

  fn validate_shape<B: FieldBackend>(
    &self,
    words: &[B::Element],
    field: B,
  ) -> Result<(), String> {
    match self {
      Self::Field
      | Self::Pointer
      | Self::MutPointer
      | Self::MutSlice
      | Self::Tuple { shape_checks: false, .. }
      | Self::Enum { shape_checks: false, .. } => Ok(()),
      Self::Enum { flat_widths: Some(widths), .. } => {
        Self::validate_flat_enum(widths, words, field)
      },
      Self::Tuple { items, single_check: Some((idx, offset)), .. } => {
        let item = &items[*idx];
        item.validate_shape(&words[*offset..*offset + item.width()], field)
      },
      Self::Tuple { items, .. } => {
        let mut offset = 0;
        for item in items {
          item.validate_shape(&words[offset..offset + item.width()], field)?;
          offset += item.width();
        }
        Ok(())
      },
      Self::Enum { constructors, .. } => {
        let (tag, payload) = if constructors.len() > 1 {
          (
            field
              .try_to_u64(words[0])
              .ok()
              .and_then(|word| usize::try_from(word).ok())
              .ok_or("enum tag too large")?,
            &words[1..],
          )
        } else {
          (0, words)
        };
        let ctor = constructors.get(tag).ok_or("invalid enum tag")?;
        ctor.validate_shape(&payload[..ctor.width()], field)?;
        if payload[ctor.width()..].iter().any(|v| *v != field.zero()) {
          return Err("nonzero enum padding".into());
        }
        Ok(())
      },
    }
  }

  /// Register values are valid field elements by construction: checked wire
  /// values, native field arithmetic and bounded ROM addresses preserve this
  /// invariant. Native elements need not have a canonical in-memory encoding.
  /// The bytecode checker establishes operand widths.
  /// Stores/returns still need dynamic constructor and zero-padding checks.
  #[inline(always)]
  pub(crate) fn validate_registers<B: FieldBackend>(
    &self,
    words: &[B::Element],
    field: B,
  ) -> Result<(), String> {
    debug_assert_eq!(words.len(), self.width());
    debug_assert!(words.iter().all(|v| field.valid(*v)));
    if let Self::Enum { flat_widths: Some(widths), .. } = self {
      return Self::validate_flat_enum(widths, words, field);
    }
    self.validate_shape(words, field)
  }
}

impl Type {
  pub(crate) fn layout(
    &self,
    enums: &[Enum],
    path: &mut Vec<String>,
  ) -> Result<Layout, String> {
    match self {
      Self::Field => Ok(Layout::Field),
      Self::Ptr { .. } => Ok(Layout::Pointer),
      Self::MutPtr { .. } => Ok(Layout::MutPointer),
      Self::MutSlice { .. } => Ok(Layout::MutSlice),
      Self::Tuple { items } => {
        let items = items
          .iter()
          .map(|t| t.layout(enums, path))
          .collect::<Result<Vec<_>, _>>()?;
        let mut width = 0usize;
        let mut checked_count = 0usize;
        let mut single_check = None;
        for (idx, item) in items.iter().enumerate() {
          if item.has_shape_checks() {
            checked_count += 1;
            single_check = Some((idx, width));
          }
          width += item.width();
        }
        let shape_checks = checked_count > 0;
        if checked_count != 1 {
          single_check = None;
        }
        Ok(Layout::Tuple { items, width, shape_checks, single_check })
      },
      Self::Enum { name } => {
        if path.contains(name) {
          return Err(format!("recursive inline layout {name}"));
        }
        let decl = enums
          .iter()
          .find(|e| e.name == *name)
          .ok_or_else(|| format!("unknown enum {name}"))?;
        path.push(name.clone());
        let constructors = decl
          .constructors
          .iter()
          .map(|c| Type::Tuple { items: c.fields.clone() }.layout(enums, path))
          .collect::<Result<Vec<_>, _>>()?;
        path.pop();
        let payload = constructors.iter().map(Layout::width).max().unwrap_or(0);
        // A one-constructor wrapper has neither a tag nor padding.
        // Opaque aliases use this representation; only their payload
        // can require shape checks. Keep checks for empty enums and
        // for multi-constructor enums nested inside a wrapper.
        let shape_checks =
          constructors.len() != 1 || constructors[0].has_shape_checks();
        let flat_widths = (constructors.len() > 1
          && constructors.iter().all(|c| !c.has_shape_checks()))
        .then(|| {
          constructors
            .iter()
            .map(Layout::width)
            .collect::<Vec<_>>()
            .into_boxed_slice()
        });
        Ok(Layout::Enum { constructors, payload, shape_checks, flat_widths })
      },
    }
  }
}

#[cfg(test)]
mod layout_tests {
  use super::*;

  #[test]
  fn tagless_wrappers_preserve_nested_validation() {
    let named = |name: &str| Type::Enum { name: name.into() };
    let wrapped = |name: &str, inner: Type| Enum {
      name: name.into(),
      constructors: vec![Constructor {
        name: "Wrap".into(),
        fields: vec![inner],
      }],
    };
    let enums = vec![
      Enum {
        name: "Choice".into(),
        constructors: vec![
          Constructor { name: "None".into(), fields: vec![] },
          Constructor { name: "Some".into(), fields: vec![Type::Field] },
        ],
      },
      wrapped("Outer", named("Choice")),
      wrapped("Twice", named("Outer")),
      wrapped("Scalar", Type::Field),
      Enum { name: "Empty".into(), constructors: vec![] },
      wrapped("Impossible", named("Empty")),
    ];
    let field = PrimeField::new(97).unwrap();
    for name in ["Choice", "Outer", "Twice"] {
      let layout = named(name).layout(&enums, &mut vec![]).unwrap();
      assert!(layout.validate(&[0, 0], field).is_ok());
      assert!(layout.validate(&[1, 96], field).is_ok());
      for bad in [[2, 0], [0, 1], [1, 97]] {
        assert!(layout.validate(&bad, field).is_err(), "{name}: {bad:?}");
      }
    }
    let scalar = named("Scalar").layout(&enums, &mut vec![]).unwrap();
    assert!(scalar.validate(&[96], field).is_ok());
    assert!(scalar.validate(&[97], field).is_err());
    assert!(scalar.validate(&[], field).is_err());
    for name in ["Empty", "Impossible"] {
      assert!(
        named(name)
          .layout(&enums, &mut vec![])
          .unwrap()
          .validate(&[], field)
          .is_err()
      );
    }
  }

  #[test]
  fn narrow_words_follow_pointers_tags_and_payload_positions() {
    let ptr = || Type::Ptr { target: Box::new(Type::Field) };
    let ctor = |fields: Vec<Type>| Constructor { name: "C".into(), fields };
    let enums = vec![
      Enum {
        name: "Refs".into(),
        constructors: vec![
          ctor(vec![ptr()]),
          ctor(vec![ptr(), ptr()]),
          ctor(vec![]),
        ],
      },
      Enum {
        name: "Mixed".into(),
        constructors: vec![ctor(vec![ptr(), ptr()]), ctor(vec![Type::Field])],
      },
      Enum { name: "Wrap".into(), constructors: vec![ctor(vec![ptr()])] },
    ];
    let words = |t: Type| {
      let mut out = vec![];
      t.layout(&enums, &mut vec![]).unwrap().narrow_words(&mut out);
      out
    };
    let named = |name: &str| Type::Enum { name: name.into() };
    assert_eq!(words(named("Refs")), [true, true, true]);
    assert_eq!(words(named("Mixed")), [true, false, true]);
    assert_eq!(words(named("Wrap")), [true]);
    assert_eq!(
      words(Type::Tuple {
        items: vec![ptr(), Type::Field, named("Mixed"), named("Wrap")]
      }),
      [true, false, true, false, true, true]
    );
  }

  #[test]
  fn flat_enum_and_single_check_tuple_validate_identically() {
    let named = |name: &str| Type::Enum { name: name.into() };
    let enums = vec![Enum {
      name: "Opt2".into(),
      constructors: vec![
        Constructor { name: "None".into(), fields: vec![] },
        Constructor { name: "One".into(), fields: vec![Type::Field] },
        Constructor {
          name: "Two".into(),
          fields: vec![Type::Field, Type::Field],
        },
      ],
    }];
    let field = PrimeField::new(97).unwrap();
    let flat_enum = named("Opt2").layout(&enums, &mut vec![]).unwrap();
    assert!(matches!(flat_enum, Layout::Enum { flat_widths: Some(_), .. }));
    let tuple =
      Type::Tuple { items: vec![Type::Field, named("Opt2"), Type::Field] }
        .layout(&enums, &mut vec![])
        .unwrap();
    assert!(matches!(tuple, Layout::Tuple { single_check: Some((1, 1)), .. }));

    // Valid values across all constructors.
    assert!(tuple.validate(&[5, 0, 0, 0, 9], field).is_ok());
    assert!(tuple.validate(&[5, 1, 42, 0, 9], field).is_ok());
    assert!(tuple.validate(&[5, 2, 42, 43, 9], field).is_ok());
    // Out-of-range enum tag.
    assert!(tuple.validate(&[5, 3, 0, 0, 9], field).is_err());
    // Non-zero enum padding in constructor 0 and constructor 1.
    assert!(tuple.validate(&[5, 0, 1, 0, 9], field).is_err());
    assert!(tuple.validate(&[5, 0, 0, 1, 9], field).is_err());
    assert!(tuple.validate(&[5, 1, 42, 1, 9], field).is_err());
  }
}

/// Observed per-table and per-ROM-bucket hash-index row counts across completed
/// executions of the same [`CheckedProgram`], used to pre-size `RowIndex`es on
/// subsequent shards/joins and eliminate ~18–20 doubling rehashes per run.
#[derive(Debug)]
pub(crate) struct LearnedIndexSizes {
  samples: usize,
  /// Per query table: `(min_hash_rows, max_hash_rows)`.
  tables: Vec<(usize, usize)>,
  /// Per ROM width bucket: `(min_hash_rows, max_hash_rows)`.
  rom_buckets: Vec<(usize, usize)>,
}

/// Validated bytecode plus prebuilt indexes shared by all maps using a table.
#[derive(Debug)]
pub struct CheckedProgram<B: FieldBackend = PrimeField> {
  pub(crate) program: std::sync::Arc<Program<B::Word>>,
  pub(crate) field: B,
  pub(crate) inputs: Vec<Layout>,
  pub(crate) outputs: Vec<Layout>,
  pub(crate) memory_layouts: HashMap<Type, Layout>,
  pub(crate) memory_types: Vec<(Type, Layout)>,
  pub(crate) memory_layout: std::sync::Arc<crate::memory::MemoryLayout>,
  pub(crate) memory_needs_check: Vec<bool>,
  pub(crate) ram_types: Vec<(Type, Layout)>,
  pub(crate) ram_needs_check: Vec<bool>,
  pub(crate) ram_widths: Vec<usize>,
  pub(crate) slice_widths: Vec<usize>,
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  pub(crate) has_slice_sub: bool,
  pub(crate) is_mutable: Vec<bool>,
  pub(crate) has_mutable_functions: bool,
  pub(crate) has_push_log_functions: bool,
  pub(crate) output_needs_check: Vec<bool>,
  pub(crate) query_templates: Vec<crate::query::QueryTableTemplate>,
  pub(crate) function_registers: Vec<usize>,
  pub(crate) map_indexes:
    Vec<Option<std::sync::Arc<crate::table::TableIndex<B>>>>,
  pub(crate) tables: std::sync::Arc<Vec<Vec<Vec<B::Element>>>>,
  pub(crate) division_inverses: Vec<Vec<Option<B::Element>>>,
  pub(crate) steps: Vec<Vec<Step>>,
  pub(crate) returns: Vec<Vec<Option<ReturnPlan>>>,
  pub(crate) execution_functions: Vec<Function<B::Element>>,
  pub(crate) initial_registers: Vec<Vec<(usize, B::Element)>>,
  /// Each function's SCC among the depth circuits of a trace plan, when
  /// execution records honest heights ([`CheckedProgram::track_depth`]).
  pub(crate) depth: Option<std::sync::Arc<[u32]>>,
  /// Which functions' rows record their references, when any do
  /// ([`CheckedProgram::record_refs`]).
  pub(crate) refs: Option<std::sync::Arc<crate::refs::RefPlan>>,
  /// Observed hash-index cardinalities across prior executions on this program.
  pub(crate) learned_index_sizes: std::sync::Mutex<Option<LearnedIndexSizes>>,
  #[cfg(feature = "native")]
  pub(crate) native_fingerprint: std::sync::OnceLock<String>,
}

impl<B: FieldBackend> CheckedProgram<B> {
  /// Record the hash-index cardinalities of a completed proving execution so
  /// later shards/joins on this program can pre-size their `RowIndex`es.
  pub(crate) fn record_index_sizes(
    &self,
    queries: &crate::query::QueryMap<B>,
    memory: &crate::memory::Memory<B::Element>,
  ) {
    if self.program.no_memoize {
      return;
    }
    let table_lens: Vec<usize> = queries
      .tables
      .iter()
      .map(crate::query::QueryTable::hash_index_len)
      .collect();
    let rom_lens = memory.bucket_hash_index_lens();
    let Ok(mut guard) = self.learned_index_sizes.lock() else {
      return;
    };
    match guard.as_mut() {
      None => {
        *guard = Some(LearnedIndexSizes {
          samples: 1,
          tables: table_lens.into_iter().map(|n| (n, n)).collect(),
          rom_buckets: rom_lens.into_iter().map(|n| (n, n)).collect(),
        });
      },
      Some(learned) => {
        if learned.tables.len() == table_lens.len()
          && learned.rom_buckets.len() == rom_lens.len()
        {
          learned.samples = learned.samples.saturating_add(1);
          for ((lo, hi), n) in learned.tables.iter_mut().zip(table_lens) {
            *lo = (*lo).min(n);
            *hi = (*hi).max(n);
          }
          for ((lo, hi), n) in learned.rom_buckets.iter_mut().zip(rom_lens) {
            *lo = (*lo).min(n);
            *hi = (*hi).max(n);
          }
        }
      },
    }
  }

  /// Conservative pre-sizing row targets `(tables, rom_buckets)` derived from
  /// prior executions on this program. Tables with small or variable counts
  /// pre-size to `min / 2` (eliminating ~18/20 rehashes without over-allocating
  /// smaller shards); near-uniform workloads like repeated aggregation joins
  /// (`samples >= 2` and `min >= 0.75 * max`) pre-size to `min` (zero rehashes).
  pub(crate) fn auto_index_size_hints(
    &self,
  ) -> Option<(Vec<usize>, Vec<usize>)> {
    const MIN_HINT_ROWS: usize = 4096;
    let guard = self.learned_index_sizes.lock().ok()?;
    let learned = guard.as_ref()?;
    let target = |lo: usize, hi: usize| -> usize {
      if lo < MIN_HINT_ROWS {
        return 0;
      }
      if learned.samples >= 2 && lo.saturating_mul(4) >= hi.saturating_mul(3) {
        lo
      } else {
        lo / 2
      }
    };
    let tables =
      learned.tables.iter().map(|&(lo, hi)| target(lo, hi)).collect();
    let rom =
      learned.rom_buckets.iter().map(|&(lo, hi)| target(lo, hi)).collect();
    Some((tables, rom))
  }
}

// Only globally immutable registers may be aliased. Inputs count as writes;
// overwritten parameters, branch joins and simultaneous swaps stay explicit.
// PCs and operation counts are retained in the linked interpreter bytecode.
fn link_registers<B: FieldBackend>(
  function: &Function<B::Word>,
  input: usize,
  field: B,
) -> (Function<B::Word>, Vec<(usize, B::Word)>) {
  let mut writes = vec![0usize; function.registers];
  writes[..input].fill(1);
  for op in &function.code {
    use Instruction::{
      Alloc, AllocSlice, Binary, Call, Copy, Hint, Literal, Load, MutPtrEq,
      Neg, PtrEq, Read, SliceLen, SliceRead, SliceSub, Store,
    };
    let dest: &[usize] = match op {
      Literal { dest, .. }
      | Neg { dest, .. }
      | Binary { dest, .. }
      | Store { dest, .. }
      | PtrEq { dest, .. }
      | Alloc { dest, .. }
      | MutPtrEq { dest, .. }
      | SliceLen { dest, .. } => std::slice::from_ref(dest),
      Copy { dest, .. }
      | Call { dest, .. }
      | Load { dest, .. }
      | Read { dest, .. }
      | Hint { dest, .. }
      | AllocSlice { dest, .. }
      | SliceRead { dest, .. }
      | SliceSub { dest, .. } => dest,
      _ => &[],
    };
    for &reg in dest {
      if let Some(count) = writes.get_mut(reg) {
        *count = count.saturating_add(1);
      }
    }
  }
  let mut aliases: Vec<_> = (0..function.registers).collect();
  for op in &function.code {
    if let Instruction::Copy { dest, source } = op {
      for (&dest, &source) in dest.iter().zip(source) {
        if writes.get(dest) == Some(&1)
          && writes.get(source) == Some(&1)
          && dest >= input
        {
          aliases[dest] = aliases[source];
        }
      }
    }
  }
  let initial: Vec<_> = function
    .code
    .iter()
    .filter_map(|op| match op {
      Instruction::Literal { dest, value }
        if writes.get(*dest) == Some(&1)
          && *dest >= input
          && field.contains(*value) =>
      {
        Some((*dest, *value))
      },
      _ => None,
    })
    .collect();
  let mut linked = function.clone();
  let read = |reg: &mut usize| {
    *reg = aliases.get(*reg).copied().unwrap_or(*reg);
  };
  for op in &mut linked.code {
    use Instruction::{
      Alloc, AllocSlice, AssertEq, Binary, Branch, Call, Copy, Guard, Hint,
      Load, MutPtrEq, Neg, PtrEq, Read, Ret, SliceLen, SliceRead, SliceSub,
      SliceWrite, Store, Write,
    };
    match op {
      Copy { dest, source } => {
        dest.iter_mut().for_each(read);
        source.iter_mut().for_each(read);
      },
      Neg { source, .. } => read(source),
      Binary { left, right, .. }
      | PtrEq { left, right, .. }
      | MutPtrEq { left, right, .. } => {
        read(left);
        read(right);
      },
      Guard { tests, .. } | Branch { tests, .. } => {
        for (reg, _) in tests.iter_mut() {
          read(reg);
        }
      },
      Call { args, .. } => args.iter_mut().for_each(read),
      Store { value, .. } | Ret { value } => value.iter_mut().for_each(read),
      Alloc { values, .. } => values.iter_mut().for_each(read),
      Load { pointer, .. } | Read { pointer, .. } => read(pointer),
      Write { pointer, values, .. } => {
        read(pointer);
        values.iter_mut().for_each(read);
      },
      AllocSlice { init, len, .. } => {
        init.iter_mut().for_each(read);
        read(len);
      },
      SliceLen { slice, .. } => slice.iter_mut().for_each(read),
      SliceRead { slice, index, .. } => {
        slice.iter_mut().for_each(read);
        read(index);
      },
      SliceWrite { slice, index, values, .. } => {
        slice.iter_mut().for_each(read);
        read(index);
        values.iter_mut().for_each(read);
      },
      SliceSub { slice, start, len, .. } => {
        slice.iter_mut().for_each(read);
        read(start);
        read(len);
      },
      Hint { key, .. } => key.iter_mut().for_each(read),
      AssertEq { left, right, .. } => {
        left.iter_mut().for_each(read);
        right.iter_mut().for_each(read);
      },
      _ => {},
    }
  }
  (linked, initial)
}

#[derive(Clone, Debug)]
pub(crate) struct ReturnPlan {
  pub(crate) values: Vec<usize>,
  pub(crate) pc: usize,
  pub(crate) instructions: u64,
}

// A copy/jump-only suffix has no observable work except its returned values.
// Compose simultaneous copies backwards, retaining the original return PC and
// logical instruction count. The serialized bytecode and hint PCs stay intact.
fn return_plans<W>(function: &Function<W>) -> Vec<Option<ReturnPlan>> {
  let mut plans: Vec<Option<ReturnPlan>> = vec![None; function.code.len()];
  for (pc, op) in function.code.iter().enumerate().rev() {
    let next = match op {
      Instruction::Ret { value } => {
        plans[pc] =
          Some(ReturnPlan { values: value.clone(), pc, instructions: 1 });
        continue;
      },
      Instruction::Copy { .. } => pc + 1,
      Instruction::Jump { target } => *target,
      Instruction::Guard { tests, .. } | Instruction::Branch { tests, .. }
        if tests.is_empty() =>
      {
        pc + 1
      },
      _ => continue,
    };
    if let Some(Some(plan)) = plans.get(next) {
      let mut plan = plan.clone();
      if let Instruction::Copy { dest, source } = op {
        // Unreachable instructions need not have a valid interface.
        if dest.len() != source.len() {
          continue;
        }
        for value in &mut plan.values {
          if let Some(i) = dest.iter().rposition(|d| d == value) {
            *value = source[i];
          }
        }
      }
      plan.instructions += 1;
      plans[pc] = Some(plan);
    }
  }
  plans
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Step {
  pub(crate) pc: usize,
  pub(crate) skipped: u64,
  pub(crate) memory_type: usize,
  pub(crate) ram_type: usize,
}

fn execution_steps<W: Word>(
  function: &Function<W>,
  memory_ids: &HashMap<Type, usize>,
  ram_ids: &HashMap<Type, usize>,
  initial: &[(usize, W)],
) -> Vec<Step> {
  let mut steps: Vec<_> = (0..function.code.len())
    .map(|pc| Step {
      pc,
      skipped: 0,
      memory_type: match &function.code[pc] {
        Instruction::Store { r#type, .. }
        | Instruction::Load { r#type, .. } => {
          memory_ids.get(r#type).copied().unwrap_or(usize::MAX)
        },
        _ => usize::MAX,
      },
      ram_type: match &function.code[pc] {
        Instruction::Alloc { r#type, .. }
        | Instruction::Read { r#type, .. }
        | Instruction::Write { r#type, .. }
        | Instruction::AllocSlice { r#type, .. }
        | Instruction::SliceRead { r#type, .. }
        | Instruction::SliceWrite { r#type, .. } => {
          ram_ids.get(r#type).copied().unwrap_or(usize::MAX)
        },
        _ => usize::MAX,
      },
    })
    .collect();
  for (pc, op) in function.code.iter().enumerate().rev() {
    let next = match op {
      Instruction::Literal { dest, value }
        if initial.contains(&(*dest, *value)) =>
      {
        Some(pc + 1)
      },
      Instruction::Guard { tests, .. } | Instruction::Branch { tests, .. }
        if tests.is_empty() =>
      {
        Some(pc + 1)
      },
      Instruction::Copy { dest, source } if dest == source => Some(pc + 1),
      Instruction::AssertEq { left, right, .. } if left == right => {
        Some(pc + 1)
      },
      Instruction::Jump { target } => Some(*target),
      _ => None,
    };
    if let Some(next) = next.filter(|&next| next > pc && next < steps.len()) {
      steps[pc] = Step {
        pc: steps[next].pc,
        skipped: steps[next].skipped + 1,
        memory_type: steps[next].memory_type,
        ram_type: steps[next].ram_type,
      };
    }
  }
  steps
}
impl<B: FieldBackend> CheckedProgram<B> {
  pub fn program(&self) -> &Program<B::Word> {
    &self.program
  }
  /// Record honest call heights for `trace`'s depth circuits (Track A, H1).
  /// Each query of a recursive function then records the longest call
  /// path below it within its SCC, the depth word its circuit row
  /// provides. A [`crate::trace::TracePlan`] with recursive circuits
  /// requires a program prepared this way for the same trace.
  pub fn track_depth(
    &mut self,
    trace: &crate::trace::TraceArtifact<B::Word>,
  ) -> Result<(), String> {
    let sccs = crate::trace::depth::function_sccs(trace)?;
    if sccs.len() != self.program.functions.len() {
      return Err("trace function count mismatch".into());
    }
    self.depth = sccs
      .iter()
      .any(|&s| s != crate::trace::depth::NO_SCC)
      .then(|| sccs.into());
    Ok(())
  }
  /// Whether execution records call heights for depth circuits
  /// ([`Self::track_depth`]).
  pub fn records_depth(&self) -> bool {
    self.depth.is_some()
  }
  pub fn field(&self) -> B {
    self.field
  }
  pub fn entry(&self, name: &str) -> Result<&Entry, String> {
    self
      .program
      .entries
      .iter()
      .find(|e| e.name == name)
      .ok_or_else(|| format!("unselected entrypoint {name}"))
  }
  /// The number of field elements a call to function `id` takes: the width
  /// of its flattened parameters.
  pub fn input_width(&self, id: usize) -> Option<usize> {
    self.inputs.get(id).map(Layout::width)
  }
  pub fn output_width(&self, id: usize) -> Option<usize> {
    self.outputs.get(id).map(Layout::width)
  }
  pub fn callable_id(&self, name: &str) -> Option<usize> {
    (0..self.inputs.len()).find(|&id| self.callable_name(id) == Some(name))
  }
  pub fn callable_name(&self, id: usize) -> Option<&str> {
    if let Some(f) = self.program.functions.get(id) {
      Some(&f.name)
    } else {
      self
        .program
        .maps
        .get(id.checked_sub(self.program.functions.len())?)
        .map(|m| m.name.as_str())
    }
  }
  /// Whether function `id` is mutable (`is_mutable == true`). Static maps
  /// and unknown IDs return `false`.
  pub fn is_mutable(&self, id: usize) -> bool {
    self.is_mutable.get(id).copied().unwrap_or(false)
  }
  /// Whether the program globally disables function memoization
  /// (`program.no_memoize == true`), recording every pure function call in the
  /// append-only push log without `QueryMap` hashing.
  pub fn no_memoize(&self) -> bool {
    self.program.no_memoize
  }
  /// Whether function `id` uses the append-only push log instead of `QueryMap`
  /// (`is_mutable(id) || (id < num_functions && no_memoize())`).
  pub fn uses_push_log(&self, id: usize) -> bool {
    self.is_mutable(id)
      || (id < self.program.functions.len() && self.program.no_memoize)
  }
  /// Whether any function in the checked program is mutable.
  pub fn has_mutable_functions(&self) -> bool {
    self.has_mutable_functions
  }
  /// Whether any function in the checked program uses the append-only push log
  /// (`program.no_memoize || any(f.is_mutable)`).
  pub fn has_push_log_functions(&self) -> bool {
    self.has_push_log_functions
  }
  /// Sorted unique mutable RAM payload widths referenced by `Alloc`/`Read`/
  /// `Write`/`AllocSlice`/`SliceRead`/`SliceWrite`.
  pub fn ram_widths(&self) -> &[usize] {
    &self.ram_widths
  }
  /// Sorted unique mutable slice element widths referenced by `AllocSlice`
  /// (each gets a `<SLICE_INIT:w>` chip in `MutableStarkBackend`).
  pub fn slice_widths(&self) -> &[usize] {
    &self.slice_widths
  }
  /// Whether any function contains a `SliceSub` instruction (which requires
  /// `<RANGE16>` bounds checks even if the function is pure).
  #[cfg_attr(not(feature = "stark"), allow(dead_code))]
  pub(crate) fn has_slice_sub(&self) -> bool {
    self.has_slice_sub
  }
  /// Sorted unique immutable ROM payload widths referenced by `Store`/`Load`.
  pub fn rom_widths(&self) -> Vec<usize> {
    let mut widths: Vec<usize> =
      self.memory_layouts.values().map(Layout::width).collect();
    widths.sort_unstable();
    widths.dedup();
    widths
  }
}

fn unique<'a>(names: impl Iterator<Item = &'a str>) -> Result<(), String> {
  let mut seen = HashSet::new();
  for name in names {
    if !seen.insert(name) {
      return Err(format!("duplicate name {name}"));
    }
  }
  Ok(())
}
impl<W> Program<W> {
  /// Make execution check every equality assertion, including those exported
  /// with `runtime_check: false` (`constrain_eq!`). The circuit and the
  /// semantics enforce those assertions; ordinary execution omits them
  /// (`dead_code::eliminate` replaces each with a no-op, together with the
  /// arithmetic that only feeds it). With every assertion checked, execution
  /// fails exactly where the semantics has no derivation for the same inputs
  /// and hint answers. Returns the number of assertions this enabled.
  pub fn enforce_deferred_assertions(&mut self) -> usize {
    let mut enabled = 0;
    for function in &mut self.functions {
      for op in &mut function.code {
        if let Instruction::AssertEq { runtime_check, .. } = op
          && !*runtime_check
        {
          *runtime_check = true;
          enabled += 1;
        }
      }
    }
    enabled
  }
}

impl Program {
  pub fn check(self) -> Result<CheckedProgram, String> {
    let field = PrimeField::new(self.modulus)?;
    self.check_with(field)
  }

  /// Select the native field once. All prepared values and host callbacks
  /// then use F directly; interchange integers are checked before conversion.
  pub fn check_field<F: PrimeField64>(
    self,
  ) -> Result<CheckedProgram<NativeField<F>>, String> {
    self.check_with(NativeField::<F>::new())
  }
}

impl<W: Word> Program<W> {
  pub fn check_with<B: FieldBackend<Word = W>>(
    self,
    backend: B,
  ) -> Result<CheckedProgram<B>, String> {
    if self.modulus != backend.modulus() {
      return Err("execution package / field mismatch".into());
    }
    // Version 1 has only the default channel. Version 2 adds named-channel
    // metadata; version 3 adds per-function mutability flags.
    if self.version != 1 && self.version != VERSION && self.version != 3 {
      return Err(format!(
        "unsupported execution bytecode version {}",
        self.version
      ));
    }
    if self.modulus < W::from(2) {
      return Err("execution field modulus must be at least two".into());
    }
    unique(
      self
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .chain(self.maps.iter().map(|m| m.name.as_str())),
    )?;
    unique(self.enums.iter().map(|e| e.name.as_str()))?;
    unique(self.tables.iter().map(|t| t.name.as_str()))?;
    unique(self.entries.iter().map(|e| e.name.as_str()))?;
    for decl in &self.enums {
      unique(decl.constructors.iter().map(|c| c.name.as_str()))?;
      let constructors = u64::try_from(decl.constructors.len())
        .map_err(|error| format!("enum constructor count: {error}"))?;
      if W::from(constructors) > backend.modulus() {
        return Err("enum tags do not fit in the field".into());
      }
      Type::Enum { name: decl.name.clone() }
        .layout(&self.enums, &mut vec![])?;
    }
    let signatures = self
      .functions
      .iter()
      .map(|f| (&f.params, &f.result))
      .chain(self.maps.iter().map(|m| (&m.params, &m.result)));
    let mut inputs = vec![];
    let mut outputs = vec![];
    for (params, result) in signatures {
      inputs.push(
        Type::Tuple { items: params.clone() }
          .layout(&self.enums, &mut vec![])?,
      );
      outputs.push(result.layout(&self.enums, &mut vec![])?);
    }
    for entry in &self.entries {
      let input =
        inputs.get(entry.function).ok_or("invalid entry function ID")?;
      if !input.pointer_free() {
        return Err("entry arguments contain pointers".into());
      }
      let input_width = entry
        .inputs
        .iter()
        .map(IoType::checked_width)
        .collect::<Result<Vec<_>, _>>()?
        .iter()
        .sum::<usize>();
      if input_width != input.width() {
        return Err("entry input description width mismatch".into());
      }
      if let Some(output) = &entry.output
        && (output.checked_width()? != outputs[entry.function].width()
          || !outputs[entry.function].pointer_free())
      {
        return Err("entry output description mismatch".into());
      }
    }
    let tables = std::sync::Arc::new(
      self
        .tables
        .iter()
        .map(|table| {
          let layout = table.r#type.layout(&self.enums, &mut vec![])?;
          if !layout.pointer_free() {
            return Err("table contains pointers".into());
          }
          table
            .rows
            .iter()
            .map(|row| {
              if row.len() != layout.width() {
                return Err(
                  "incorrect value width or noncanonical field element".into(),
                );
              }
              let values = backend.decode_words(row).map_err(|_error| {
                "incorrect value width or noncanonical field element".to_owned()
              })?;
              layout.validate(&values, backend)?;
              Ok(values)
            })
            .collect::<Result<Vec<_>, String>>()
        })
        .collect::<Result<Vec<_>, String>>()?,
    );
    let mut map_indexes = vec![None; self.tables.len()];
    for map in &self.maps {
      let input = self.tables.get(map.input).ok_or("invalid input table ID")?;
      let output =
        self.tables.get(map.output).ok_or("invalid output table ID")?;
      if input.r#type != (Type::Tuple { items: map.params.clone() })
        || output.r#type != map.result
        || input.rows.len() != output.rows.len()
      {
        return Err(format!("table/map interface mismatch for {}", map.name));
      }
      if map_indexes[map.input].is_none() {
        map_indexes[map.input] = Some(std::sync::Arc::new(
          crate::table::TableIndex::new(&tables[map.input], backend)?,
        ));
      }
    }
    let is_mutable: Vec<bool> =
      self.functions.iter().map(|f| f.is_mutable).collect();
    let has_mutable_functions = is_mutable.iter().any(|&m| m);
    let has_push_log_functions = has_mutable_functions || self.no_memoize;
    let mut memory_layouts = HashMap::new();
    let mut ram_layouts = HashMap::new();
    let mut slice_width_set = HashSet::new();
    let mut has_slice_sub = false;
    for (id, function) in self.functions.iter().enumerate() {
      check_function(
        function,
        &inputs[id],
        outputs[id].width(),
        &inputs,
        &outputs,
        &is_mutable,
        &self.enums,
        backend,
        &mut memory_layouts,
        &mut ram_layouts,
        &mut slice_width_set,
        &mut has_slice_sub,
      )
      .map_err(|e| format!("{}: {e}", function.name))?;
    }
    let division_inverses: Vec<_> =
      self.functions.iter().map(|f| constant_divisions(f, backend)).collect();
    // Resolve structural memory types and layouts once. Type IDs are local
    // to this checked program; the public record retains the full types.
    let memory_types: Vec<_> = memory_layouts
      .iter()
      .map(|(ty, layout)| (ty.clone(), layout.clone()))
      .collect();
    let memory_layout = std::sync::Arc::new(crate::memory::MemoryLayout::new(
      memory_types.iter().map(|(ty, layout)| (ty.clone(), layout.width())),
    ));
    let memory_needs_check: Vec<bool> = memory_types
      .iter()
      .map(|(_, layout)| layout.has_shape_checks())
      .collect();
    let ram_types: Vec<_> = ram_layouts
      .iter()
      .map(|(ty, layout)| (ty.clone(), layout.clone()))
      .collect();
    let ram_needs_check: Vec<bool> =
      ram_types.iter().map(|(_, layout)| layout.has_shape_checks()).collect();
    let mut ram_widths: Vec<usize> =
      ram_types.iter().map(|(_, layout)| layout.width()).collect();
    ram_widths.sort_unstable();
    ram_widths.dedup();
    let mut slice_widths: Vec<usize> = slice_width_set.into_iter().collect();
    slice_widths.sort_unstable();
    let output_needs_check: Vec<bool> =
      outputs.iter().map(Layout::has_shape_checks).collect();
    let packable = backend.try_to_u64(backend.neg(backend.one())).is_ok();
    let mut narrow = Vec::new();
    let query_templates: Vec<_> = inputs
      .iter()
      .zip(&outputs)
      .map(|(input, output)| {
        narrow.clear();
        input.narrow_words(&mut narrow);
        output.narrow_words(&mut narrow);
        crate::query::QueryTableTemplate::new(input.width(), &narrow, packable)
      })
      .collect();
    let function_registers: Vec<usize> =
      self.functions.iter().map(|f| f.registers).collect();
    let memory_ids = memory_types
      .iter()
      .enumerate()
      .map(|(i, (ty, _))| (ty.clone(), i))
      .collect();
    let ram_ids = ram_types
      .iter()
      .enumerate()
      .map(|(i, (ty, _))| (ty.clone(), i))
      .collect();
    let (execution_functions, initial_registers): (Vec<_>, Vec<_>) = self
      .functions
      .iter()
      .zip(&inputs)
      .zip(&division_inverses)
      .map(|((f, input), inverses)| {
        let mut f = f.clone();
        dead_code::eliminate(&mut f, inverses);
        link_registers(&f, input.width(), backend)
      })
      .unzip();
    let steps = execution_functions
      .iter()
      .zip(&initial_registers)
      .map(|(f, initial)| execution_steps(f, &memory_ids, &ram_ids, initial))
      .collect();
    let returns = execution_functions.iter().map(return_plans).collect();
    let initial_registers = initial_registers
      .into_iter()
      .map(|row| {
        row
          .into_iter()
          .map(|(reg, value)| (reg, backend.from_word(value)))
          .collect()
      })
      .collect();
    let execution_functions = execution_functions
      .into_iter()
      .map(|f| Function {
        name: f.name,
        params: f.params,
        result: f.result,
        registers: f.registers,
        code: f
          .code
          .into_iter()
          .map(|op| op.map_constants(|v| backend.from_word(v)))
          .collect(),
        is_mutable: f.is_mutable,
      })
      .collect();
    Ok(CheckedProgram {
      program: std::sync::Arc::new(self),
      field: backend,
      inputs,
      outputs,
      memory_layouts,
      memory_types,
      memory_layout,
      memory_needs_check,
      ram_types,
      ram_needs_check,
      ram_widths,
      slice_widths,
      has_slice_sub,
      is_mutable,
      has_mutable_functions,
      has_push_log_functions,
      output_needs_check,
      query_templates,
      function_registers,
      map_indexes,
      tables,
      division_inverses,
      steps,
      returns,
      execution_functions,
      initial_registers,
      depth: None,
      refs: None,
      learned_index_sizes: std::sync::Mutex::new(None),
      #[cfg(feature = "native")]
      native_fingerprint: std::sync::OnceLock::new(),
    })
  }
}

/// Cache inverses of literal denominators within a basic block. Keep the wire
/// bytecode and instruction sites intact for diagnostics and saved hint answers.
/// Forget facts at every join; a zero denominator still fails only if executed.
fn constant_divisions<B: FieldBackend>(
  function: &Function<B::Word>,
  field: B,
) -> Vec<Option<B::Element>> {
  let mut targets = vec![false; function.code.len()];
  for op in &function.code {
    let target = match op {
      Instruction::Branch { otherwise, .. } => Some(*otherwise),
      Instruction::Jump { target } => Some(*target),
      _ => None,
    };
    if let Some(target) = target.and_then(|i| targets.get_mut(i)) {
      *target = true;
    }
  }
  let mut constants = vec![None; function.registers];
  let mut inverses = vec![None; function.code.len()];
  for (pc, op) in function.code.iter().enumerate() {
    if targets[pc] {
      constants.fill(None);
    }
    // Validation permits unreachable instructions to be arbitrary. Facts
    // are a performance aid, so an out-of-range register simply has none.
    let mut writes = vec![];
    match op {
      Instruction::Literal { dest, value } => {
        writes.push((*dest, Some(*value)))
      },
      Instruction::Copy { dest, source } => {
        for (dest, source) in dest.iter().zip(source) {
          writes.push((*dest, constants.get(*source).copied().flatten()));
        }
      },
      Instruction::Binary { dest, operator, right, .. } => {
        if matches!(operator, Binary::Div) {
          inverses[pc] = constants
            .get(*right)
            .copied()
            .flatten()
            .filter(|&x| field.contains(x))
            .and_then(|x| field.inverse(field.from_word(x)));
        }
        writes.push((*dest, None));
      },
      Instruction::Neg { dest, .. }
      | Instruction::Store { dest, .. }
      | Instruction::PtrEq { dest, .. }
      | Instruction::Alloc { dest, .. }
      | Instruction::MutPtrEq { dest, .. }
      | Instruction::SliceLen { dest, .. } => writes.push((*dest, None)),
      Instruction::Call { dest, .. }
      | Instruction::Load { dest, .. }
      | Instruction::Read { dest, .. }
      | Instruction::Hint { dest, .. }
      | Instruction::AllocSlice { dest, .. }
      | Instruction::SliceRead { dest, .. }
      | Instruction::SliceSub { dest, .. } => {
        writes.extend(dest.iter().map(|dest| (*dest, None)));
      },
      Instruction::Jump { .. }
      | Instruction::Ret { .. }
      | Instruction::Fail { .. } => constants.fill(None),
      _ => {},
    }
    for (dest, value) in writes {
      if let Some(slot) = constants.get_mut(dest) {
        *slot = value;
      }
    }
  }
  inverses
}

// Intra-function control flow is forward-only; recursion uses an explicit VM
// call stack. A forward dataflow pass checks initialization, effect discipline
// (pure vs. mutable), and mutable-pointer restrictions on every path.
#[allow(clippy::too_many_arguments)]
fn check_function<B: FieldBackend>(
  f: &Function<B::Word>,
  input_layout: &Layout,
  output: usize,
  inputs: &[Layout],
  outputs: &[Layout],
  is_mutable_fn: &[bool],
  enums: &[Enum],
  field: B,
  layouts: &mut HashMap<Type, Layout>,
  ram_layouts: &mut HashMap<Type, Layout>,
  slice_widths: &mut HashSet<usize>,
  has_slice_sub: &mut bool,
) -> Result<(), String> {
  let input = input_layout.width();
  if input > f.registers || f.code.is_empty() {
    return Err("missing input registers or empty code".into());
  }
  let mut states: Vec<Option<Vec<bool>>> = vec![None; f.code.len()];
  let mut mut_states: Vec<Option<Vec<bool>>> = vec![None; f.code.len()];
  let mut initial = vec![false; f.registers];
  initial[..input].fill(true);
  let mut initial_mut = vec![false; f.registers];
  let mut input_mut_flags = Vec::with_capacity(input);
  input_layout.mut_ptr_words(&mut input_mut_flags);
  initial_mut[..input].copy_from_slice(&input_mut_flags);
  states[0] = Some(initial);
  mut_states[0] = Some(initial_mut);
  for (pc, instruction) in f.code.iter().enumerate() {
    let Some(mut initialized) = states[pc].take() else {
      continue;
    };
    let mut may_be_mut_ptr =
      mut_states[pc].take().unwrap_or_else(|| vec![false; f.registers]);
    let mut reads = vec![];
    let mut writes: Vec<(usize, bool)> = vec![];
    let mut successors = vec![pc + 1];
    use Instruction::{
      Alloc, AllocSlice, AssertEq, Binary, Branch, Call, Copy, Fail, Guard,
      Hint, Jump, Literal, Load, MutPtrEq, Neg, PtrEq, Read, Ret, SliceLen,
      SliceRead, SliceSub, SliceWrite, Store, Write,
    };
    match instruction {
      Literal { dest, value } => {
        if !field.contains(*value) {
          return Err("noncanonical literal".into());
        }
        writes.push((*dest, false));
      },
      Copy { dest, source } => {
        if dest.len() != source.len() {
          return Err("copy width mismatch".into());
        }
        reads.extend(source);
        for (&d, &s) in dest.iter().zip(source) {
          writes.push((d, may_be_mut_ptr.get(s).copied().unwrap_or(false)));
        }
      },
      Neg { dest, source } => {
        reads.push(*source);
        writes.push((*dest, false));
      },
      Binary { dest, left, right, .. }
      | PtrEq { dest, left, right }
      | MutPtrEq { dest, left, right } => {
        reads.extend([left, right]);
        writes.push((*dest, false));
      },
      Guard { tests, .. } | Branch { tests, .. } => {
        for (reg, value) in tests {
          if !field.contains(*value) {
            return Err("noncanonical pattern literal".into());
          }
          reads.push(*reg);
        }
        if let Branch { otherwise, tests } = instruction
          && !tests.is_empty()
        {
          successors.push(*otherwise);
        }
      },
      Jump { target } => {
        successors = vec![*target];
      },
      Call { function, args, dest } => {
        if inputs.get(*function).is_none_or(|l| l.width() != args.len())
          || outputs.get(*function).is_none_or(|l| l.width() != dest.len())
        {
          return Err("call interface mismatch".into());
        }
        if !f.is_mutable
          && *function < is_mutable_fn.len()
          && is_mutable_fn[*function]
        {
          return Err("pure function cannot call mutable function".into());
        }
        reads.extend(args);
        let mut out_mut = Vec::with_capacity(dest.len());
        outputs[*function].mut_ptr_words(&mut out_mut);
        for (&d, &is_m) in dest.iter().zip(&out_mut) {
          writes.push((d, is_m));
        }
      },
      Store { r#type, value, dest } => {
        let layout = r#type.layout(enums, &mut vec![])?;
        if layout.width() != value.len() {
          return Err("store width mismatch".into());
        }
        layouts.insert(r#type.clone(), layout);
        reads.extend(value);
        writes.push((*dest, false));
      },
      Load { r#type, pointer, dest } => {
        let layout = r#type.layout(enums, &mut vec![])?;
        if layout.width() != dest.len() {
          return Err("load width mismatch".into());
        }
        let mut load_mut = Vec::with_capacity(dest.len());
        layout.mut_ptr_words(&mut load_mut);
        layouts.insert(r#type.clone(), layout);
        reads.push(*pointer);
        for (&d, &is_m) in dest.iter().zip(&load_mut) {
          writes.push((d, is_m));
        }
      },
      Alloc { r#type, values, dest } => {
        if !f.is_mutable {
          return Err("alloc is only allowed in mutable functions".into());
        }
        let layout = r#type.layout(enums, &mut vec![])?;
        if layout.width() != values.len() {
          return Err("alloc width mismatch".into());
        }
        ram_layouts.insert(r#type.clone(), layout);
        reads.extend(values);
        writes.push((*dest, true));
      },
      Read { r#type, pointer, dest } => {
        if !f.is_mutable {
          return Err("read is only allowed in mutable functions".into());
        }
        let layout = r#type.layout(enums, &mut vec![])?;
        if layout.width() != dest.len() {
          return Err("read width mismatch".into());
        }
        let mut read_mut = Vec::with_capacity(dest.len());
        layout.mut_ptr_words(&mut read_mut);
        ram_layouts.insert(r#type.clone(), layout);
        reads.push(*pointer);
        for (&d, &is_m) in dest.iter().zip(&read_mut) {
          writes.push((d, is_m));
        }
      },
      Write { r#type, pointer, values } => {
        if !f.is_mutable {
          return Err("write is only allowed in mutable functions".into());
        }
        let layout = r#type.layout(enums, &mut vec![])?;
        if layout.width() != values.len() {
          return Err("write width mismatch".into());
        }
        ram_layouts.insert(r#type.clone(), layout);
        reads.push(*pointer);
        reads.extend(values);
      },
      AllocSlice { r#type, init, len, dest } => {
        if !f.is_mutable {
          return Err(
            "alloc_slice is only allowed in mutable functions".into(),
          );
        }
        if dest.len() != 2 {
          return Err("alloc_slice destination width must be 2".into());
        }
        let layout = r#type.layout(enums, &mut vec![])?;
        let width = layout.width();
        if width != init.len() {
          return Err("alloc_slice width mismatch".into());
        }
        ram_layouts.insert(r#type.clone(), layout);
        slice_widths.insert(width);
        reads.extend(init);
        reads.push(*len);
        writes.push((dest[0], true));
        writes.push((dest[1], true));
      },
      SliceLen { r#type, slice, dest } => {
        let _ = r#type.layout(enums, &mut vec![])?;
        if slice.len() != 2 {
          return Err("slice_len slice width must be 2".into());
        }
        reads.extend(slice);
        writes.push((*dest, false));
      },
      SliceRead { r#type, slice, index, dest } => {
        if !f.is_mutable {
          return Err("slice_read is only allowed in mutable functions".into());
        }
        if slice.len() != 2 {
          return Err("slice_read slice width must be 2".into());
        }
        let layout = r#type.layout(enums, &mut vec![])?;
        if layout.width() != dest.len() {
          return Err("slice_read width mismatch".into());
        }
        let mut read_mut = Vec::with_capacity(dest.len());
        layout.mut_ptr_words(&mut read_mut);
        ram_layouts.insert(r#type.clone(), layout);
        reads.extend(slice);
        reads.push(*index);
        for (&d, &is_m) in dest.iter().zip(&read_mut) {
          writes.push((d, is_m));
        }
      },
      SliceWrite { r#type, slice, index, values } => {
        if !f.is_mutable {
          return Err(
            "slice_write is only allowed in mutable functions".into(),
          );
        }
        if slice.len() != 2 {
          return Err("slice_write slice width must be 2".into());
        }
        let layout = r#type.layout(enums, &mut vec![])?;
        if layout.width() != values.len() {
          return Err("slice_write width mismatch".into());
        }
        ram_layouts.insert(r#type.clone(), layout);
        reads.extend(slice);
        reads.push(*index);
        reads.extend(values);
      },
      SliceSub { r#type, slice, start, len, dest } => {
        let _ = r#type.layout(enums, &mut vec![])?;
        if slice.len() != 2 {
          return Err("slice_sub slice width must be 2".into());
        }
        if dest.len() != 2 {
          return Err("slice_sub destination width must be 2".into());
        }
        *has_slice_sub = true;
        reads.extend(slice);
        reads.push(*start);
        reads.push(*len);
        writes.push((dest[0], true));
        writes.push((dest[1], true));
      },
      Hint { r#type, key_type, key, dest, .. } => {
        let layout = r#type.layout(enums, &mut vec![])?;
        let key_layout = key_type.layout(enums, &mut vec![])?;
        if !layout.pointer_free()
          || !key_layout.pointer_free()
          || layout.width() != dest.len()
          || key_layout.width() != key.len()
        {
          return Err("invalid hint type or width".into());
        }
        reads.extend(key);
        for &d in dest {
          writes.push((d, false));
        }
      },
      AssertEq { left, right, .. } => {
        if left.len() != right.len() {
          return Err("assertion width mismatch".into());
        }
        reads.extend(left);
        reads.extend(right);
        if left
          .iter()
          .chain(right.iter())
          .any(|&r| may_be_mut_ptr.get(r) == Some(&true))
        {
          return Err("assert_eq cannot compare mutable pointers".into());
        }
      },
      Ret { value } => {
        if value.len() != output {
          return Err("return width mismatch".into());
        }
        reads.extend(value);
        successors.clear();
      },
      Fail { .. } => {
        successors.clear();
      },
    }
    for reg in reads {
      if initialized.get(reg) != Some(&true) {
        return Err(format!("instruction {pc} reads undefined register {reg}"));
      }
    }
    for (reg, is_mut_ptr) in writes {
      *initialized
        .get_mut(reg)
        .ok_or("destination register out of bounds")? = true;
      may_be_mut_ptr[reg] = is_mut_ptr;
    }
    for next in successors {
      if next <= pc || next >= f.code.len() {
        return Err(format!(
          "invalid forward jump/fallthrough from {pc} to {next}"
        ));
      }
      match &mut states[next] {
        None => {
          states[next] = Some(initialized.clone());
          mut_states[next] = Some(may_be_mut_ptr.clone());
        },
        Some(state) => {
          for (old, new) in state.iter_mut().zip(&initialized) {
            *old &= new;
          }
          if let Some(mstate) = &mut mut_states[next] {
            for (old, new) in mstate.iter_mut().zip(&may_be_mut_ptr) {
              *old |= new;
            }
          }
        },
      }
    }
  }
  Ok(())
}
