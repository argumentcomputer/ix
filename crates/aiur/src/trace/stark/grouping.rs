//! Physical groups are compiled by Lean; execution and memo keys retain the
//! original callable identities. Only row placement and lookup superposition
//! change. See Aiur.Optimized.Grouping for the selector and silence arguments.
use super::*;
use crate::trace::FunctionCircuit;

pub(super) use crate::trace::Placement;

impl Placement {
  pub(crate) fn finish(&self, row: &mut [Val], count: u64) {
    row[self.selector] = Val::ONE;
    for write in &self.writes {
      row[write.column] = write.value.eval(row, NativeField::<Val>::default());
    }
    *row.last_mut().unwrap() = Val::from_u64(count);
  }

  /// Finalize lane `lane` (`0..self.lanes`) of a `K`-lane horizontally
  /// vectorized ungrouped chip row (`main_width = K * (lane_width + 1)`):
  /// sets the lane's activation column to `1` and writes its multiplicity to
  /// `K * lane_width + lane`.
  pub(crate) fn finish_lane(
    &self,
    row: &mut [Val],
    lane: usize,
    lane_width: usize,
    count: u64,
  ) {
    debug_assert!(!self.grouped && self.writes.is_empty());
    row[lane * lane_width + self.selector] = Val::ONE;
    row[self.lanes * lane_width + lane] = Val::from_u64(count);
  }
}

pub(super) fn build<B: WitnessField>(
  plan: &TracePlan<'_, B>,
  rom: &rom::Rom,
  inputs: &mut Vec<CircuitInputs<Val>>,
  names: &mut Vec<String>,
) -> Result<Vec<Placement>, String> {
  let layout = plan.layout()?;
  for circuit in &layout.circuits {
    match *circuit {
      FunctionCircuit::Group(gi) => {
        let group = &plan.artifact.groups[gi];
        for p in group
          .constraints
          .iter()
          .chain(&group.receive)
          .chain(std::iter::once(&group.activation))
          .chain(
            group
              .sends
              .iter()
              .flat_map(|s| std::iter::once(&s.enable).chain(&s.args)),
          )
        {
          p.validate(group.width, plan.program.field)?;
        }
        let mut constraints: Vec<_> =
          group.constraints.iter().map(lower).collect();
        constraints.push(
          (constant(1) - lower(&group.activation)) * main_var(group.width),
        );
        let mut lookups = vec![Lookup::pull(
          main_var(group.width),
          group.receive.iter().map(lower).collect(),
        )];
        lookups.extend(group.sends.iter().map(|s| {
          Lookup::push(lower(&s.enable), s.args.iter().map(lower).collect())
        }));
        inputs.push(CircuitInputs {
          main_width: group.width + 1,
          constraints,
          lookups,
          ..Default::default()
        });
        names.push(group.name.clone());
      },
      FunctionCircuit::Chip(ci) => {
        let chip = &plan.artifact.chips[ci];
        let lanes = layout.placements[ci].lanes;
        let lane_width = chip.width;
        let mult_base = lanes * lane_width;
        let chip_callable = plan.callables[&chip.name] as u64;
        let mut constraints =
          Vec::with_capacity(lanes * (chip.constraints.len() + 1));
        for lane in 0..lanes {
          let offset = lane * lane_width;
          constraints
            .extend(chip.constraints.iter().map(|p| lower_shifted(p, offset)));
        }
        for lane in 0..lanes {
          let offset = lane * lane_width;
          constraints.push(
            (constant(1) - main_var(offset + chip.activation))
              * main_var(mult_base + lane),
          );
        }
        let mut lookups = Vec::with_capacity(
          lanes * (1 + chip.sends.len() + chip.memory.len()),
        );
        for lane in 0..lanes {
          let offset = lane * lane_width;
          let mut args = vec![constant(CALL), constant(chip_callable)];
          args.extend(chip.inputs.iter().map(|&i| main_var(offset + i)));
          args.extend(chip.output.iter().map(|p| lower_shifted(p, offset)));
          lookups.push(Lookup::pull(main_var(mult_base + lane), args));
        }
        for lane in 0..lanes {
          let offset = lane * lane_width;
          for send in &chip.sends {
            let mut args = vec![
              constant(CALL),
              constant(plan.callables[&send.channel] as u64),
            ];
            args.extend(send.args.iter().map(|p| lower_shifted(p, offset)));
            args.extend(send.result.iter().map(|&i| main_var(offset + i)));
            lookups
              .push(Lookup::push(lower_shifted(&send.enable, offset), args));
          }
        }
        for lane in 0..lanes {
          let offset = lane * lane_width;
          for cell in &chip.memory {
            lookups.push(rom.access_shifted(cell, offset)?);
          }
        }
        inputs.push(CircuitInputs {
          main_width: lanes * (lane_width + 1),
          constraints,
          lookups,
          ..Default::default()
        });
        names.push(chip.name.clone());
      },
    }
  }
  Ok(layout.placements)
}
