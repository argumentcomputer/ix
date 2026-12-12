import Aiur.Modules.Frontend

/-! The pinned BLS12-381 KZG PCS opening reduction: per-point v batching
followed by cross-point r batching. Opening witnesses are absorbed as 48-byte
canonical compressed BLS12-381 G1 points. Input commitments and witnesses are
decoded on `E(Fq)` (`BLS12381G1::from_bytes_on_curve`), and `reduce` enforces
`BLS12381G1::assert_subgroup` on the returned deferred pair `(A, B)`: because
`#E(Fq) = h1 · r` with `gcd(h1, r) = 1`, `π_G1 : E(Fq) → G1` is a group
homomorphism and affine ops are exact on `E(Fq)`, so `A, B ∈ G1` implies the
exact prime-order KZG pairing equation on the projected commitments/witnesses.
The output is a deferred two-pairing product against (G2, tau-G2); this module
never treats deferred verification as a pairing check. -/
namespace MultiStark.BLS.Source

def kzgPcs : Aiur.Modules.Program Nat := aiur⟦
module KzgPcs {
  type Point = BLS12381G1::Point;
  type Points = Lists::List<Point>;
  type Values = Lists::List<Field>;
  type Pairs = Lists::List<(Point,Field)>;
  enum Matrix { Mk(Field,Points,KzgShape::Rows) }
  type Round = Lists::List<Matrix>;
  enum Batch { Mk(Field,Pairs) }

  fn matrices(frames: Lists::List<KzgShape::Frame>, round: Field) -> Round {
    match *frames {
      Lists::Node::Nil=>&(Lists::Node::Nil),
      Lists::Node::Cons(frame,rest)=>{
        let KzgShape::Frame::Mk(circuit,log,main,stage2,quotient,_acc,main_open,stage2_open,quotient_open,fixed,fixed_open)=frame;
        let tail=matrices(rest,round);
        let KzgDeserialize::Circuit::Mk(shape,_nodes,_roots,_lookups,_mn,_fn)=circuit;
        let (points,values,absent)=match round {0=>(main,main_open,0),1=>(stage2,stage2_open,0),
          2=>(quotient,quotient_open,0),3=>(fixed,fixed_open,Fields::is_zero(shape[3]))};
        match absent {0=>&(Lists::Node::Cons(Matrix::Mk(log,points,values),tail)),1=>tail}
      },
    }
  }

  inline fn rounds(frames: Lists::List<KzgShape::Frame>, fixed: KzgDeserialize::Fixed) -> Lists::List<Round> {
    let tail=match fixed {KzgDeserialize::Fixed::None=>&(Lists::Node::Nil),
      KzgDeserialize::Fixed::Some(_)=>&(Lists::Node::Cons(matrices(frames,3),&(Lists::Node::Nil)))};
    &(Lists::Node::Cons(matrices(frames,0),&(Lists::Node::Cons(matrices(frames,1),
      &(Lists::Node::Cons(matrices(frames,2),tail))))))
  }

  fn commitments(round: Round) -> KzgDeserialize::Commitment {
    match *round {
      Lists::Node::Nil=>&(Lists::Node::Nil),
      Lists::Node::Cons(matrix,rest)=>{
        let Matrix::Mk(_log,points,_values)=matrix;
        &(Lists::Node::Cons(points,commitments(rest)))
      },
    }
  }

  fn observe_logs(transcript: KzgTranscript::Transcript, round: Round) -> KzgTranscript::Transcript {
    match *round {
      Lists::Node::Nil=>transcript,
      Lists::Node::Cons(matrix,rest)=>{
        let Matrix::Mk(log,_points,_values)=matrix;
        observe_logs(KzgTranscript::observe_u64(transcript,log),rest)
      },
    }
  }

  fn observe_rounds(transcript: KzgTranscript::Transcript, rounds: Lists::List<Round>) -> KzgTranscript::Transcript {
    match *rounds {
      Lists::Node::Nil=>transcript,
      Lists::Node::Cons(round,rest)=>{
        let transcript=KzgTranscript::observe_commitment(transcript,commitments(round));
        observe_rounds(observe_logs(transcript,round),rest)
      },
    }
  }

  fn prepend_pairs(points: Points, values: Values, reverse: Pairs) -> Pairs {
    match (*points, *values) {
      (Lists::Node::Nil,Lists::Node::Nil)=>reverse,
      (Lists::Node::Cons(point,points),Lists::Node::Cons(value,values))=>
        prepend_pairs(points,values,&(Lists::Node::Cons((point,value),reverse))),
    }
  }

  fn add_batch(batches: Lists::List<Batch>, generator: Field, points: Points, values: Values) -> Lists::List<Batch> {
    match *batches {
      Lists::Node::Nil=>&(Lists::Node::Cons(Batch::Mk(generator,prepend_pairs(points,values,&(Lists::Node::Nil))),&(Lists::Node::Nil))),
      Lists::Node::Cons(batch,rest)=>{
        let Batch::Mk(existing,reverse)=batch;
        match Fields::is_zero(generator-existing) {
          1=>&(Lists::Node::Cons(Batch::Mk(existing,prepend_pairs(points,values,reverse)),rest)),
          0=>&(Lists::Node::Cons(batch,add_batch(rest,generator,points,values))),
        }
      },
    }
  }

  fn observe_rows(transcript: KzgTranscript::Transcript, batches: Lists::List<Batch>, rows: KzgShape::Rows,
      points: Points, generator: Field, index: Field) -> (KzgTranscript::Transcript,Lists::List<Batch>) {
    match *rows {
      Lists::Node::Nil=>(transcript,batches),
      Lists::Node::Cons(values,rest)=>{
        let factor=match index {0=>1,1=>generator};
        let transcript=KzgTranscript::observe_fields(transcript,values);
        let batches=add_batch(batches,factor,points,values);
        observe_rows(transcript,batches,rest,points,generator,index+1)
      },
    }
  }

  fn observe_matrices(transcript: KzgTranscript::Transcript, batches: Lists::List<Batch>, round: Round)
      -> (KzgTranscript::Transcript,Lists::List<Batch>) {
    match *round {
      Lists::Node::Nil=>(transcript,batches),
      Lists::Node::Cons(matrix,rest)=>{
        let Matrix::Mk(log,points,rows)=matrix;
        let (transcript,batches)=observe_rows(transcript,batches,rows,points,KzgAlgebra::two_adic_gen(log),0);
        observe_matrices(transcript,batches,rest)
      },
    }
  }

  fn observe_openings(transcript: KzgTranscript::Transcript, batches: Lists::List<Batch>, rounds: Lists::List<Round>)
      -> (KzgTranscript::Transcript,Lists::List<Batch>) {
    match *rounds {
      Lists::Node::Nil=>(transcript,batches),
      Lists::Node::Cons(round,rest)=>{
        let (transcript,batches)=observe_matrices(transcript,batches,round);
        observe_openings(transcript,batches,rest)
      },
    }
  }

  fn observe_witnesses(transcript: KzgTranscript::Transcript, witnesses: Points) -> KzgTranscript::Transcript {
    match *witnesses {
      Lists::Node::Nil=>transcript,
      Lists::Node::Cons(point,rest)=>{
        let bytes=KzgIO::bytes48_from_fields(BLS12381G1::to_bytes(point));
        let transcript=KzgTranscript::observe48(transcript,bytes);
        observe_witnesses(transcript,rest)
      },
    }
  }

  fn fold_pairs(pairs: Pairs, v: Field, power: Field, weight: Field, expected: Field, terms: Pairs) -> (Field,Pairs) {
    match *pairs {
      Lists::Node::Nil=>(expected,terms),
      Lists::Node::Cons((point,value),rest)=>fold_pairs(rest,v,power*v,weight,expected+power*value,
        &(Lists::Node::Cons((point,power*weight),terms))),
    }
  }

  fn collect(batches: Lists::List<Batch>, witnesses: Points, v: Field, r: Field, weight: Field,
      zeta: Field, generator: Point, left: Pairs, right: Pairs) -> (Pairs,Pairs) {
    match (*batches, *witnesses) {
      (Lists::Node::Nil,Lists::Node::Nil)=>(left,right),
      (Lists::Node::Cons(batch,batches),Lists::Node::Cons(witness,witnesses))=>{
        let Batch::Mk(factor,reverse)=batch;
        let (expected,left)=fold_pairs(Lists::reverse(reverse),v,1,weight,0,left);
        let left=&(Lists::Node::Cons((generator,0-expected*weight),left));
        let left=&(Lists::Node::Cons((witness,zeta*factor*weight),left));
        let right=&(Lists::Node::Cons((witness,0-weight),right));
        collect(batches,witnesses,v,r,weight*r,zeta,generator,left,right)
      },
    }
  }

  inline fn reduce(transcript: KzgTranscript::Transcript, frames: Lists::List<KzgShape::Frame>, fixed: KzgDeserialize::Fixed,
      witnesses: Points, zeta: Field, generator: Point) -> (Point,Point) {
    let rounds=rounds(frames,fixed);
    let transcript=observe_rounds(transcript,rounds);
    let (transcript,batches)=observe_openings(transcript,&(Lists::Node::Nil),rounds);
    assert_eq!(Lists::length(batches),Lists::length(witnesses),"KZG opening witness count");
    let (v,transcript)=KzgTranscript::sample(transcript);
    let transcript=observe_witnesses(transcript,witnesses);
    let (r,_transcript)=KzgTranscript::sample(transcript);
    let (left,right)=collect(batches,witnesses,v,r,1,zeta,generator,&(Lists::Node::Nil),&(Lists::Node::Nil));
    let a=KzgMsm::msm(left);
    let b=KzgMsm::msm(right);
    BLS12381G1::assert_subgroup(a);
    BLS12381G1::assert_subgroup(b);
    (a,b)
  }
}
⟧

end MultiStark.BLS.Source
