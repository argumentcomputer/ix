import Aiur.Modules.Frontend

/-! Canonical source-wire grammar for packed-SHPLONK multi-stark keys and
proofs. Circuits, scalars and openings share the column verifier's parser;
a key lists each distinct circuit once with its copy count, and the parsed key
holds every copy, as the native system does.
Packed commitments keep their exact native bytes, which the transcript absorbs,
alongside the matrix shapes (height, width, declared next-row class) and pack
points parsed from them.
The fixed section is tag 0 (no fixed matrices), tag 1 (one committed matrix
per circuit with fixed columns) or tag 2: the commitment followed by one u32
per circuit, its fixed slot plus one (zero without fixed columns), for a
system in which circuits share committed fixed matrices
(`System::new_shared`). The slot list is checked against the circuits by
`KzgPackedShape::frames`.
`chain_policy` reads the two-key policy (`IXAUKG01`) of a chain whose
CompressGL stage is packed, authorizing the GL key at stage one and the
narrow key after it. -/
namespace MultiStark.Source

def kzgPackedDeserialize : Aiur.Modules.Program Nat := aiur⟦
module KzgPackedDeserialize {
  type Values=Lists::List<Field>;
  type Shapes=Lists::List<(Field,Field,Field)>;
  type Points=Lists::List<BN254G1::Point>;
  type Openings=KzgDeserialize::Openings;
  enum Commitment { Mk(KzgIO::Input,Shapes,Points) }
  enum Fixed { None, Some(Commitment), Shared(Commitment,Values) }
  enum Key { Mk(KzgIO::Input,Field,Field,BN254G1::Point,KzgIO::Input,Lists::List<KzgDeserialize::Circuit>,Fixed) }
  enum Witness { Mk(BN254G1::Point,[UInt8::U8;32]) }
  enum Proof { Mk(Values,Values,Commitment,Commitment,Commitment,Values,Openings,Openings,Openings,
    KzgDeserialize::FixedOpen,Values,Witness,Witness) }

  fn shapes(input:KzgIO::Input,count:Field)->(Shapes,KzgIO::Input) {
    match count {
      0=>(&(Lists::Node::Nil),input),
      _=>{
        let (log,input)=KzgIO::tag(input); let (width,input)=KzgIO::u32(input);
        let (next,input)=KzgIO::tag(input);
        assert_eq!(UInt32::less_than_fields(log,29),1,"packed matrix domain");
        assert_eq!(Fields::is_zero(width),0,"empty packed matrix");
        assert_eq!(next*(next-1),0,"packed matrix class");
        let (tail,input)=shapes(input,count-1);
        (&(Lists::Node::Cons((log,width,next),tail)),input)
      },
    }
  }

  fn commitment(bytes:KzgIO::Input)->Commitment {
    let input=KzgIO::magic(bytes,[73,88,80,83,72,67,48,50]);
    let (count,input)=KzgIO::u32(input); let (shapes,input)=shapes(input,count);
    let (count,input)=KzgIO::u32(input); let (points,input)=KzgDeserialize::points(input,count);
    KzgIO::finish(input); Commitment::Mk(bytes,shapes,points)
  }

  fn copies_of(circuit:KzgDeserialize::Circuit,copies:Field,tail:Lists::List<KzgDeserialize::Circuit>)
      ->Lists::List<KzgDeserialize::Circuit> {
    match copies {
      0=>tail,
      _=>&(Lists::Node::Cons(circuit,copies_of(circuit,copies-1,tail))),
    }
  }

  fn circuits(input:KzgIO::Input,count:Field,budget:Field,max_log:Field)->(Lists::List<KzgDeserialize::Circuit>,KzgIO::Input) {
    match count {
      0=>(&(Lists::Node::Nil),input),
      _=>{
        let (copies,input)=KzgIO::u32(input);
        assert_eq!(Fields::is_zero(copies),0,"packed circuit without copies");
        let (one,input)=KzgDeserialize::circuits(input,1,budget,max_log);
        let Lists::Node::Cons(circuit,_rest)=*one;
        let (tail,input)=circuits(input,count-1,budget,max_log);
        (copies_of(circuit,copies,tail),input)
      },
    }
  }

  inline fn vk_context_cv()->KzgBlake3::CV {
    [UInt32::from_bytes([UInt8::BYTE_101,UInt8::BYTE_150,UInt8::BYTE_8,UInt8::BYTE_215]),
     UInt32::from_bytes([UInt8::BYTE_199,UInt8::BYTE_179,UInt8::BYTE_81,UInt8::BYTE_45]),
     UInt32::from_bytes([UInt8::BYTE_51,UInt8::BYTE_28,UInt8::BYTE_55,UInt8::BYTE_30]),
     UInt32::from_bytes([UInt8::BYTE_161,UInt8::BYTE_18,UInt8::BYTE_78,UInt8::BYTE_50]),
     UInt32::from_bytes([UInt8::BYTE_255,UInt8::BYTE_251,UInt8::BYTE_85,UInt8::BYTE_179]),
     UInt32::from_bytes([UInt8::BYTE_74,UInt8::BYTE_138,UInt8::BYTE_43,UInt8::BYTE_64]),
     UInt32::from_bytes([UInt8::BYTE_137,UInt8::BYTE_108,UInt8::BYTE_37,UInt8::BYTE_216]),
     UInt32::from_bytes([UInt8::BYTE_194,UInt8::BYTE_57,UInt8::BYTE_244,UInt8::BYTE_177])]
  }

  inline fn u32_onto(v:Field,tail:Bytes::Stream)->Bytes::Stream {
    KzgIO::prepend4(UInt32::to_bytes(UInt32::from_field(v)),tail)
  }

  inline fn u64_onto(v:Field,tail:Bytes::Stream)->Bytes::Stream {
    let b=UInt32::to_bytes(UInt32::from_field(v));
    KzgIO::prepend8([b[0],b[1],b[2],b[3],UInt8::BYTE_0,UInt8::BYTE_0,UInt8::BYTE_0,UInt8::BYTE_0],tail)
  }

  fn roots_max_deg(roots:Values,degs:Values,n:Field,acc:Field)->Field {
    match *roots {
      Lists::Node::Nil=>acc,
      Lists::Node::Cons(r,rest)=>roots_max_deg(rest,degs,n,KzgDeserialize::field_max(acc,KzgDeserialize::prior_field(degs,n,r))),
    }
  }

  fn ids_max(xs:Values,acc:Field)->Field {
    match *xs {
      Lists::Node::Nil=>acc,
      Lists::Node::Cons(x,rest)=>ids_max(rest,KzgDeserialize::field_max(acc,x)),
    }
  }

  fn lookups_max_id(lks:Lists::List<KzgDeserialize::Lookup>,acc:Field)->Field {
    match *lks {
      Lists::Node::Nil=>acc,
      Lists::Node::Cons(lk,rest)=>{
        let KzgDeserialize::Lookup::Mk(m,args)=lk;
        lookups_max_id(rest,ids_max(args,KzgDeserialize::field_max(acc,m)))
      },
    }
  }

  fn ids_u32_onto(xs:Values,tail:Bytes::Stream)->Bytes::Stream {
    match *xs {
      Lists::Node::Nil=>tail,
      Lists::Node::Cons(x,rest)=>u32_onto(x,ids_u32_onto(rest,tail)),
    }
  }

  fn nodes_vk_onto(ns:Lists::List<KzgDeserialize::Node>,tail:Bytes::Stream)->Bytes::Stream {
    match *ns {
      Lists::Node::Nil=>tail,
      Lists::Node::Cons(nd,rest)=>{
        let rest_bytes=nodes_vk_onto(rest,tail);
        match nd {
          KzgDeserialize::Node::Const(v)=>&(Lists::Node::Cons(UInt8::BYTE_0,KzgIO::prepend32(KzgIO::scalar_bytes(v),rest_bytes))),
          KzgDeserialize::Node::Var(s,o,col)=>&(Lists::Node::Cons(UInt8::BYTE_1,&(Lists::Node::Cons(UInt8::from_field(s),&(Lists::Node::Cons(UInt8::from_field(o),u32_onto(col,rest_bytes))))))),
          KzgDeserialize::Node::Public(i)=>&(Lists::Node::Cons(UInt8::BYTE_2,u32_onto(i,rest_bytes))),
          KzgDeserialize::Node::First=>&(Lists::Node::Cons(UInt8::BYTE_3,rest_bytes)),
          KzgDeserialize::Node::Last=>&(Lists::Node::Cons(UInt8::BYTE_4,rest_bytes)),
          KzgDeserialize::Node::Transition=>&(Lists::Node::Cons(UInt8::BYTE_5,rest_bytes)),
          KzgDeserialize::Node::Add(a,b)=>&(Lists::Node::Cons(UInt8::BYTE_6,u32_onto(a,u32_onto(b,rest_bytes)))),
          KzgDeserialize::Node::Sub(a,b)=>&(Lists::Node::Cons(UInt8::BYTE_7,u32_onto(a,u32_onto(b,rest_bytes)))),
          KzgDeserialize::Node::Mul(a,b)=>&(Lists::Node::Cons(UInt8::BYTE_8,u32_onto(a,u32_onto(b,rest_bytes)))),
          KzgDeserialize::Node::Neg(a)=>&(Lists::Node::Cons(UInt8::BYTE_9,u32_onto(a,rest_bytes))),
        }
      },
    }
  }

  fn lookups_vk_onto(lks:Lists::List<KzgDeserialize::Lookup>,tail:Bytes::Stream)->Bytes::Stream {
    match *lks {
      Lists::Node::Nil=>tail,
      Lists::Node::Cons(lk,rest)=>{
        let KzgDeserialize::Lookup::Mk(m,args)=lk;
        u32_onto(m,u64_onto(Lists::length(args),ids_u32_onto(args,lookups_vk_onto(rest,tail))))
      },
    }
  }

  fn circuit_vk_onto(c:KzgDeserialize::Circuit,tail:Bytes::Stream)->Bytes::Stream {
    let KzgDeserialize::Circuit::Mk(s,ns,roots,lks,_mn,_fn)=c;
    let nc=Lists::length(ns);
    let degs=KzgDeserialize::build_degs(ns,&(Lists::Node::Nil),0);
    let umd=roots_max_deg(roots,degs,nc,0);
    let lplen=match *lks { Lists::Node::Nil=>0, _=>lookups_max_id(lks,0)+1 };
    let tail=u64_onto(Lists::length(lks),lookups_vk_onto(lks,tail));
    let tail=u64_onto(Lists::length(roots),ids_u32_onto(roots,tail));
    let tail=u64_onto(nc,nodes_vk_onto(ns,tail));
    let tail=u32_onto(umd,tail);
    let tail=u64_onto(lplen,tail);
    let tail=u64_onto(s[1],tail);
    let tail=u64_onto(s[0],tail);
    let tail=u64_onto(s[6],tail);
    let tail=u64_onto(4,tail);
    let tail=u64_onto(s[5],tail);
    let tail=u64_onto(Lists::length(lks),tail);
    let tail=u64_onto(s[2],tail);
    let tail=u64_onto(s[3],tail);
    u64_onto(s[4],tail)
  }

  fn circuits_vk_onto(cs:Lists::List<KzgDeserialize::Circuit>,tail:Bytes::Stream)->Bytes::Stream {
    match *cs {
      Lists::Node::Nil=>tail,
      Lists::Node::Cons(c,rest)=>circuit_vk_onto(c,circuits_vk_onto(rest,tail)),
    }
  }

  fn zero_bytes_onto(count:Field,tail:Bytes::Stream)->Bytes::Stream {
    match count {
      0=>tail,
      _=>&(Lists::Node::Cons(UInt8::BYTE_0,zero_bytes_onto(count-1,tail))),
    }
  }

  fn shapes_key_onto(shs:Shapes,tail:Bytes::Stream)->Bytes::Stream {
    match *shs {
      Lists::Node::Nil=>tail,
      Lists::Node::Cons(sh,rest)=>{
        let (log,width,next)=sh;
        &(Lists::Node::Cons(UInt8::from_field(log),&(Lists::Node::Cons(UInt8::from_field(next),u32_onto(width,shapes_key_onto(rest,tail))))))
      },
    }
  }

  fn input_bytes_onto(inp:KzgIO::Input,count:Field,tail:Bytes::Stream)->Bytes::Stream {
    match count {
      0=>tail,
      _=>{
        let (b,rest)=KzgIO::byte(inp);
        &(Lists::Node::Cons(b,input_bytes_onto(rest,count-1,tail)))
      },
    }
  }

  fn fixed_commit_key_onto(comm:Commitment,tail:Bytes::Stream)->Bytes::Stream {
    let Commitment::Mk(raw,shs,_pts)=comm;
    let inp=KzgIO::magic(raw,[73,88,80,83,72,67,48,50]);
    let (sc,inp)=KzgIO::u32(inp);
    let (_sh_bytes,inp)=KzgIO::read_bytes(inp,6*sc);
    let (pc,inp)=KzgIO::u32(inp);
    let pts_stream=input_bytes_onto(inp,32*pc,tail);
    &(Lists::Node::Cons(UInt8::BYTE_1,u64_onto(sc,shapes_key_onto(shs,u64_onto(pc,pts_stream)))))
  }

  fn some_indices_onto(cs:Lists::List<KzgDeserialize::Circuit>,cnt:Field,tail:Bytes::Stream)->Bytes::Stream {
    match *cs {
      Lists::Node::Nil=>tail,
      Lists::Node::Cons(c,rest)=>{
        let KzgDeserialize::Circuit::Mk(s,_ns,_rs,_lks,_mn,_fn)=c;
        match Fields::is_zero(s[3]) {
          1=>&(Lists::Node::Cons(UInt8::BYTE_0,some_indices_onto(rest,cnt,tail))),
          0=>&(Lists::Node::Cons(UInt8::BYTE_1,u64_onto(cnt,some_indices_onto(rest,cnt+1,tail)))),
        }
      },
    }
  }

  fn shared_indices_onto(slots:Values,tail:Bytes::Stream)->Bytes::Stream {
    match *slots {
      Lists::Node::Nil=>tail,
      Lists::Node::Cons(slot,rest)=>match Fields::is_zero(slot) {
        1=>&(Lists::Node::Cons(UInt8::BYTE_0,shared_indices_onto(rest,tail))),
        0=>&(Lists::Node::Cons(UInt8::BYTE_1,u64_onto(slot-1,shared_indices_onto(rest,tail)))),
      },
    }
  }

  fn assert_input_eq_stream(inp:KzgIO::Input,expected:Bytes::Stream)->() {
    match *expected {
      Lists::Node::Nil=>KzgIO::finish(inp),
      Lists::Node::Cons(eb,rest)=>{
        let (ab,inp2)=KzgIO::byte(inp);
        assert_eq!(UInt8::to_field(ab),UInt8::to_field(eb),"packed key transcript seed binding mismatch");
        assert_input_eq_stream(inp2,rest)
      },
    }
  }

  fn assert_seed_binds_key(seed:KzgIO::Input,seed_len:Field,cs:Lists::List<KzgDeserialize::Circuit>,
      total:Field,fixed_sec:Fixed)->() {
    assert_eq!(UInt32::less_than_fields(83,seed_len),1,"packed key transcript seed shorter than binding suffix");
    let vk_pre=u64_onto(1,&(Lists::Node::Cons(UInt8::BYTE_0,u64_onto(total,circuits_vk_onto(cs,&(Lists::Node::Nil))))));
    let vk_digest=Blake3::digest_bytes(KzgBlake3::hash_stream_with(vk_context_cv(),64,vk_pre));
    let fixed_body=match fixed_sec {
      Fixed::None=>zero_bytes_onto(total,&(Lists::Node::Cons(UInt8::BYTE_0,&(Lists::Node::Nil)))),
      Fixed::Some(comm)=>some_indices_onto(cs,0,fixed_commit_key_onto(comm,&(Lists::Node::Nil))),
      Fixed::Shared(comm,slots)=>shared_indices_onto(slots,fixed_commit_key_onto(comm,&(Lists::Node::Nil))),
    };
    let key_pre=&(Lists::Node::Cons(UInt8::BYTE_105,&(Lists::Node::Cons(UInt8::BYTE_120,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_112,&(Lists::Node::Cons(UInt8::BYTE_97,&(Lists::Node::Cons(UInt8::BYTE_99,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_101,&(Lists::Node::Cons(UInt8::BYTE_100,&(Lists::Node::Cons(UInt8::BYTE_45,&(Lists::Node::Cons(UInt8::BYTE_115,&(Lists::Node::Cons(UInt8::BYTE_104,&(Lists::Node::Cons(UInt8::BYTE_112,&(Lists::Node::Cons(UInt8::BYTE_108,&(Lists::Node::Cons(UInt8::BYTE_111,&(Lists::Node::Cons(UInt8::BYTE_110,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_115,&(Lists::Node::Cons(UInt8::BYTE_121,&(Lists::Node::Cons(UInt8::BYTE_115,&(Lists::Node::Cons(UInt8::BYTE_116,&(Lists::Node::Cons(UInt8::BYTE_101,&(Lists::Node::Cons(UInt8::BYTE_109,&(Lists::Node::Cons(UInt8::BYTE_45,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_101,&(Lists::Node::Cons(UInt8::BYTE_121,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_118,&(Lists::Node::Cons(UInt8::BYTE_49,&(Lists::Node::Cons(UInt8::BYTE_0,KzgIO::prepend32(vk_digest,u64_onto(total,fixed_body))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));
    let key_digest=Blake3::digest_bytes(KzgBlake3::hash_stream_with(Blake3::iv(),0,key_pre));
    let suffix_exp=&(Lists::Node::Cons(UInt8::BYTE_105,&(Lists::Node::Cons(UInt8::BYTE_120,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_97,&(Lists::Node::Cons(UInt8::BYTE_105,&(Lists::Node::Cons(UInt8::BYTE_117,&(Lists::Node::Cons(UInt8::BYTE_114,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_122,&(Lists::Node::Cons(UInt8::BYTE_103,&(Lists::Node::Cons(UInt8::BYTE_45,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_101,&(Lists::Node::Cons(UInt8::BYTE_121,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_118,&(Lists::Node::Cons(UInt8::BYTE_49,&(Lists::Node::Cons(UInt8::BYTE_0,KzgIO::prepend32(key_digest,&(Lists::Node::Cons(UInt8::BYTE_105,&(Lists::Node::Cons(UInt8::BYTE_120,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_109,&(Lists::Node::Cons(UInt8::BYTE_117,&(Lists::Node::Cons(UInt8::BYTE_108,&(Lists::Node::Cons(UInt8::BYTE_116,&(Lists::Node::Cons(UInt8::BYTE_105,&(Lists::Node::Cons(UInt8::BYTE_45,&(Lists::Node::Cons(UInt8::BYTE_115,&(Lists::Node::Cons(UInt8::BYTE_116,&(Lists::Node::Cons(UInt8::BYTE_97,&(Lists::Node::Cons(UInt8::BYTE_114,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_112,&(Lists::Node::Cons(UInt8::BYTE_97,&(Lists::Node::Cons(UInt8::BYTE_99,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_101,&(Lists::Node::Cons(UInt8::BYTE_100,&(Lists::Node::Cons(UInt8::BYTE_45,&(Lists::Node::Cons(UInt8::BYTE_115,&(Lists::Node::Cons(UInt8::BYTE_104,&(Lists::Node::Cons(UInt8::BYTE_112,&(Lists::Node::Cons(UInt8::BYTE_108,&(Lists::Node::Cons(UInt8::BYTE_111,&(Lists::Node::Cons(UInt8::BYTE_110,&(Lists::Node::Cons(UInt8::BYTE_107,&(Lists::Node::Cons(UInt8::BYTE_47,&(Lists::Node::Cons(UInt8::BYTE_118,&(Lists::Node::Cons(UInt8::BYTE_49,&(Lists::Node::Cons(UInt8::BYTE_0,&(Lists::Node::Nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))));
    let (_prefix,suffix_in)=KzgIO::read_bytes(seed,seed_len-84);
    assert_input_eq_stream(suffix_in,suffix_exp)
  }

  fn words(input:KzgIO::Input,count:Field)->(Values,KzgIO::Input) {
    match count {
      0=>(&(Lists::Node::Nil),input),
      _=>{let (head,input)=KzgIO::u32(input);let (tail,input)=words(input,count-1);
        (&(Lists::Node::Cons(head,tail)),input)},
    }
  }

  -- The key's fixed section, through the end of the key.
  fn fixed(input:KzgIO::Input,circuits:Field)->Fixed {
    let (tag,input)=KzgIO::tag(input);
    match tag {
      0=>{KzgIO::finish(input);Fixed::None},
      1=>{let (fixed,input)=KzgIO::blob(input);KzgIO::finish(input);Fixed::Some(commitment(fixed))},
      2=>{
        let (fixed,input)=KzgIO::blob(input);
        let (count,input)=KzgIO::u32(input);
        assert_eq!(count,circuits,"packed fixed slot count");
        let (slots,input)=words(input,count);KzgIO::finish(input);
        Fixed::Shared(commitment(fixed),slots)
      },
    }
  }

  fn witness(input:KzgIO::Input)->(Witness,KzgIO::Input) {
    let (bytes,input)=KzgIO::read32(input);
    (Witness::Mk(BN254G1::from_bytes(Blake3::address_to_fields(bytes)),bytes),input)
  }

  fn key(input:KzgIO::Input)->Key {
    let input=KzgIO::magic(input,[73,88,65,85,83,75,48,50]);
    let (seed_len,input)=KzgIO::u32(input);
    let (seed,input)=KzgIO::read_bytes(input,seed_len);
    let (max_log,input)=KzgIO::u32(input);
    assert_eq!(UInt32::less_than_fields(max_log,29),1,"packed trace cap exceeds Fr domain");
    assert_eq!(UInt32::less_than_fields(0,max_log),1,"packed trace cap below two rows");
    let (budget,input)=KzgIO::u32(input); KzgDeserialize::supported_power(budget,1,28);
    let (generator,input)=KzgIO::point(input);
    let (_gx,_gy,g_inf)=BN254G1::coordinates(generator);
    assert_eq!(g_inf,0,"KZG infinity generator");
    let (anchors,input)=KzgIO::read_bytes(input,128);
    let (count,input)=KzgIO::u32(input);
    assert_eq!(Fields::is_zero(count),0,"empty packed system");
    let (circuits,input)=circuits(input,count,budget,max_log);
    let total=Lists::length(circuits);
    let fixed_sec=fixed(input,total);
    assert_seed_binds_key(seed,seed_len,circuits,total,fixed_sec);
    Key::Mk(seed,max_log,budget,generator,anchors,circuits,fixed_sec)
  }

  inline fn chain_policy(input:KzgIO::Input)->KzgDeserialize::Policy {
    let input=KzgIO::magic(input,[73,88,65,85,75,71,48,49]);
    let (anchors,input)=KzgIO::read_bytes(input,128);
    let (gl_digest,input)=KzgIO::digest(input); let (gl_entry,input)=KzgIO::u32(input);
    let (bn_digest,input)=KzgIO::digest(input); let (bn_entry,input)=KzgIO::u32(input);
    KzgIO::finish(input); KzgDeserialize::Policy::Mk(anchors,gl_digest,gl_entry,bn_digest,bn_entry)
  }

  fn proof_tail(input:KzgIO::Input,active:Values,logs:Values,main:Commitment,stage2:Commitment,quotient:Commitment,
      accumulators:Values,mo:Openings,so:Openings,qo:Openings,fo:KzgDeserialize::FixedOpen)->Proof {
    let (count,input)=KzgIO::u32(input);let (extras,input)=KzgDeserialize::scalars(input,count);
    let (w1,input)=witness(input);let (w2,input)=witness(input);KzgIO::finish(input);
    Proof::Mk(active,logs,main,stage2,quotient,accumulators,mo,so,qo,fo,extras,w1,w2)
  }

  fn proof(input:KzgIO::Input)->Proof {
    let input=KzgIO::magic(input,[73,88,65,85,83,80,48,49]);
    let (count,input)=KzgIO::u32(input);let (active,input)=KzgDeserialize::tags(input,count);
    let (count,input)=KzgIO::u32(input);let (logs,input)=KzgDeserialize::tags(input,count);
    let (main,input)=KzgIO::blob(input);let main=commitment(main);
    let (stage2,input)=KzgIO::blob(input);let stage2=commitment(stage2);
    let (quotient,input)=KzgIO::blob(input);let quotient=commitment(quotient);
    let (count,input)=KzgIO::u32(input);let (accumulators,input)=KzgDeserialize::scalars(input,count);
    let (mo,input)=KzgDeserialize::openings(input);let (so,input)=KzgDeserialize::openings(input);
    let (qo,input)=KzgDeserialize::openings(input);let (tag,input)=KzgIO::tag(input);
    match tag {
      0=>proof_tail(input,active,logs,main,stage2,quotient,accumulators,mo,so,qo,KzgDeserialize::FixedOpen::None),
      1=>{let (fo,input)=KzgDeserialize::openings(input);
        proof_tail(input,active,logs,main,stage2,quotient,accumulators,mo,so,qo,KzgDeserialize::FixedOpen::Some(fo))},
    }
  }
}
⟧

end MultiStark.Source
