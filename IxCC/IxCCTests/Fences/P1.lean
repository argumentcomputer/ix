import IxCC.Src.Relevance.Proof.P1.Prefix
import IxCC.Recheck.Proof.FrontAccepted
import IxCC.Src.Relevance.Proof.P1.Facts
import IxCC.Recheck.Proof.Live
import IxCC.Recheck.Proof.LiveClosed
import IxCC.Recheck.Rc.Proof.Live

/-! Required axiom fences for parts of P1, relevance preservation (its definitions are
`Src.Relevance.Proof.P1.Defs`, whose `live_not_irr` is fenced in `Fences/Erase.lean`, as are its 25
cases and the theorem, `Src.Relevance.Proof.P1.Main`):
the prefix of a spine whose next argument is not read (`P1.Prefix`: `eval_shielded_prefix`,
`eval_erased_prefix` and the lemmas they rest on), and what the front end's acceptance gives
(`Recheck.Proof.FrontAccepted`: `front_accepted`, `shapeOk_of_run`), and L1's facts on the program SrcEval
runs (`P1.Facts`: `facts_modeEq`, from `Relevance.Proof.ModeEq`'s `check_modeEq` and `canonical_modeEq`),
and the narrowing of `Recheck.sound`'s escape under P1's root as a hypothesis (`Recheck.Proof.Live`:
`Front.goesWrong_live`, `sound_live`) and with `run_live` given (`Recheck.Proof.LiveClosed`:
`Front.goesWrong_live_closed`, `sound_live_closed`).
Expected messages are preserved verbatim. -/

/-! The prefix lemmas (`P1.Prefix`). -/

/-- info: 'IxCC.Src.Relevance.Proof.P1.bind_ok_inv' does not depend on any axioms -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.bind_ok_inv

/-- info: 'IxCC.Src.Relevance.Proof.P1.spine_go_acc' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.spine_go_acc

/-- info: 'IxCC.Src.Relevance.Proof.P1.spineL_app' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.spineL_app

/-- info: 'IxCC.Src.Relevance.Proof.P1.mkApps_spineL' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.mkApps_spineL

/-- info: 'IxCC.Src.Relevance.Proof.P1.lamRels_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.lamRels_eq

/-- info: 'IxCC.Src.Relevance.Proof.P1.alwaysIrr_irrAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.alwaysIrr_irrAt

/-- info: 'IxCC.Src.Relevance.Proof.P1.applySpine_lamChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.applySpine_lamChain

/-- info: 'IxCC.Src.Relevance.Proof.P1.applySpine_stuck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.applySpine_stuck

/-- info: 'IxCC.Src.Relevance.Proof.P1.applySpine_ignoresSlot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.applySpine_ignoresSlot

/-- info: 'IxCC.Src.Relevance.Proof.P1.relevantRefs_mono' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.relevantRefs_mono

/-- info: 'IxCC.Src.Relevance.Proof.P1.head_mem_relevantRefs' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.head_mem_relevantRefs

/-- info: 'IxCC.Src.Relevance.Proof.P1.spineC_head_lam' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.spineC_head_lam

/-- info: 'IxCC.Src.Relevance.Proof.P1.termC_lamBinder_erased' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.termC_lamBinder_erased

/-- info: 'IxCC.Src.Relevance.Proof.P1.body_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.body_prefix

/-- info: 'IxCC.Src.Relevance.Proof.P1.eval_shielded_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.eval_shielded_prefix

/-- info: 'IxCC.Src.Relevance.Proof.P1.eval_erased_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.eval_erased_prefix

/-! What the front end's acceptance gives (`Recheck.Proof.FrontAccepted`). -/

/-- info: 'IxCC.Recheck.front_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.front_accepted

/-- info: 'IxCC.Recheck.shapeOk_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.shapeOk_of_run

/-! L1's facts on the program SrcEval runs (`P1.Facts`, `Relevance.Proof.ModeEq`, `Proof.TermBEq`):
the relevance checks do not read application modes, which is all Lazify changes. -/

/-- info: 'IxCC.Src.Proof.term_eq_of_beq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Proof.term_eq_of_beq

/-- info: 'IxCC.Src.Program.ModeEq.symm' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms IxCC.Src.Program.ModeEq.symm

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.whnfType_me' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.whnfType_me

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.applyPis_me' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.applyPis_me

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.classifyTelescope_me' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.classifyTelescope_me

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.checkTermBinders_me' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.checkTermBinders_me

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.term_me' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.term_me

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.check_modeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.check_modeEq

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.check_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.check_reached

/-- info: 'IxCC.Src.Relevance.Proof.ModeEq.canonical_modeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.ModeEq.canonical_modeEq

/-- info: 'IxCC.Src.Relevance.Proof.P1.facts_modeEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Src.Relevance.Proof.P1.facts_modeEq

/-! The narrowing of `Recheck.sound`'s escape (`Recheck.Proof.Live`), with P1's root as the
hypothesis `RunLiveStmt`. -/

/-- info: 'IxCC.Recheck.Front.goesWrong_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Front.goesWrong_live

/-- info: 'IxCC.Recheck.sound_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.sound_live

/-! The narrowing with P1's root proved (`Recheck.Proof.LiveClosed`): `Front.goesWrong_live` and
`sound_live` given `run_live`. -/

/-- info: 'IxCC.Recheck.Front.goesWrong_live_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.Front.goesWrong_live_closed

/-- info: 'IxCC.Recheck.sound_live_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.sound_live_closed

/-! The narrowing on the plain-RC route (`Recheck.Rc.Proof.Live`). -/

/-- info: 'IxCC.Recheck.shapeOk_of_erase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.shapeOk_of_erase

/-- info: 'IxCC.Recheck.facts_of_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.facts_of_front

/-- info: 'IxCC.Recheck.live_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.live_of_run

/-- info: 'IxCC.Recheck.RcReplay.runFrontUnified_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runFrontUnified_facts

/-- info: 'IxCC.Recheck.RcReplay.runFrontUnified_shapeOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.runFrontUnified_shapeOk

/-- info: 'IxCC.Recheck.RcReplay.Front.goesWrong_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.Front.goesWrong_live

/-- info: 'IxCC.Recheck.RcReplay.sound_live' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.sound_live

/-- info: 'IxCC.Recheck.RcReplay.Front.goesWrong_live_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.Front.goesWrong_live_closed

/-- info: 'IxCC.Recheck.RcReplay.sound_live_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.sound_live_closed

/-- info: 'IxCC.Recheck.RcReplay.Front.runSortAgree_of_sortClosed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.Front.runSortAgree_of_sortClosed

/-- info: 'IxCC.Recheck.RcReplay.Front.goesWrong_live_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.Front.goesWrong_live_discharged

/-- info: 'IxCC.Recheck.RcReplay.sound_live_discharged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.sound_live_discharged

/-- info: 'IxCC.Recheck.RcReplay.Front.runSortAgree_of_graded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.Front.runSortAgree_of_graded

/-- info: 'IxCC.Recheck.RcReplay.Front.goesWrong_live_of_graded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.Front.goesWrong_live_of_graded

/-- info: 'IxCC.Recheck.RcReplay.sound_live_of_graded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Recheck.RcReplay.sound_live_of_graded
