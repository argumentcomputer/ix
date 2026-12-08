import IxCC.X86.Ct.ProofMem

/-!
# Flag, Semantic, Self-Zeroing, and Stack-Offset Soundness Lemmas

Proves:
- Flag definedness and public-flag preservation (`flags_test_sameDefined`,
  `flags_restrict_sameDefined`, `flags_restrict_eq_of_pub`, `flags_merge_sameDefined`,
  `flags_merge_pub`),
- Exhaustive constant-time semantic preservation `sem_ct_sound` over all 48
  mnemonics in `IxCC.X86.Table`,
- Self-zeroing idioms (`xor r, r`, `sub r, r`, `pxor xmm, xmm`),
- Exact `spOff` tracking (`applySpOffTracking_sound`).
-/

namespace IxCC.X86.Ct

open IxCC.X86

/-! ## Flag Definedness & Preservation -/

theorem flags_test_sameDefined {f₁ f₂ : ByteEval.Flags} (hdef : FlagsSameDefined f₁ f₂)
    (cond : Condition) : (f₁.test cond).isSome = (f₂.test cond).isSome := by
  have hcf : f₁.carry.isSome = f₂.carry.isSome := hdef .cf
  have hzf : f₁.zero.isSome = f₂.zero.isSome := hdef .zf
  have hsf : f₁.sign.isSome = f₂.sign.isSome := hdef .sf
  have hof : f₁.overflow.isSome = f₂.overflow.isSome := hdef .of
  cases cond <;> simp only [ByteEval.Flags.test, Option.isSome_map]
  · exact hzf
  · exact hzf
  · exact hcf
  · cases h1 : f₁.carry <;> cases h2 : f₂.carry <;>
      cases z1 : f₁.zero <;> cases z2 : f₂.zero <;> simp_all
  · cases h1 : f₁.carry <;> cases h2 : f₂.carry <;>
      cases z1 : f₁.zero <;> cases z2 : f₂.zero <;> simp_all
  · exact hcf
  · cases s1 : f₁.sign <;> cases s2 : f₂.sign <;>
      cases o1 : f₁.overflow <;> cases o2 : f₂.overflow <;> simp_all
  · cases s1 : f₁.sign <;> cases s2 : f₂.sign <;>
      cases o1 : f₁.overflow <;> cases o2 : f₂.overflow <;>
      cases z1 : f₁.zero <;> cases z2 : f₂.zero <;> simp_all
  · cases s1 : f₁.sign <;> cases s2 : f₂.sign <;>
      cases o1 : f₁.overflow <;> cases o2 : f₂.overflow <;>
      cases z1 : f₁.zero <;> cases z2 : f₂.zero <;> simp_all
  · cases s1 : f₁.sign <;> cases s2 : f₂.sign <;>
      cases o1 : f₁.overflow <;> cases o2 : f₂.overflow <;> simp_all

theorem flags_restrict_sameDefined {f₁ f₂ : ByteEval.Flags} (hdef : FlagsSameDefined f₁ f₂)
    (reads : List Flag) : FlagsSameDefined (f₁.restrict reads) (f₂.restrict reads) := by
  have hcf : f₁.carry.isSome = f₂.carry.isSome := hdef .cf
  have hzf : f₁.zero.isSome = f₂.zero.isSome := hdef .zf
  have hsf : f₁.sign.isSome = f₂.sign.isSome := hdef .sf
  have hof : f₁.overflow.isSome = f₂.overflow.isSome := hdef .of
  intro fl
  cases fl <;> simp only [ByteEval.Flags.get, ByteEval.Flags.restrict] <;>
    split <;> first | rfl | exact hcf | exact hzf | exact hsf | exact hof

theorem flags_restrict_eq_of_pub {abs : AbsState} {f₁ f₂ : ByteEval.Flags}
    (hpub : ∀ fl : Flag, abs.flag.get fl = .pub → f₁.get fl = f₂.get fl)
    {reads : List Flag} (hreads : readFlagsSec abs reads = .pub) :
    f₁.restrict reads = f₂.restrict reads := by
  have hmem : ∀ fl ∈ reads, f₁.get fl = f₂.get fl := by
    induction reads with
    | nil => intro fl h; cases h
    | cons hd tl ih =>
        simp only [readFlagsSec] at hreads
        obtain ⟨hhd, htl⟩ := Sec.join_eq_pub hreads
        intro fl hfl
        rcases List.mem_cons.mp hfl with rfl | hmemTl
        · exact hpub fl hhd
        · exact ih htl fl hmemTl
  have hcont : ∀ fl, reads.contains fl = true → f₁.get fl = f₂.get fl := fun fl hc =>
    hmem fl (List.contains_iff_mem.mp hc)
  have hcf := hcont .cf
  have hzf := hcont .zf
  have hsf := hcont .sf
  have hof := hcont .of
  simp only [ByteEval.Flags.get] at hcf hzf hsf hof
  simp only [ByteEval.Flags.restrict]
  congr 1 <;> split <;> simp_all

theorem flags_merge_sameDefined {f₁ f₂ c₁ c₂ : ByteEval.Flags}
    (hf : FlagsSameDefined f₁ f₂) (hc : FlagsSameDefined c₁ c₂)
    (eff : Flag → FlagEffect) :
    FlagsSameDefined (f₁.merge eff c₁) (f₂.merge eff c₂) := by
  intro fl
  have hget : ∀ (b c : ByteEval.Flags), (b.merge eff c).get fl = (eff fl).pick (b.get fl) (c.get fl) := by
    intro b c; cases fl <;> rfl
  rw [hget, hget]
  cases eff fl <;> simp only [FlagEffect.pick]
  · exact hc fl
  · exact hf fl

theorem flags_merge_pub {abs : AbsState} {f₁ f₂ c₁ c₂ : ByteEval.Flags}
    (hf : ∀ fl, abs.flag.get fl = .pub → f₁.get fl = f₂.get fl)
    {flagSec : Sec} (hc : flagSec = .pub → c₁ = c₂)
    (eff : Flag → FlagEffect) :
    ∀ fl, (abs.updateFlags eff flagSec).flag.get fl = .pub →
      (f₁.merge eff c₁).get fl = (f₂.merge eff c₂).get fl := by
  intro fl hfl
  simp only [AbsState.updateFlags, FlagMap.get_ofFlag] at hfl
  have hget : ∀ (b c : ByteEval.Flags), (b.merge eff c).get fl = (eff fl).pick (b.get fl) (c.get fl) := by
    intro b c; cases fl <;> rfl
  rw [hget, hget]
  cases heff : eff fl with
  | set => rw [heff] at hfl; simp only [FlagEffect.pick, hc hfl]
  | unchanged => rw [heff] at hfl; simp only [FlagEffect.pick]; exact hf fl hfl
  | undefined => rw [heff] at hfl; cases hfl

theorem flags_merge_pub_forOp {abs : AbsState} {o : Op} {args : List Arg}
    {f₁ f₂ c₁ c₂ : ByteEval.Flags}
    (hf : ∀ fl, abs.flag.get fl = .pub → f₁.get fl = f₂.get fl)
    {flagSec : Sec} (hc : flagSec = .pub → c₁ = c₂)
    (eff : Flag → FlagEffect) :
    ∀ fl, (abs.updateFlagsForOp o args eff flagSec).flag.get fl = .pub →
      (f₁.merge eff c₁).get fl = (f₂.merge eff c₂).get fl := by
  intro fl hfl
  simp only [AbsState.updateFlagsForOp, FlagMap.get_ofFlag] at hfl
  have hget : ∀ (b c : ByteEval.Flags), (b.merge eff c).get fl = (eff fl).pick (b.get fl) (c.get fl) := by
    intro b c; cases fl <;> rfl
  rw [hget, hget]
  cases heff : eff fl with
  | unchanged => rw [heff] at hfl; simp only [FlagEffect.pick]; exact hf fl hfl
  | undefined => rw [heff] at hfl; cases hfl
  | set =>
      rw [heff] at hfl
      dsimp only at hfl
      have hsec : flagSec = .pub := by
        split at hfl
        · split at hfl
          · split at hfl
            · exact (Sec.join_eq_pub hfl).2
            · split at hfl
              · cases hfl
              · split at hfl
                · cases hfl
                · split at hfl
                  · exact (Sec.join_eq_pub hfl).2
                  · exact hfl
          · split at hfl
            · cases hfl
            · exact (Sec.join_eq_pub hfl).2
        · exact hfl
      simp only [FlagEffect.pick, hc hsec]

/-! ## Exhaustive Constant-Time Semantic Lemma (`sem_ct_sound`) -/

/-- Constant-time input agreement precondition for a scalar row's semantic function. -/
def SemSafeInputs (o : Op) (inputs₁ inputs₂ : List Word) : Prop :=
  inputs₁.length = inputs₂.length ∧
  ((o.mn = .div ∨ o.mn = .idiv) → inputs₁ = inputs₂) ∧
  (o.mn = .bsr → inputs₁.drop 1 = inputs₂.drop 1) ∧
  ((o.mn = .shl ∨ o.mn = .shr ∨ o.mn = .sar ∨ o.mn = .rol ∨ o.mn = .ror) →
    inputs₁[1]? = inputs₂[1]?) ∧
  ((o.mn = .shlx ∨ o.mn = .shrx ∨ o.mn = .sarx) →
    inputs₁[1]? = inputs₂[1]?)

/-- Relational agreement of `Except SemFault SemOut`: either both fail with the
exact same `SemFault`, or both succeed with identically-defined flags. -/
def ExceptSemRel : Except SemFault SemOut → Except SemFault SemOut → Prop
  | .error f₁, .error f₂ => f₁ = f₂
  | .ok o₁, .ok o₂ => FlagsSameDefined o₁.flags o₂.flags
  | _, _ => False

private theorem flagsSameDefined_refl (f : ByteEval.Flags) : FlagsSameDefined f f :=
  fun _ => rfl

private theorem resultFlags_sameDefined {n : Nat} (r₁ r₂ : BitVec n) (c₁ o₁ c₂ o₂ : Bool) :
    FlagsSameDefined (ByteEval.resultFlags r₁ c₁ o₁) (ByteEval.resultFlags r₂ c₂ o₂) := by
  intro fl; cases fl <;> rfl

private theorem aluFlags_sameDefined (op : AluOp) (w : Width) (l₁ r₁ l₂ r₂ : Word) :
    FlagsSameDefined (ByteEval.aluFlags op w l₁ r₁) (ByteEval.aluFlags op w l₂ r₂) := by
  cases op <;> simp only [ByteEval.aluFlags, ByteEval.addFlags, ByteEval.subFlags] <;>
    apply resultFlags_sameDefined

private theorem shiftFlags_sameDefined (op : ShiftOp) (w : Width) (v₁ v₂ : Word) (cnt : Nat) :
    FlagsSameDefined (ByteEval.shiftFlags op w v₁ cnt) (ByteEval.shiftFlags op w v₂ cnt) := by
  intro fl
  unfold ByteEval.shiftFlags
  split
  · rfl
  · cases fl <;> simp only [ByteEval.Flags.get] <;>
      first | rfl | (split <;> first | rfl | (cases op <;> simp only [Option.isSome_map] <;> (try split) <;> rfl))

private theorem rotateFlags_sameDefined (op : RotateOp) (w : Width) (v₁ v₂ : Word) (cnt : Nat) :
    FlagsSameDefined (ByteEval.rotateFlags op w v₁ cnt) (ByteEval.rotateFlags op w v₂ cnt) := by
  intro fl
  unfold ByteEval.rotateFlags
  split
  · rfl
  · cases fl <;> simp only [ByteEval.Flags.get] <;> (try split) <;> rfl

/-- Generic helper for total, flagless semantic functions (always `.ok` with `flags = {}`). -/
private theorem flagless_sem_ct {f : SemIn → Except SemFault SemOut}
    (hf : ∀ x, ∃ r imp t, f x = .ok ⟨r, imp, {}, t⟩) (x₁ x₂ : SemIn) :
    ExceptSemRel (f x₁) (f x₂) := by
  obtain ⟨r₁, i₁, t₁, h₁⟩ := hf x₁
  obtain ⟨r₂, i₂, t₂, h₂⟩ := hf x₂
  rw [h₁, h₂]
  exact flagsSameDefined_refl {}

private theorem aluSem_ct (op : AluOp) (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) :
    ExceptSemRel (Table.aluSem op w ⟨i₁, f₁⟩) (Table.aluSem op w ⟨i₂, f₂⟩) := by
  rcases i₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  exact aluFlags_sameDefined op w a₁ b₁ a₂ b₂

private theorem cmpSem_ct (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) :
    ExceptSemRel (Table.cmpSem w ⟨i₁, f₁⟩) (Table.cmpSem w ⟨i₂, f₂⟩) := by
  rcases i₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  exact aluFlags_sameDefined .sub w a₁ b₁ a₂ b₂

private theorem testSem_ct (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) :
    ExceptSemRel (Table.testSem w ⟨i₁, f₁⟩) (Table.testSem w ⟨i₂, f₂⟩) := by
  rcases i₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  exact aluFlags_sameDefined .and w a₁ b₁ a₂ b₂

private theorem adcSem_ct (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) (hdef : FlagsSameDefined f₁ f₂) :
    ExceptSemRel (Table.adcSem w ⟨i₁, f₁⟩) (Table.adcSem w ⟨i₂, f₂⟩) := by
  have hcf : f₁.carry.isSome = f₂.carry.isSome := hdef .cf
  rcases i₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  simp only [Table.adcSem]
  cases hc₁ : f₁.carry <;> cases hc₂ : f₂.carry <;> simp_all [ExceptSemRel]
  unfold ByteEval.adcFlags
  apply resultFlags_sameDefined

private theorem sbbSem_ct (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) (hdef : FlagsSameDefined f₁ f₂) :
    ExceptSemRel (Table.sbbSem w ⟨i₁, f₁⟩) (Table.sbbSem w ⟨i₂, f₂⟩) := by
  have hcf : f₁.carry.isSome = f₂.carry.isSome := hdef .cf
  rcases i₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  simp only [Table.sbbSem]
  cases hc₁ : f₁.carry <;> cases hc₂ : f₂.carry <;> simp_all [ExceptSemRel]
  unfold ByteEval.sbbFlags
  apply resultFlags_sameDefined

private theorem mulSem_ct (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) :
    ExceptSemRel (Table.mulSem w ⟨i₁, f₁⟩) (Table.mulSem w ⟨i₂, f₂⟩) := by
  rcases i₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  intro fl; cases fl <;> rfl

private theorem shiftSem_ct (op : ShiftOp) (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) (hcnt : i₁[1]? = i₂[1]?) :
    ExceptSemRel (Table.shiftSem op w ⟨i₁, f₁⟩) (Table.shiftSem op w ⟨i₂, f₂⟩) := by
  rcases i₁ with _ | ⟨v₁, _ | ⟨c₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨v₂, _ | ⟨c₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hcnt
  subst hcnt
  exact shiftFlags_sameDefined op w v₁ v₂ _

private theorem rotateSem_ct (op : RotateOp) (w : Width) {i₁ i₂ : List Word} {f₁ f₂ : ByteEval.Flags}
    (hlen : i₁.length = i₂.length) (hcnt : i₁[1]? = i₂[1]?) :
    ExceptSemRel (Table.rotateSem op w ⟨i₁, f₁⟩) (Table.rotateSem op w ⟨i₂, f₂⟩) := by
  rcases i₁ with _ | ⟨v₁, _ | ⟨c₁, _ | _⟩⟩ <;> rcases i₂ with _ | ⟨v₂, _ | ⟨c₂, _ | _⟩⟩ <;>
    try (simp at hlen) <;> try exact flagsSameDefined_refl _
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hcnt
  subst hcnt
  exact rotateFlags_sameDefined op w v₁ v₂ _

private theorem arithDesc_sem (a : Table.Arith) (w : Width) (f : OpEn) :
    (Table.arithDesc a w f).sem = a.sem w := by cases f <;> rfl
private theorem carryArithDesc_sem (n : String) (d : Nat) (wide : UInt8)
    (sem : Width → SemIn → Except SemFault SemOut) (w : Width) (f : OpEn) :
    (Table.carryArithDesc n d wide sem w f).sem = sem w := by cases f <;> rfl
private theorem movDesc_sem (w : Width) (f : OpEn) :
    (Table.movDesc w f).sem = Table.moveSem := by cases f <;> rfl
private theorem imulDesc_sem (w : Width) (f : OpEn) :
    (Table.imulDesc w f).sem = Table.mulSem w := by cases f <;> rfl
private theorem testDesc_sem (w : Width) (f : OpEn) :
    (Table.testDesc w f).sem = Table.testSem w := by cases f <;> rfl
private theorem shiftDesc_sem (op : ShiftOp) (w : Width) (f : OpEn) :
    (Table.shiftDesc op w f).sem = Table.shiftSem op w := by cases f <;> rfl
private theorem rotateDesc_sem (op : RotateOp) (w : Width) (f : OpEn) :
    (Table.rotateDesc op w f).sem = Table.rotateSem op w := by cases f <;> rfl
private theorem movdquDesc_sem (f : OpEn) :
    (Table.movdquDesc f).sem = Table.controlSem := by cases f <;> rfl
private theorem movdDesc_sem (f : OpEn) :
    (Table.movdDesc f).sem = Table.controlSem := by cases f <;> rfl
private theorem movqDesc_sem (f : OpEn) :
    (Table.movqDesc f).sem = Table.controlSem := by cases f <;> rfl
private theorem jmpDesc_sem (w s : Width) :
    (Table.jmpDesc w s).sem = Table.controlSem := by cases w <;> cases s <;> rfl

/-- Exhaustive semantic constant-time lemma covering ALL 48 mnemonics of `IxCC.X86.Table`:
under `SemSafeInputs` and `FlagsSameDefined`, `(desc o).sem` either raises the exact
same `SemFault` in both executions or succeeds with identically-defined flags. -/
theorem sem_ct_sound (o : Op) {inputs₁ inputs₂ : List Word} {obs₁ obs₂ : ByteEval.Flags}
    (hsafe : SemSafeInputs o inputs₁ inputs₂) (hdef : FlagsSameDefined obs₁ obs₂) :
    ExceptSemRel ((desc o).sem ⟨inputs₁, obs₁⟩) ((desc o).sem ⟨inputs₂, obs₂⟩) := by
  obtain ⟨hlen, hdiv, hbsr, hsh, _⟩ := hsafe
  cases hmn : o.mn with
  | add => rw [desc, hmn, arithDesc_sem]; exact aluSem_ct .add o.w hlen
  | or  => rw [desc, hmn, arithDesc_sem]; exact aluSem_ct .or o.w hlen
  | and => rw [desc, hmn, arithDesc_sem]; exact aluSem_ct .and o.w hlen
  | sub => rw [desc, hmn, arithDesc_sem]; exact aluSem_ct .sub o.w hlen
  | xor => rw [desc, hmn, arithDesc_sem]; exact aluSem_ct .xor o.w hlen
  | cmp => rw [desc, hmn, arithDesc_sem]; exact cmpSem_ct o.w hlen
  | test => rw [desc, hmn, testDesc_sem]; exact testSem_ct o.w hlen
  | adc => rw [desc, hmn, Table.adcDesc, carryArithDesc_sem]; exact adcSem_ct o.w hlen hdef
  | sbb => rw [desc, hmn, Table.sbbDesc, carryArithDesc_sem]; exact sbbSem_ct o.w hlen hdef
  | adcx =>
      have hcf : obs₁.carry.isSome = obs₂.carry.isSome := hdef .cf
      simp only [desc, hmn, Table.adcxDesc, Table.adcxSem]
      rcases inputs₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
        rcases inputs₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      cases hc₁ : obs₁.carry <;> cases hc₂ : obs₂.carry <;> simp_all [ExceptSemRel]
      intro fl; cases fl <;> simp [ByteEval.Flags.get, ByteEval.adcFlags, ByteEval.resultFlags]
  | adox =>
      have hof : obs₁.overflow.isSome = obs₂.overflow.isSome := hdef .of
      simp only [desc, hmn, Table.adoxDesc, Table.adoxSem]
      rcases inputs₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;>
        rcases inputs₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      cases ho₁ : obs₁.overflow <;> cases ho₂ : obs₂.overflow <;> simp_all [ExceptSemRel]
      intro fl; cases fl <;> simp [ByteEval.Flags.get, ByteEval.adcFlags, ByteEval.resultFlags]
  | not =>
      simp only [desc, hmn]
      exact flagless_sem_ct (fun x => by
        rcases x with ⟨_ | ⟨v, _ | _⟩, fl⟩ <;> exact ⟨_, _, _, rfl⟩) ..
  | neg =>
      simp only [desc, hmn, Table.negDesc, Table.negSem]
      rcases inputs₁ with _ | ⟨_, _ | _⟩ <;> rcases inputs₂ with _ | ⟨_, _ | _⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      dsimp only [ExceptSemRel]
      apply aluFlags_sameDefined
  | dec =>
      simp only [desc, hmn, Table.decDesc, Table.decSem]
      rcases inputs₁ with _ | ⟨_, _ | _⟩ <;> rcases inputs₂ with _ | ⟨_, _ | _⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      intro fl; cases fl <;> simp [ByteEval.Flags.get, ByteEval.aluFlags, ByteEval.subFlags, ByteEval.resultFlags]
  | popcnt =>
      simp only [desc, hmn, Table.popcntDesc, Table.popcntSem]
      rcases inputs₁ with _ | ⟨_, _ | _⟩ <;> rcases inputs₂ with _ | ⟨_, _ | _⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      intro fl; cases fl <;> rfl
  | lzcnt =>
      simp only [desc, hmn, Table.lzcntDesc, Table.lzcntSem]
      rcases inputs₁ with _ | ⟨_, _ | _⟩ <;> rcases inputs₂ with _ | ⟨_, _ | _⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      intro fl; cases fl <;> rfl
  | tzcnt =>
      simp only [desc, hmn, Table.tzcntDesc, Table.tzcntSem]
      rcases inputs₁ with _ | ⟨_, _ | _⟩ <;> rcases inputs₂ with _ | ⟨_, _ | _⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      intro fl; cases fl <;> rfl
  | mov =>
      rw [desc, hmn, movDesc_sem]
      exact flagless_sem_ct (fun x => by
        rcases x with ⟨_ | ⟨v, _ | _⟩, fl⟩ <;> exact ⟨_, _, _, rfl⟩) ..
  | movzx | movsx | movsxd | lea | bswap | cdq | cqo | push | pop =>
      simp only [desc, hmn]
      exact flagless_sem_ct (fun x => by
        rcases x with ⟨_ | ⟨v, _ | _⟩, fl⟩ <;> exact ⟨_, _, _, rfl⟩) ..
  | call | ret =>
      simp only [desc, hmn]
      exact flagsSameDefined_refl {}
  | jmp =>
      rw [desc, hmn, jmpDesc_sem]
      exact flagsSameDefined_refl {}
  | rorx | shlx | shrx | sarx | mulx =>
      simp only [desc, hmn]
      exact flagless_sem_ct (fun x => by
        rcases x with ⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩, fl⟩ <;> exact ⟨_, _, _, rfl⟩) ..
  | imul => rw [desc, hmn, imulDesc_sem]; exact mulSem_ct o.w hlen
  | mul =>
      simp only [desc, hmn, Table.umulDesc, Table.umulSem]
      rcases inputs₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases inputs₂ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      intro fl; cases fl <;> rfl
  | shl => rw [desc, hmn, shiftDesc_sem]; exact shiftSem_ct .shl o.w hlen (hsh (by simp [hmn]))
  | shr => rw [desc, hmn, shiftDesc_sem]; exact shiftSem_ct .shr o.w hlen (hsh (by simp [hmn]))
  | sar => rw [desc, hmn, shiftDesc_sem]; exact shiftSem_ct .sar o.w hlen (hsh (by simp [hmn]))
  | rol => rw [desc, hmn, rotateDesc_sem]; exact rotateSem_ct .rol o.w hlen (hsh (by simp [hmn]))
  | ror => rw [desc, hmn, rotateDesc_sem]; exact rotateSem_ct .ror o.w hlen (hsh (by simp [hmn]))
  | div =>
      have heq := hdiv (Or.inl hmn); subst heq
      simp only [desc, hmn, Table.divDesc, Table.divSem]
      rcases inputs₁ with _ | ⟨d, _ | ⟨lo, _ | ⟨hi, _ | _⟩⟩⟩ <;> try exact flagsSameDefined_refl _
      dsimp only
      split <;> first | exact rfl | exact flagsSameDefined_refl _
  | idiv =>
      have heq := hdiv (Or.inr hmn); subst heq
      simp only [desc, hmn, Table.idivDesc, Table.idivSem]
      rcases inputs₁ with _ | ⟨d, _ | ⟨lo, _ | ⟨hi, _ | _⟩⟩⟩ <;> try exact flagsSameDefined_refl _
      dsimp only
      split <;> first | exact rfl | exact flagsSameDefined_refl _
  | bsr =>
      have heq := hbsr hmn
      simp only [desc, hmn, Table.bsrDesc, Table.bsrSem]
      rcases inputs₁ with _ | ⟨_, _ | ⟨s₁, _ | _⟩⟩ <;> rcases inputs₂ with _ | ⟨_, _ | ⟨s₂, _ | _⟩⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      dsimp only
      split <;> first | exact rfl | exact flagsSameDefined_refl _
  | setcc cond =>
      simp only [desc, hmn, Table.setccDesc, Table.setccSem]
      have ht := flags_test_sameDefined hdef cond
      cases h1 : obs₁.test cond <;> cases h2 : obs₂.test cond <;>
        simp_all [ExceptSemRel, flagsSameDefined_refl]
  | cmovcc cond =>
      simp only [desc, hmn, Table.cmovDesc, Table.cmovSem]
      have ht := flags_test_sameDefined hdef cond
      rcases inputs₁ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> rcases inputs₂ with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;>
        try (simp at hlen) <;> try exact flagsSameDefined_refl _
      cases h1 : obs₁.test cond <;> cases h2 : obs₂.test cond <;>
        simp_all [ExceptSemRel, flagsSameDefined_refl]
  | jcc cond =>
      simp only [desc, hmn, Table.jccDesc, Table.jccSem]
      have ht := flags_test_sameDefined hdef cond
      cases h1 : obs₁.test cond <;> cases h2 : obs₂.test cond <;>
        simp_all [ExceptSemRel, flagsSameDefined_refl]
  | movdqu => rw [desc, hmn, movdquDesc_sem]; exact flagsSameDefined_refl _
  | movd => rw [desc, hmn, movdDesc_sem]; exact flagsSameDefined_refl _
  | movq => rw [desc, hmn, movqDesc_sem]; exact flagsSameDefined_refl _
  | movdqa | pxor | por | pand | paddb | paddd | paddq | psubb | psubd
  | pslld | psrld | punpckldq | punpckhdq | pshufd | pcmpeqb | pcmpeqd | pmovmskb
  | pshufb | aesenc | aesenclast | aesdec | aesdeclast | aesimc | aeskeygenassist | pclmulqdq =>
      simp only [desc, hmn]
      exact flagsSameDefined_refl _

/-! ## Self-Zeroing & Stack-Offset Tracking -/

private theorem bitvec_sub_self_usubOverflow {n : Nat} (x : BitVec n) :
    BitVec.usubOverflow x x = false := by simp [BitVec.usubOverflow]

private theorem int_two_pow_pos : ∀ k : Nat, (0 : Int) < (2 : Int) ^ k
  | 0 => by decide
  | k + 1 => by
      have ih := int_two_pow_pos k
      change (0 : Int) < (2 : Int) ^ k * 2
      omega

private theorem bitvec_sub_self_ssubOverflow {n : Nat} (x : BitVec n) :
    BitVec.ssubOverflow x x = false := by
  simp [BitVec.ssubOverflow]
  have h := int_two_pow_pos (n - 1)
  omega

theorem isScalarSelfZero_sem_eq {o : Op} {args : List Arg}
    (hz : isScalarSelfZero o args = true) (c₁ c₂ : Core) (obs₁ obs₂ : ByteEval.Flags) :
    ∃ (r : GPR) (out : SemOut),
      args = [.reg r, .reg r] ∧
      o.inputs args c₁ = .ok [c₁.readReg r, c₁.readReg r] ∧
      o.inputs args c₂ = .ok [c₂.readReg r, c₂.readReg r] ∧
      (desc o).sem ⟨[c₁.readReg r, c₁.readReg r], obs₁⟩ = .ok out ∧
      (desc o).sem ⟨[c₂.readReg r, c₂.readReg r], obs₂⟩ = .ok out := by
  unfold isScalarSelfZero at hz
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hz
  obtain ⟨⟨⟨hmn, _⟩, hform⟩, hargs⟩ := hz
  split at hargs
  · rename_i r₁ r₂
    simp only [beq_iff_eq] at hargs
    subst hargs
    refine ⟨r₁, { results := [0], flags := ByteEval.resultFlags (0 : BitVec o.w.bits) false false }, rfl, ?_⟩
    rcases hmn with hmn | hmn <;> rcases hform with hform | hform
    · simp [hmn, hform, desc, Op.inputs, readSlots, readImplicits, Table.arithDesc,
        Table.xorArith, Table.Arith.role, Table.Arith.sem, Table.rmSlot, Table.regSlot,
        Arg.load, Table.aluSem, AluOp.eval, ByteEval.aluFlags,
        bind, Except.bind, pure, Except.pure]
    · simp [hmn, hform, desc, Op.inputs, readSlots, readImplicits, Table.arithDesc,
        Table.xorArith, Table.Arith.role, Table.Arith.sem, Table.rmSlot, Table.regSlot,
        Arg.load, Table.aluSem, AluOp.eval, ByteEval.aluFlags,
        bind, Except.bind, pure, Except.pure]
    · simp [hmn, hform, desc, Op.inputs, readSlots, readImplicits, Table.arithDesc,
        Table.subArith, Table.Arith.role, Table.Arith.sem, Table.rmSlot, Table.regSlot,
        Arg.load, Table.aluSem, AluOp.eval, ByteEval.aluFlags,
        ByteEval.subFlags, bitvec_sub_self_usubOverflow, bitvec_sub_self_ssubOverflow,
        bind, Except.bind, pure, Except.pure]
    · simp [hmn, hform, desc, Op.inputs, readSlots, readImplicits, Table.arithDesc,
        Table.subArith, Table.Arith.role, Table.Arith.sem, Table.rmSlot, Table.regSlot,
        Arg.load, Table.aluSem, AluOp.eval, ByteEval.aluFlags,
        ByteEval.subFlags, bitvec_sub_self_usubOverflow, bitvec_sub_self_ssubOverflow,
        bind, Except.bind, pure, Except.pure]
  · cases hargs

theorem isVecSelfZero_eq {o : Op} {args : List Arg}
    (hz : isVecSelfZero o args = true) (c₁ c₂ : Core) :
    ∃ (x : XMM) (f : List RegVal → List RegVal),
      args = [.xmm x, .xmm x] ∧
      (desc o).vecSem = some f ∧
      readVecSlots c₁ (desc o).slots args = .ok [.vec (c₁.readXmm x), .vec (c₁.readXmm x)] ∧
      readVecSlots c₂ (desc o).slots args = .ok [.vec (c₂.readXmm x), .vec (c₂.readXmm x)] ∧
      f [.vec (c₁.readXmm x), .vec (c₁.readXmm x)] = [.vec 0] ∧
      f [.vec (c₂.readXmm x), .vec (c₂.readXmm x)] = [.vec 0] := by
  unfold isVecSelfZero at hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  obtain ⟨hmn, hargs⟩ := hz
  split at hargs
  · rename_i x₁ x₂
    simp only [beq_iff_eq] at hargs
    subst hargs
    refine ⟨x₁, Table.vecBinSem (· ^^^ ·), rfl, by simp [hmn, desc, Table.vecBinDesc], ?_⟩
    simp [hmn, desc, Table.vecBinDesc, Table.xmmSlot, readVecSlots, Arg.loadVec, Table.vecBinSem,
      bind, Except.bind, pure, Except.pure]
  · cases hargs

private theorem op_run_mov64_rr {o : Op} {dst src : GPR} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .mov) (hw : o.w = .w64) (hform : o.form = .MR ∨ o.form = .RM)
    (hrun : o.run [.reg dst, .reg src] c obs = .ok (final, out)) :
    final.readReg dst = c.readReg src := by
  rcases hform with hform | hform <;>
  · simp [Op.run, Op.inputs, Op.stage, desc, hmn, hw, hform, Table.movDesc,
      Table.rmSlot, Table.regSlot, readSlots, readImplicits, Arg.load, Table.moveSem,
      writeSlots, Arg.store, Core.writeReg, Core.setReg, Core.readReg,
      bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
    obtain ⟨rfl, _⟩ := hrun
    simp [Core.readReg]

private theorem op_run_add64_imm {o : Op} {dst : GPR} {imm : Word} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .add) (hw : o.w = .w64) (hform : o.form = .MI ∨ o.form = .MI8)
    (hrun : o.run [.reg dst, .imm imm] c obs = .ok (final, out)) :
    final.readReg dst = c.readReg dst + imm := by
  rcases hform with hform | hform <;>
  · simp [Op.run, Op.inputs, Op.stage, desc, hmn, hw, hform, Table.arithDesc,
      Table.addArith, Table.Arith.role, Table.Arith.sem, Table.rmSlot, Table.immSlot,
      readSlots, readImplicits, Arg.load, Table.aluSem, AluOp.eval, writeSlots,
      Arg.store, Core.writeReg, Core.setReg, Core.readReg,
      bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
    obtain ⟨rfl, _⟩ := hrun
    simp [Core.readReg]

private theorem op_run_sub64_imm {o : Op} {dst : GPR} {imm : Word} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .sub) (hw : o.w = .w64) (hform : o.form = .MI ∨ o.form = .MI8)
    (hrun : o.run [.reg dst, .imm imm] c obs = .ok (final, out)) :
    final.readReg dst = c.readReg dst - imm := by
  rcases hform with hform | hform <;>
  · simp [Op.run, Op.inputs, Op.stage, desc, hmn, hw, hform, Table.arithDesc,
      Table.subArith, Table.Arith.role, Table.Arith.sem, Table.rmSlot, Table.immSlot,
      readSlots, readImplicits, Arg.load, Table.aluSem, AluOp.eval, writeSlots,
      Arg.store, Core.writeReg, Core.setReg, Core.readReg,
      bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
    obtain ⟨rfl, _⟩ := hrun
    simp [Core.readReg]

private theorem op_run_lea64 {o : Op} {dst b : GPR} {addr : MemAddr} {c final : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hmn : o.mn = .lea) (hw : o.w = .w64)
    (hb : addr.base = some b) (hi : addr.index = none)
    (hrun : o.run [.reg dst, .mem addr] c obs = .ok (final, out)) :
    final.readReg dst = c.readReg b + signExtend32 addr.displacement := by
  simp [Op.run, Op.inputs, Op.stage, desc, hmn, hw, Table.leaDesc,
    Table.regSlot, readSlots, readImplicits, Arg.address, MemAddr.eval, hb, hi,
    Table.moveSem, writeSlots, Arg.store, Core.writeReg, Core.setReg,
    Core.readReg, bind, Except.bind, pure, Except.pure, Except.mapError] at hrun
  obtain ⟨rfl, _⟩ := hrun
  simp [Core.readReg]

theorem applySpOffTracking_sound {abs after : AbsState} {textBase returnRip rsp₀ : Word}
    {o : Op} {args : List Arg} {c₁ c₂ final₁ final₂ : Core} {obs₁ obs₂ : ByteEval.Flags}
    {out₁ out₂ : SemOut}
    (hc : CoreLowEquiv abs textBase returnRip rsp₀ c₁ c₂)
    (hafter : CoreLowEquiv after textBase returnRip rsp₀ final₁ final₂)
    (hres : abs.stackReserve = after.stackReserve)
    (hrun₁ : o.run args c₁ obs₁ = .ok (final₁, out₁))
    (hrun₂ : o.run args c₂ obs₂ = .ok (final₂, out₂)) :
    CoreLowEquiv (applySpOffTracking abs after o args) textBase returnRip rsp₀ final₁ final₂ := by
  unfold applySpOffTracking
  by_cases hw : o.w = .w64
  · have hnw : (o.w != .w64) = false := by simp [hw]
    simp only [hnw, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i dst src
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        refine { hafter with spOff := fun r off hoff => ?_, bufOff := fun r off sz hbo => ?_ }
        · by_cases hdr : r = dst
          · subst hdr
            rw [RegMap.getGpr_setGpr_same] at hoff
            obtain ⟨hs₁, hs₂⟩ := hc.spOff src off hoff
            rw [op_run_mov64_rr hcond.1 hw hcond.2 hrun₁,
                op_run_mov64_rr hcond.1 hw hcond.2 hrun₂]
            exact ⟨hs₁, hs₂⟩
          · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hoff
            exact hafter.spOff r off hoff
        · by_cases hdr : r = dst
          · subst hdr
            rw [RegMap.getGpr_setGpr_same] at hbo
            obtain ⟨b, hb₁, hb₂, hsz, hdisj⟩ := hc.bufOff src off sz hbo
            rw [op_run_mov64_rr hcond.1 hw hcond.2 hrun₁,
                op_run_mov64_rr hcond.1 hw hcond.2 hrun₂]
            rw [← hres]
            exact ⟨b, hb₁, hb₂, hsz, hdisj⟩
          · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hbo
            exact hafter.bufOff r off sz hbo
      · exact hafter
    · rename_i dst imm
      split
      · rename_i hfm
        simp only [Bool.or_eq_true, beq_iff_eq] at hfm
        split
        · rename_i hadd
          have hmn : o.mn = .add := beq_iff_eq.mp hadd
          refine { hafter with spOff := fun r off hoff => ?_, bufOff := fun r off sz hbo => ?_ }
          · by_cases hdr : r = dst
            · subst hdr
              rw [RegMap.getGpr_setGpr_same] at hoff
              cases hsp : abs.spOff.getGpr r with
              | none => simp [hsp] at hoff
              | some baseOff =>
                  rw [hsp] at hoff; simp only [Option.map_some, Option.some.injEq] at hoff
                  subst hoff
                  obtain ⟨hs₁, hs₂⟩ := hc.spOff r baseOff hsp
                  rw [op_run_add64_imm hmn hw hfm hrun₁, op_run_add64_imm hmn hw hfm hrun₂,
                      hs₁, hs₂, word_add_assoc]
                  exact ⟨rfl, rfl⟩
            · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hoff
              exact hafter.spOff r off hoff
          · by_cases hdr : r = dst
            · subst hdr
              rw [RegMap.getGpr_setGpr_same] at hbo
              cases hbp : abs.bufOff.getGpr r with
              | none => simp [hbp] at hbo
              | some p =>
                  rcases p with ⟨baseOff, baseSz⟩
                  rw [hbp] at hbo; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbo
                  obtain ⟨rfl, rfl⟩ := hbo
                  obtain ⟨b, hb₁, hb₂, hsz, hdisj⟩ := hc.bufOff r baseOff baseSz hbp
                  rw [op_run_add64_imm hmn hw hfm hrun₁, op_run_add64_imm hmn hw hfm hrun₂,
                      hb₁, hb₂, word_add_assoc, ← hres]
                  exact ⟨b, rfl, rfl, hsz, hdisj⟩
            · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hbo
              exact hafter.bufOff r off sz hbo
        · split
          · rename_i hsub
            have hmn : o.mn = .sub := beq_iff_eq.mp hsub
            refine { hafter with spOff := fun r off hoff => ?_, bufOff := fun r off sz hbo => ?_ }
            · by_cases hdr : r = dst
              · subst hdr
                rw [RegMap.getGpr_setGpr_same] at hoff
                cases hsp : abs.spOff.getGpr r with
                | none => simp [hsp] at hoff
                | some baseOff =>
                    rw [hsp] at hoff; simp only [Option.map_some, Option.some.injEq] at hoff
                    subst hoff
                    obtain ⟨hs₁, hs₂⟩ := hc.spOff r baseOff hsp
                    rw [op_run_sub64_imm hmn hw hfm hrun₁, op_run_sub64_imm hmn hw hfm hrun₂,
                        hs₁, hs₂, word_add_sub_assoc]
                    exact ⟨rfl, rfl⟩
              · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hoff
                exact hafter.spOff r off hoff
            · by_cases hdr : r = dst
              · subst hdr
                rw [RegMap.getGpr_setGpr_same] at hbo
                cases hbp : abs.bufOff.getGpr r with
                | none => simp [hbp] at hbo
                | some p =>
                    rcases p with ⟨baseOff, baseSz⟩
                    rw [hbp] at hbo; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbo
                    obtain ⟨rfl, rfl⟩ := hbo
                    obtain ⟨b, hb₁, hb₂, hsz, hdisj⟩ := hc.bufOff r baseOff baseSz hbp
                    rw [op_run_sub64_imm hmn hw hfm hrun₁, op_run_sub64_imm hmn hw hfm hrun₂,
                        hb₁, hb₂, word_add_sub_assoc, ← hres]
                    exact ⟨b, rfl, rfl, hsz, hdisj⟩
              · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hbo
                exact hafter.bufOff r off sz hbo
          · exact hafter
      · exact hafter
    · rename_i dst addr
      split
      · rename_i hlea
        simp only [Bool.and_eq_true, beq_iff_eq] at hlea
        cases hb : addr.base with
        | none => exact hafter
        | some b =>
            cases hi : addr.index with
            | some _ => exact hafter
            | none =>
                refine { hafter with spOff := fun r off hoff => ?_, bufOff := fun r off sz hbo => ?_ }
                · by_cases hdr : r = dst
                  · subst hdr
                    rw [RegMap.getGpr_setGpr_same] at hoff
                    cases hsp : abs.spOff.getGpr b with
                    | none => simp [hsp] at hoff
                    | some baseOff =>
                        rw [hsp] at hoff; simp only [Option.map_some, Option.some.injEq] at hoff
                        subst hoff
                        obtain ⟨hs₁, hs₂⟩ := hc.spOff b baseOff hsp
                        rw [op_run_lea64 hlea.1 hw hb hi hrun₁,
                            op_run_lea64 hlea.1 hw hb hi hrun₂,
                            hs₁, hs₂, word_add_assoc]
                        exact ⟨rfl, rfl⟩
                  · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hoff
                    exact hafter.spOff r off hoff
                · by_cases hdr : r = dst
                  · subst hdr
                    rw [RegMap.getGpr_setGpr_same] at hbo
                    cases hbp : abs.bufOff.getGpr b with
                    | none => simp [hbp] at hbo
                    | some p =>
                        rcases p with ⟨baseOff, baseSz⟩
                        rw [hbp] at hbo; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbo
                        obtain ⟨rfl, rfl⟩ := hbo
                        obtain ⟨baseW, hb₁, hb₂, hsz, hdisj⟩ := hc.bufOff b baseOff baseSz hbp
                        rw [op_run_lea64 hlea.1 hw hb hi hrun₁,
                            op_run_lea64 hlea.1 hw hb hi hrun₂,
                            hb₁, hb₂, word_add_assoc, ← hres]
                        exact ⟨baseW, rfl, rfl, hsz, hdisj⟩
                  · rw [RegMap.getGpr_setGpr_ne _ _ hdr] at hbo
                    exact hafter.bufOff r off sz hbo
      · exact hafter
    · exact hafter
  · have hnw : (o.w != .w64) = true := by simp [hw]
    simp only [hnw, ↓reduceIte]
    exact hafter

theorem applySpOffTracking_flag (abs after : AbsState) (o : Op) (args : List Arg) :
    (applySpOffTracking abs after o args).flag = after.flag := by
  unfold applySpOffTracking
  split
  · rfl
  · split
    · split <;> rfl
    · split
      · split
        · rfl
        · split <;> rfl
      · rfl
    · rename_i _ addr
      split
      · cases addr.base <;> cases addr.index <;> rfl
      · rfl
    · rfl

end IxCC.X86.Ct
