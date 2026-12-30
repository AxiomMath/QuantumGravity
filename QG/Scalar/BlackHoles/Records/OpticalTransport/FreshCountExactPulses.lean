import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountEvolution

/-! Commutation of the exact paid controls on the installed stock carrier. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.RelayBank

private theorem conjugate_commute {H : Hilbert} (U : Unitary H H) {A B : Op H}
    (h : Commute A B) : Commute (pullOp U.symm A) (pullOp U.symm B) := by
  ext v
  change U (A (U.symm (U (B (U.symm v))))) = U (B (U.symm (U (A (U.symm v)))))
  rw [U.symm_apply_apply, U.symm_apply_apply]
  exact congrArg U (DFunLike.congr_fun h.eq (U.symm v))

private theorem left_commute {H K L : Hilbert} (S : Split H K L) {A B : Op H}
    (h : Commute A B) : Commute (S.left.pull A) (S.left.pull B) := by
  apply onTotal (pairTotal S)
  rintro ⟨v,w⟩
  simp only [mul_apply_eq_comp, S.first]
  exact congrArg (fun z => S.pair z w) (DFunLike.congr_fun h.eq v)

private theorem right_commute {H K L : Hilbert} (S : Split H K L) {A B : Op K}
    (h : Commute A B) : Commute (S.right.pull A) (S.right.pull B) :=
  left_commute (swapLegs S) h

private theorem commute_adjoint_right {H : Hilbert} {A B : Op H}
    (hA : IsSelfAdjoint A) (h : Commute A B) : Commute A B.adjoint := by
  have he := congrArg ContinuousLinearMap.adjoint h.eq.symm
  simpa only [Commute, SemiconjBy, ← ContinuousLinearMap.star_eq_adjoint, star_mul, hA.star_eq] using he

private theorem commute_of_generated {H : Hilbert} {S : Algebra H} {A B : Op H}
    (hA : IsSelfAdjoint A) (h : ∀ D ∈ S, Commute A D) (hB : B ∈ generated S) : Commute A B := by
  apply Commute.symm
  apply hB A
  intro D hD
  rcases hD with hD | ⟨E, hE, rfl⟩
  · exact h D hD
  · exact commute_adjoint_right hA (h E hE)

private theorem commute_swapPulse {H : Hilbert} {A : Op H} {g : Pulse H} (hg : positiveSwap g)
    (q : ℝ) (hs : q ∈ Set.Icc g.first g.last → Commute A (g.applied q)) : Commute A (g.op q) := by
  rw [hg]
  by_cases hq : q ∈ Set.Icc g.first g.last
  · exact ((Commute.one_right A).sub_right (hs hq)).smul_right _
  · have hz : g.shape q = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hq (Set.Ioo_subset_Icc_self (g.envelope.2.2.2 h)))
    rw [hz, mul_zero, zero_smul]
    exact Commute.zero_right A

private theorem iso_columns_total {H K : Hilbert} {ι : Type} (V : ι → Iso H K)
    (hV : Dense (Submodule.span ℂ (⋃ j, Set.range (V j)) : Set K.E)) :
    Total (fun p : ι × H.E => V p.1 p.2) := by
  apply (totalSpan _).mpr
  have he : Set.range (fun p : ι × H.E => V p.1 p.2) = ⋃ j, Set.range (V j) := by
    ext v
    exact ⟨fun ⟨⟨i,u⟩, hv⟩ => Set.mem_iUnion.mpr ⟨i, u, hv⟩,
      fun hv => by obtain ⟨i, u, hu⟩ := Set.mem_iUnion.mp hv; exact ⟨(i,u), hu⟩⟩
  rwa [he]

private theorem pair_columns_total {H K L : Hilbert} {ι : Type} {v : ι → H.E}
    (hv : Total v) (S : Split H K L) : Total (fun p : ι × K.E => S.pair (v p.1) p.2) := by
  let R := Submodule.span ℂ (Set.range (fun p : ι × K.E => S.pair (v p.1) p.2))
  apply (totalSpan _).mpr
  change Dense (R : Set L.E)
  apply Dense.of_closure
  apply S.full.mono
  change _ ≤ R.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,rfl⟩
  let P := pairWith S b
  have hmap : Submodule.span ℂ (Set.range v) ≤ R.comap P.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨(i,b),rfl⟩
  have hsub : P '' (Submodule.span ℂ (Set.range v) : Set H.E) ⊆ (R : Set L.E) := by
    rintro _ ⟨w,hw,rfl⟩
    exact hmap hw
  exact closure_mono hsub (image_closure_subset_closure_image P.continuous
    ⟨a, (totalSpan _).mp hv a, rfl⟩)

private theorem onPlacedColumns {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ}
    (E : Base x d R) {ι κ : Type} {field : ι → x.H.E} {stock : κ → E.internal.E}
    (hf : Total field) (hs : Total stock) {D O : Op E.kit.H}
    (he : ∀ i j y, D (placed E (field i) (stock j) y) = O (placed E (field i) (stock j) y)) :
    D = O := by
  have hF (j : κ) (y : E.frame.body.E) (v : x.H.E) :
      D (placed E v (stock j) y) = O (placed E v (stock j) y) := by
    let P := (unitaryOp E.placed).comp (pairWith E.kit.split (E.extras.pair (stock j) y))
    have hD : D.comp P = O.comp P := onTotal hf (fun i => he i j y)
    exact DFunLike.congr_fun hD v
  let Z := unitaryOp E.placed
  have hD : D.comp Z = O.comp Z := by
    apply onTotal (pair_columns_total (pair_columns_total hs E.extras) (swapLegs E.kit.split))
    rintro ⟨⟨j,y⟩,v⟩
    exact hF j y v
  ext w
  have hw := DFunLike.congr_fun hD (E.placed.symm w)
  change D (E.placed (E.placed.symm w)) = O (E.placed (E.placed.symm w)) at hw
  rwa [E.placed.apply_symm_apply] at hw

section Installed

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ}
variable {w : ScalarModel.Field x} {J : ℝ} {F : Barrier} {f : Factors x}
variable {B : Canonical.BH.System w f J F} {i : Bool} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

private def stockIndex (V : Run Q r) :=
  Bool × Bool × PortOccupations Q.timing × V.commands.portBank.spectators.E

private theorem sectors_total (V : Run Q r) :
    Total (fun a : stockIndex V => V.commands.portBank.sector a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  apply (totalSpan _).mpr
  have he : Set.range (fun a : stockIndex V =>
      V.commands.portBank.sector a.1 a.2.1 a.2.2.1 a.2.2.2) =
      ⋃ b, ⋃ c, ⋃ r, Set.range (V.commands.portBank.sector b c r) := by
    ext v
    simp only [stockIndex, Set.mem_range, Set.mem_iUnion, Prod.exists]
  rw [he]
  exact V.pulses.joint.registers.total

private theorem onRegisteredColumns (V : Run Q r) {ι : Type} {field : ι → x.H.E}
    (hf : Total field) {D O : Op Q.base.kit.H}
    (he : ∀ i a b r (m : Fin (Q.start+1)) v z y,
      let J := V.pulses.joint.registers
      let input := placed Q.base (field i)
        (V.commands.portBank.sector a b r (J.slots.V m (J.split.pair v z))) y
      D input = O input) : D = O := by
  apply onPlacedColumns Q.base hf (sectors_total V)
  rintro i ⟨a,b,r,v⟩ y
  let J := V.pulses.joint.registers
  let P := (unitaryOp Q.base.placed).comp
    ((pairWith (swapLegs Q.base.kit.split) (field i)).comp
      ((pairWith Q.base.extras y).comp (V.commands.portBank.sector a b r).toContinuousLinearMap))
  have hh : D.comp P = O.comp P := by
    apply onTotal (iso_columns_total J.slots.V J.slots.total)
    rintro ⟨m,w⟩
    let S := P.comp (J.slots.V m).toContinuousLinearMap
    have hS : D.comp S = O.comp S := by
      apply onTotal (pairTotal J.split)
      rintro ⟨g,z⟩
      exact he i a b r m g z y
    exact DFunLike.congr_fun hS w
  exact DFunLike.congr_fun hh v

private theorem registeredCeiling_apply (V : Run Q r) (u : Q.timing.Port) (a b : Bool)
    (r : PortOccupations Q.timing) (m : Fin (Q.start+1))
    (v : x.H.E) (w : V.line.guides.E) (z : V.pulses.joint.registers.rest.E) (y : Q.base.frame.body.E) :
    let J := V.pulses.joint.registers
    kitGuideCeiling V u (placed Q.base v
      (V.commands.portBank.sector a b r (J.slots.V m (J.split.pair w z))) y) =
        placed Q.base v (V.commands.portBank.sector a b r
          (J.slots.V m (J.split.pair (guideCeiling V u w) z))) y := by
  intro J
  unfold kitGuideCeiling
  rw [← placedGuideOperator_eq_stock Q.bank.pose V.line
    (A := guideCeiling V u) ((V.line.number u).symm _ measurableSet_Iic)]
  rw [J.same, placedGuideOperator_apply, J.same]

private theorem guideCeiling_selfAdjoint (V : Run Q r) (u : Q.timing.Port) :
    IsSelfAdjoint (guideCeiling V u) :=
  (V.line.number u).symm _ measurableSet_Iic

private theorem kitGuideCeiling_placement (V : Run Q r) (u : Q.timing.Port) :
    placedGuideOperator V.line (guideCeiling V u) = kitGuideCeiling V u :=
  placedGuideOperator_eq_stock Q.bank.pose V.line (guideCeiling_selfAdjoint V u)

private theorem guideCeiling_field (V : Run Q r) (u : Q.timing.Port) (D : Op x.H) :
    Commute (kitGuideCeiling V u) (Canonical.BodyLaunch.liftField Q.base D) := by
  rw [← kitGuideCeiling_placement V u]
  apply conjugate_commute
  exact (split_commute Q.base.kit.split D _).symm

/-- The actual paid entrance is a field lift, so it commutes with every
guide ceiling. -/
theorem paidMove_commutes_guideCeiling (V : Run Q r) (u : Q.timing.Port) (q : ℝ) :
    Commute (kitGuideCeiling V u) (V.commands.move.op q) := by
  rw [V.commands.row.drives]
  exact (guideCeiling_field V u _).smul_right _

/-- The paid old receipt acts in the generated field and old-guide algebra.
Fresh number projections act on the other guide leg. -/
theorem paidOldReceipt_commutes_guideCeiling (V : Run Q r) (u : Q.timing.Port) (q : ℝ) :
    Commute (kitGuideCeiling V u) (V.commands.guides.op q) := by
  rw [V.oldReceipt.generator]
  apply Commute.smul_right
  apply (Commute.one_right _).sub_right
  refine commute_of_generated ?_ ?_ (V.oldReceipt.localSwap q)
  · apply ContinuousLinearMap.isSelfAdjoint_iff'.mpr
    simp only [kitGuideCeiling, ← pullAdjoint, (guideCeiling_selfAdjoint V u).adjoint_eq]
  · rintro D (⟨O, _, rfl⟩ | ⟨T, rfl⟩)
    · exact guideCeiling_field V u _
    · rw [← kitGuideCeiling_placement V u]
      apply conjugate_commute
      apply right_commute Q.base.kit.split
      apply left_commute Q.base.extras
      apply left_commute V.line.system
      unfold guideCeiling
      rw [V.oldReceipt.guides.freshPopulation u _ measurableSet_Iic]
      exact (split_commute V.oldReceipt.guides.split T _).symm

/-- The relay swap moves only the rail occupations on every registered
column. Density extends this equality to the actual paid relay generator. -/
theorem paidRelay_commutes_guideCeiling (V : Run Q r) (u v : Q.timing.Port)
    (j : Fin (relays d R)) (q : ℝ) :
    Commute (kitGuideCeiling V u) ((V.commands.chain v j).op q) := by
  apply commute_swapPulse ((V.pulses.joint.generators v).2.2 j)
  intro hq
  apply onRegisteredColumns V ((totalSpan _).mpr (by simp : Dense
    (Submodule.span ℂ (Set.range (id : x.H.E → x.H.E)) : Set x.H.E)))
  intro p a b r m w z y
  simp only [id_eq, mul_apply_eq_comp]
  rw [V.pulses.joint.exchange v j q hq, registeredCeiling_apply, registeredCeiling_apply,
    V.pulses.joint.exchange v j q hq]

/-- The launch swaps field and rail occupation while leaving the guide and
receiver remainder untouched. -/
theorem paidLaunch_commutes_guideCeiling (V : Run Q r) (u v : Q.timing.Port)
    (q : ℝ) : Commute (kitGuideCeiling V u) ((V.commands.launch v).op q) := by
  apply commute_swapPulse (V.pulses.joint.generators v).1
  intro hq
  obtain ⟨A, _, hsend⟩ := V.pulses.joint.send v q hq
  apply onRegisteredColumns V (iso_columns_total A.frame.V A.frame.total)
  rintro ⟨n,p⟩ a b r m w z y
  simp only [mul_apply_eq_comp]
  rw [hsend, registeredCeiling_apply, hsend]
  split <;> rw [registeredCeiling_apply]

/-- The exact belt action on the armed sectors and the armed sandwich on
the other sectors give commutation for the actual paid optical correction. -/
theorem paidOptical_commutes_guideCeiling (V : Run Q r) (u : Q.timing.Port)
    (q : ℝ) : Commute (kitGuideCeiling V u) (V.commands.opticalPart q) := by
  let B := V.pulses.joint.belt
  apply onRegisteredColumns V (iso_columns_total B.frame.V B.frame.total)
  rintro ⟨n,p⟩ a b r m w z y
  simp only [mul_apply_eq_comp]
  cases a
  · have hz (v : V.line.guides.E) :
        V.commands.opticalPart q (placed Q.base (B.frame.V n p)
          (V.commands.portBank.sector false b r (V.pulses.joint.registers.slots.V m
            (V.pulses.joint.registers.split.pair v z))) y) = 0 := by
      rw [(V.commands.opticalControl q).2.1]
      simp only [mul_apply_eq_comp]
      rw [show V.commands.armed (placed Q.base (B.frame.V n p)
          (V.commands.portBank.sector false b r (V.pulses.joint.registers.slots.V m
            (V.pulses.joint.registers.split.pair v z))) y) = 0 from
        V.commands.armedProjection.2 false b r (B.frame.V n p) _ y, map_zero, map_zero]
    rw [registeredCeiling_apply, hz, hz, map_zero]
  · let act := V.pulses.joint.adjusted q
    rw [act]
    change ((kitGuideCeiling V u).restrictScalars ℝ) (_ • _) = _
    rw [map_smul]
    change _ • kitGuideCeiling V u _ = _
    rw [registeredCeiling_apply, registeredCeiling_apply, act]

private theorem guideRemainder_idempotent (V : Run Q r) {u : Q.timing.Port} {q : ℝ}
    {g : ℕ → V.line.guides.E} (G : Guide V.line u q g) (j : ℕ) (h : G.rem.E) :
    G.remainder j (G.remainder j h) = G.remainder j h := by
  let S := V.line.number u
  let K : Set ℝ := {((0+j : ℕ) : ℝ)}
  have hm : MeasurableSet K := measurableSet_singleton _
  have he : S.P K * S.P K = S.P K := by rw [← S.inter K K hm hm, Set.inter_self]
  have hh := DFunLike.congr_fun he (G.V 0 h)
  change S.P K (S.P K (G.V 0 h)) = S.P K (G.V 0 h) at hh
  unfold K S at hh
  rw [G.whole, G.whole] at hh
  exact (G.V 0).injective hh

private theorem receive_commutes_of_blocks (V : Run Q r) {u v : Q.timing.Port} {q : ℝ}
    (A : Opening x B.H Q.route v q 4 δ) (G : Guide V.line v q (V.pulses.guide v q))
    (hc : ∀ a b r z y (n : ↥d.list × Fin A.n → ℕ) p k m (h : G.rem.E) (j : ℕ),
      G.remainder j h = h →
      let J := V.pulses.joint.registers
      let input := placed Q.base (A.frame.V n p)
        (V.commands.portBank.sector a b r (J.slots.V m (J.split.pair (G.V k h) z))) y
      kitGuideCeiling V u ((V.commands.read v).applied q input) =
        (V.commands.read v).applied q (kitGuideCeiling V u input)) :
    Commute (kitGuideCeiling V u) ((V.commands.read v).applied q) := by
  apply onRegisteredColumns V (iso_columns_total A.frame.V A.frame.total)
  rintro ⟨n,p⟩ a b r m w z y
  let J := V.pulses.joint.registers
  let F := A.frame.V n p
  let K := (unitaryOp Q.base.placed).comp
    ((pairWith (swapLegs Q.base.kit.split) F).comp
      ((pairWith Q.base.extras y).comp
        ((V.commands.portBank.sector a b r).toContinuousLinearMap.comp
          ((J.slots.V m).toContinuousLinearMap.comp (pairWith J.split z)))))
  let D := kitGuideCeiling V u * (V.commands.read v).applied q
  let T := (V.commands.read v).applied q * kitGuideCeiling V u
  have he : D.comp K = T.comp K := by
    apply onTotal (iso_columns_total G.V G.total)
    rintro ⟨k,h⟩
    let D' := D.comp (K.comp (G.V k).toContinuousLinearMap)
    let T' := T.comp (K.comp (G.V k).toContinuousLinearMap)
    have hsum := D'.hasSum (G.complete h)
    have hsum' := T'.hasSum (G.complete h)
    have hh (j : ℕ) : D' (G.remainder j h) = T' (G.remainder j h) := by
      exact hc a b r z y n p k m (G.remainder j h) j
        (guideRemainder_idempotent V G j h)
    change D' h = T' h
    exact hsum.unique (by simpa only [hh] using hsum')
  exact DFunLike.congr_fun he w

/-- The exact receiving law covers its full carrier at the tested port.
Completeness of the remainder sectors extends the resolved block equality. -/
theorem paidReceive_commutes_own_guideCeiling (V : Run Q r) (u : Q.timing.Port)
    (q : ℝ) : Commute (kitGuideCeiling V u) ((V.commands.read u).op q) := by
  apply commute_swapPulse (V.pulses.joint.generators u).2.1
  intro hq
  obtain ⟨A,G,_,hlaw⟩ := V.pulses.joint.arrive u q hq
  apply receive_commutes_of_blocks V A G
  intro a b r z y n p k m h j hj
  have hblock := (receivingBlock_wholeGuideCommute hlaw a b r z y n p k m h j hj).1
  have hplace := kitGuideCeiling_placement V u
  unfold guideCeiling at hplace
  rw [hplace] at hblock
  exact hblock

/-- At a different port, a single operator on the receiving remainder must
implement the tested projection in each active number column. -/
def CrossPortGuideCeiling (V : Run Q r) (u : Q.timing.Port) : Prop :=
  ∀ v, v ≠ u → ∀ q ∈ Set.Icc (V.commands.read v).first (V.commands.read v).last,
    ∀ G : Guide V.line v q (V.pulses.guide v q),
      ∃ P : Op G.rem, ∀ k h, guideCeiling V u (G.V k h) = G.V k (P h)

/-- The commuting number projections force the cross-port action on the
spectator to respect each same-guide remainder block. -/
theorem paidReceive_commutes_other_guideCeiling (V : Run Q r) {u v : Q.timing.Port}
    (hv : v ≠ u) (hs : CrossPortGuideCeiling V u) (q : ℝ) :
    Commute (kitGuideCeiling V u) ((V.commands.read v).op q) := by
  apply commute_swapPulse (V.pulses.joint.generators v).2.1
  intro hq
  obtain ⟨A,G,_,hlaw⟩ := V.pulses.joint.arrive v q hq
  obtain ⟨P,hP⟩ := hs v hv q hq G
  apply receive_commutes_of_blocks V A G
  intro a b r z y n p k m h j hj
  let S : Set ℝ := {((0+j : ℕ) : ℝ)}
  have hcomm := V.pulses.joint.conservedCount.1 u v (Set.Iic (guard d R : ℝ)) S
    measurableSet_Iic (measurableSet_singleton _)
  have hh := DFunLike.congr_fun hcomm.eq (G.V 0 h)
  change guideCeiling V u ((V.line.number v).P S (G.V 0 h)) =
    (V.line.number v).P S (guideCeiling V u (G.V 0 h)) at hh
  unfold S at hh
  rw [G.whole, hj, hP, G.whole] at hh
  have hj' : G.remainder j (P h) = P h := ((G.V 0).injective hh).symm
  let J := V.pulses.joint.registers
  let put (h : G.rem.E) (e : ↥d.list × Fin A.n → ℕ) (l : ℕ) (s : Fin (Q.start+1)) :=
    placed Q.base (A.frame.V e p)
      (V.commands.portBank.sector a b r (J.slots.V s (J.split.pair (G.V l h) z))) y
  have hguard (h : G.rem.E) (e : ↥d.list × Fin A.n → ℕ) (l : ℕ) (s : Fin (Q.start+1)) :
      kitGuideCeiling V u (put h e l s) = put (P h) e l s := by
    unfold put
    rw [registeredCeiling_apply, hP]
  obtain ⟨m', hm', hread⟩ := hlaw a b r z y n p k m h j hj
  obtain ⟨m'', hm'', hread'⟩ := hlaw a b r z y n p k m (P h) j hj'
  have he : m'' = m' := Fin.ext (hm''.trans hm'.symm)
  subst m''
  change kitGuideCeiling V u ((V.commands.read v).applied q (put h n k m)) =
    (V.commands.read v).applied q (kitGuideCeiling V u (put h n k m))
  rw [hread, hguard, hguard]
  exact hread'.symm

/-- Commutation hypotheses for the installed guide ceiling. -/
structure RemainingPaidGuideCommutations (V : Run Q r) (u : Q.timing.Port) : Prop where
  arm : ∀ q, Commute (kitGuideCeiling V u) (V.commands.arm.op q)
  reset : ∀ q, Commute (kitGuideCeiling V u) (V.commands.reset.op q)
  loan : ∀ q, Commute (kitGuideCeiling V u) (V.commands.loanPart q)
  mix : ∀ v q, Commute (kitGuideCeiling V u) ((V.commands.mix v).op q)
  emit : ∀ v q, Commute (kitGuideCeiling V u) ((V.commands.emit v).op q)
  crossPort : CrossPortGuideCeiling V u

theorem RemainingPaidGuideCommutations.all {V : Run Q r} {u : Q.timing.Port}
    (hc : RemainingPaidGuideCommutations V u) : PaidGuideCommutations V u where
  move := paidMove_commutes_guideCeiling V u
  oldReceipt := paidOldReceipt_commutes_guideCeiling V u
  arm := hc.arm
  reset := hc.reset
  loan := hc.loan
  optical := paidOptical_commutes_guideCeiling V u
  mix := hc.mix
  emit := hc.emit
  launch := paidLaunch_commutes_guideCeiling V u
  receive v q := by
    by_cases hv : v = u
    · subst v
      exact paidReceive_commutes_own_guideCeiling V u q
    · exact paidReceive_commutes_other_guideCeiling V hv hc.crossPort q
  relay := paidRelay_commutes_guideCeiling V u

/-- Given the remaining paid clauses, the actual reached state is below
the guide ceiling at every time and for every incoming vector. -/
theorem reached_guideCeiling_of_remaining_paid (V : Run Q r) (u : Q.timing.Port)
    (hc : RemainingPaidGuideCommutations V u) (v : x.H.E) (t : ℝ) :
    V.engine.stock (V.line.system.left.pull (guideCeiling V u)) (V.engine.atTime t v) =
      V.engine.atTime t v :=
  reached_guideCeiling_of_paid V u hc.all v t

/-- With the independent detector compression zeros, the guide ceiling
gives the literal fresh digit count on the actual installed diagonal. -/
theorem installed_diagonal_freshCount_le_or_flag_of_remaining_paid (V : Run Q r)
    (flags : Finset Q.tape.String) (letter : Fin 3) (s : Q.tape.String) (u : Q.timing.Port)
    (hc : RemainingPaidGuideCommutations V u)
    (hzero : s ∉ flags → guard d R < Driven.units Q.radiation s u →
      ∀ v w : V.line.guides.E, (guideCeiling V u v = v ∧ guideCeiling V u w = w) →
        ⟪v, (V.line.detector V.engine.stop).pull (diag s) w⟫_ℂ = 0)
    (hnonzero : ((stateAt letter).read (V.read.record.pull (diag s))).re ≠ 0) :
    s ∈ flags ∨ Driven.units Q.radiation s u ≤ guard d R :=
  installed_diagonal_freshCount_le_or_flag_of_paid V flags letter s u hc.all hzero hnonzero

end Installed
end QG.Scalar.Records
