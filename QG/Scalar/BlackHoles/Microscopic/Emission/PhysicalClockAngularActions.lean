import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockMateCuts
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Covariance of the installed angular functions from the full positive placement on the
original coefficient measure. The negative placement is determined by the existing mate.
The remaining installation input is `PositiveActions`. The positive fill supplied jointly
by the released-section construction and the clock placement must intertwine the physical
actions on every coefficient, including the added positive reserve.
`ReachedPositiveAnalysis.positive_cut` identifies the delay cutoff in the native released
measure. The comparison to the actual key and age coefficient measure is needed on that
same whole positive read. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Recognition QG.Spectral QG.Witness
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalClockAngularActions

open ClockAnalysisDilation (ClockLabel PhysicalCoordinates coefficientMeasure)
open PhysicalClockMateCuts (Coefficients pairedFamily)
open private incl recorded recorded_measurable mask maskValue maskValue_ae coefficientResolution
  coefficientResolution_mask positiveEvent positiveEvent_measurable dormantMark event event_apply
  from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockAnalysisDilation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} (B : QG.Canonical.BH.System w f J F)

section Positive

variable {j : ℕ} (C : PhysicalCoordinates B j)

private abbrev positiveMask : Coefficients B j →L[ℂ] Coefficients B j :=
  mask (recorded_measurable B j positiveEvent_measurable)

/-- The installed placement of positive coefficients on the entire late
half, including the reserve used by the fill. -/
def positivePlace (g : Coefficients B j) : x.H.E :=
  C.place (C.coordinates.symm (positiveMask B g))

/-- A pointwise action in the actual coefficient measure. The fibre
operator can depend on the recorded side, key and age. -/
structure FibreAction where
  apply : Coefficients B j → Coefficients B j
  fibre : ClockAnalysisDilation.Coordinates B j → Op x.H
  read : ∀ g, apply g =ᵐ[coefficientMeasure B j] fun z => fibre z (g z)

/-- For an action represented by one operator at every label, the
pointwise lift is the canonical `Lp` composition. -/
def FibreAction.constant (L : Op x.H) : FibreAction B (j := j) where
  apply := L.compLp
  fibre := fun _ => L
  read := L.coeFn_compLp'

/-- The physical input identifies the action induced on each coefficient
fibre by the original positive placement, on the complete positive read. -/
def PositiveIntertwines (T : Op x.H) : Prop :=
  ∃ L : FibreAction B (j := j), ∀ g : Coefficients B j,
    T (positivePlace B C g) = positivePlace B C (L.apply g)

private theorem fibre_mask (L : FibreAction B (j := j))
    {U : Set (ClockAnalysisDilation.Coordinates B j)} (hU : MeasurableSet U)
    (g : Coefficients B j) :
    L.apply (mask hU g) = mask hU (L.apply g) := by
  apply Lp.ext
  filter_upwards [L.read (mask hU g), maskValue_ae g hU,
    maskValue_ae (L.apply g) hU, L.read g] with a h₁ h₂ h₃ h₄
  rw [h₁]
  change L.fibre a (maskValue g hU a) = maskValue (L.apply g) hU a
  rw [h₂, h₃]
  by_cases ha : a ∈ U
  · rw [indicator_of_mem ha, indicator_of_mem ha, h₄]
  · rw [indicator_of_notMem ha, indicator_of_notMem ha, map_zero]

private abbrev σ := coefficientResolution B j C
private abbrev P (j : ℕ) := signedLateProjection B true j

private theorem positivePlace_event (g : Coefficients B j) :
    positivePlace B C g = C.place ((σ B C).P positiveEvent (C.coordinates.symm g)) := by
  rw [coefficientResolution_mask B j C positiveEvent_measurable, C.coordinates.apply_symm_apply]
  rfl

private theorem positivePlace_fixed (g : Coefficients B j) :
    P B j (positivePlace B C g) = positivePlace B C g := by
  rw [positivePlace_event B C, C.positive, adjointIso C.place,
    ← coefficientResolution_mask B j C positiveEvent_measurable]
  have h := (σ B C).inter positiveEvent positiveEvent positiveEvent_measurable positiveEvent_measurable
  rw [inter_self] at h
  exact congrArg (fun z : C.K.E => C.place z)
    (DFunLike.congr_fun h (C.coordinates.symm g)).symm

include C in
private theorem positive_selfAdjoint : (P B j).adjoint = P B j := by
  have hP : P B j = (incl C.place).comp
      (((σ B C).P positiveEvent).comp (incl C.place).adjoint) := by
    ext v
    change P B j v = C.place ((σ B C).P positiveEvent ((incl C.place).adjoint v))
    rw [coefficientResolution_mask B j C positiveEvent_measurable]
    exact C.positive v
  rw [hP, adjoint_comp, adjoint_comp, adjoint_adjoint,
    ((σ B C).symm positiveEvent positiveEvent_measurable).adjoint_eq, comp_assoc]

private theorem positive_absorbs (T : Op x.H) (hT : PositiveIntertwines B C T) :
    (P B j).comp (T.comp (P B j)) = T.comp (P B j) := by
  ext v
  change P B j (T (P B j v)) = T (P B j v)
  rw [C.positive v]
  let g := C.coordinates ((incl C.place).adjoint v)
  change P B j (T (positivePlace B C g)) = T (positivePlace B C g)
  obtain ⟨L, hL⟩ := hT
  rw [hL]
  exact positivePlace_fixed B C (L.apply g)

private theorem positive_commute (T : Op x.H) (hT : PositiveIntertwines B C T)
    (hAdj : PositiveIntertwines B C T.adjoint) : Commute T (P B j) := by
  have h := congrArg (fun L : Op x.H => L.adjoint) (positive_absorbs B C T.adjoint hAdj)
  simp only [adjoint_comp, adjoint_adjoint, positive_selfAdjoint B C, comp_assoc] at h
  exact (positive_absorbs B C T hT).symm.trans h

private theorem event_positivePlace (U : Set ClockLabel) (hU : MeasurableSet U)
    (g : Coefficients B j) :
    (ClockAnalysisDilation.resolution B j C).P U (positivePlace B C g) =
      positivePlace B C (mask (recorded_measurable B j (measurable_snd hU)) g) := by
  let V : Set (Bool × ClockLabel) := Prod.snd ⁻¹' U
  have hV : MeasurableSet V := measurable_snd hU
  let a := C.coordinates.symm g
  have hComm : Commute ((σ B C).P V) ((σ B C).P positiveEvent) := by
    change (σ B C).P V * (σ B C).P positiveEvent = (σ B C).P positiveEvent * (σ B C).P V
    rw [← (σ B C).inter _ _ hV positiveEvent_measurable,
      ← (σ B C).inter _ _ positiveEvent_measurable hV, inter_comm]
  have hCut : (σ B C).P V a =
      C.coordinates.symm (mask (recorded_measurable B j (measurable_snd hU)) g) := by
    rw [coefficientResolution_mask B j C hV, C.coordinates.apply_symm_apply]
  rw [positivePlace_event B C, positivePlace_event B C]
  change (ClockAnalysisDilation.extendedSpectral C.place (σ B C) (dormantMark j)).P V
    (C.place ((σ B C).P positiveEvent a)) = _
  have he : (σ B C).P V ((σ B C).P positiveEvent a) =
      (σ B C).P positiveEvent ((σ B C).P V a) := DFunLike.congr_fun hComm.eq a
  rw [ClockAnalysisDilation.extendedSpectral_on_live, he, hCut]

private theorem event_commutes_on_positive (T : Op x.H) (hT : PositiveIntertwines B C T)
    (hAdj : PositiveIntertwines B C T.adjoint) (U : Set ClockLabel) (hU : MeasurableSet U)
    (v : x.H.E) :
    T ((ClockAnalysisDilation.resolution B j (PhysicalClockMateCuts.pairedCoordinates B C)).P U
      (P B j v)) =
      (ClockAnalysisDilation.resolution B j (PhysicalClockMateCuts.pairedCoordinates B C)).P U
        (T (P B j v)) := by
  have he : T (P B j v) = P B j (T v) :=
    DFunLike.congr_fun (positive_commute B C T hT hAdj).eq v
  rw [PhysicalClockMateCuts.pairedCoordinates_positive_resolution B C U hU v, he,
    PhysicalClockMateCuts.pairedCoordinates_positive_resolution B C U hU (T v),
    ← he, C.positive v]
  let g := C.coordinates ((incl C.place).adjoint v)
  change T ((ClockAnalysisDilation.resolution B j C).P U (positivePlace B C g)) =
    (ClockAnalysisDilation.resolution B j C).P U (T (positivePlace B C g))
  obtain ⟨L, hL⟩ := hT
  rw [event_positivePlace B C U hU, hL, hL, event_positivePlace B C U hU, fibre_mask B]

end Positive

open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

private abbrev momentumCut (U : Set Space3) : Op x.H :=
  x.F.charge.P (Prod.snd ⁻¹' U)

private theorem momentum_mate {U : Set Space3} (hU : MeasurableSet U) :
    Function.Semiconj (IdleLaw.mate x) (momentumCut (x := x) U)
      (momentumCut (x := x) ((fun q : Space3 => -q) ⁻¹' U)) := by
  let V := (fun q : Space3 => (c.hbar / c.length) • q) ⁻¹' U
  have hV : MeasurableSet V := ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hU
  have hℓ : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hScale (q : Space3) : (c.hbar / c.length) • ((c.length / c.hbar) • q) = q := by
    rw [smul_smul, show c.hbar / c.length * (c.length / c.hbar) = 1 by
      field_simp [hℓ.ne', c.quantum.ne'], one_smul]
  have h₁ : QG.Scalar.Binding.RowMomentum.cut x V = momentumCut (x := x) U := by
    unfold QG.Scalar.Binding.RowMomentum.cut
    congr 1
    ext z
    change (c.hbar / c.length) • ((c.length / c.hbar) • z.2) ∈ U ↔ z.2 ∈ U
    rw [hScale]
  have h₂ : QG.Scalar.Binding.RowMomentum.cut x ((fun q : Space3 => -q) ⁻¹' V) =
      momentumCut (x := x) ((fun q : Space3 => -q) ⁻¹' U) := by
    unfold QG.Scalar.Binding.RowMomentum.cut
    congr 1
    ext z
    change (c.hbar / c.length) • (-((c.length / c.hbar) • z.2)) ∈ U ↔ -z.2 ∈ U
    rw [smul_neg, hScale]
  rw [← h₁, ← h₂]
  exact QG.Scalar.Binding.BindingSourceMate.momentumCut x hV

/-- Covariant placement of the complete positive read. Each action is
on the Fock coefficient at fixed side, key and age. -/
structure PositiveActions (D : PhysicalClockResolution.Coordinates B) : Prop where
  momentum : ∀ j hj (U : Set Space3), MeasurableSet U →
    PositiveIntertwines B (D j hj) (x.F.charge.P (Prod.snd ⁻¹' U))
  scalar : ∀ j hj, PositiveIntertwines B (D j hj) (unitaryOp x.θ.boundary.symmetry.sign)
  rotation : ∀ j hj (R : Lorentz), R.L (1, 0) = (1, 0) →
    PositiveIntertwines B (D j hj) (unitaryOp (x.F.boost R))

section Paired

variable (D : PhysicalClockResolution.Coordinates B)

private abbrev Rσ (j : ℕ) := PhysicalClockResolution.resolution B (pairedFamily B D) j

private theorem paired_event_split {j : ℕ} (hj : B.clock.s.floor ≤ j)
    (U : Set ClockLabel) (v : x.H.E) :
    (Rσ B D j).P U v = (Rσ B D j).P U (lateProjection B.clock j v) +
      if (dormantMark j).2 ∈ U then v - lateProjection B.clock j v else 0 := by
  rw [show Rσ B D j = ClockAnalysisDilation.resolution B j
    (PhysicalClockMateCuts.pairedCoordinates B (D j hj)) from
      PhysicalClockResolution.resolution_active B (pairedFamily B D) hj]
  let K := PhysicalClockMateCuts.pairedCoordinates B (D j hj)
  let V : Set (Bool × ClockLabel) := Prod.snd ⁻¹' U
  change (ClockAnalysisDilation.extendedSpectral K.place (σ B K) (dormantMark j)).P V v =
    (ClockAnalysisDilation.extendedSpectral K.place (σ B K) (dormantMark j)).P V
      (lateProjection B.clock j v) + _
  rw [← K.full, comp_apply]
  change _ = (ClockAnalysisDilation.extendedSpectral K.place (σ B K) (dormantMark j)).P V
    (K.place ((incl K.place).adjoint v)) + _
  rw [ClockAnalysisDilation.extendedSpectral_on_live]
  change event K.place (σ B K) (dormantMark j) V v = _
  rw [event_apply]
  rfl

private theorem paired_commutes {j : ℕ} (hj : B.clock.s.floor ≤ j) (T T' : Op x.H)
    (hT : PositiveIntertwines B (D j hj) T)
    (hAdj : PositiveIntertwines B (D j hj) T.adjoint)
    (hT' : PositiveIntertwines B (D j hj) T')
    (hAdj' : PositiveIntertwines B (D j hj) T'.adjoint)
    (hMate : Function.Semiconj (IdleLaw.mate x) T' T) :
    Commute T (lateProjection B.clock j) ∧
      ∀ U : Set ClockLabel, MeasurableSet U → Commute T ((Rσ B D j).P U) := by
  let M := IdleLaw.mate x
  let N := signedLateProjection B false j
  have hM (v : x.H.E) : M (M v) = v := x.θ.boundary.symmetry.involutive v
  have hmT (v : x.H.E) : M (T' v) = T (M v) := hMate v
  have hRev (v : x.H.E) : M (T v) = T' (M v) := by
    rw [← hM v, ← hmT (M v), hM, hM]
  have hp := positive_commute B (D j hj) T hT hAdj
  have hp' := positive_commute B (D j hj) T' hT' hAdj'
  have hn : Commute T N := by
    apply ContinuousLinearMap.ext
    intro v
    change T (N v) = N (T v)
    rw [PhysicalClockResolution.negative_eq_mate B j v,
      PhysicalClockResolution.negative_eq_mate B j (T v)]
    change T (M (P B j (M v))) = M (P B j (M (T v)))
    have he : T' (P B j (M v)) = P B j (T' (M v)) := DFunLike.congr_fun hp'.eq (M v)
    rw [hRev, ← he, hmT]
  have hq : Commute T (lateProjection B.clock j) := by
    rw [lateProjection_halfSum B j]
    exact hp.add_right hn
  refine ⟨hq, fun U hU => ?_⟩
  let E := (Rσ B D j).P U
  have hEm (v : x.H.E) : E (M v) = M (E v) :=
    PhysicalClockResolution.resolution_mate B (pairedFamily B D)
      (PhysicalClockMateCuts.pairedFamily_cutMate B D) j hU v
  have hpos (v : x.H.E) : T (E (P B j v)) = E (T (P B j v)) := by
    dsimp only [E]
    rw [show Rσ B D j = ClockAnalysisDilation.resolution B j
      (PhysicalClockMateCuts.pairedCoordinates B (D j hj)) from
        PhysicalClockResolution.resolution_active B (pairedFamily B D) hj]
    exact event_commutes_on_positive B (D j hj) T hT hAdj U hU v
  have hpos' (v : x.H.E) : T' (E (P B j v)) = E (T' (P B j v)) := by
    dsimp only [E]
    rw [show Rσ B D j = ClockAnalysisDilation.resolution B j
      (PhysicalClockMateCuts.pairedCoordinates B (D j hj)) from
        PhysicalClockResolution.resolution_active B (pairedFamily B D) hj]
    exact event_commutes_on_positive B (D j hj) T' hT' hAdj' U hU v
  have hneg (v : x.H.E) : T (E (N v)) = E (T (N v)) := by
    rw [PhysicalClockResolution.negative_eq_mate B j v]
    change T (E (M (P B j (M v)))) = E (T (M (P B j (M v))))
    rw [hEm, ← hmT, hpos', ← hEm, hmT]
  apply ContinuousLinearMap.ext
  intro v
  change T (E v) = E (T v)
  have hqv : T (lateProjection B.clock j v) = lateProjection B.clock j (T v) :=
    DFunLike.congr_fun hq.eq v
  rw [paired_event_split B D hj U v, paired_event_split B D hj U (T v), map_add, ← hqv]
  change T (E (lateProjection B.clock j v)) + _ = E (T (lateProjection B.clock j v)) + _
  have hLive : T (E (lateProjection B.clock j v)) = E (T (lateProjection B.clock j v)) := by
    rw [lateProjection_halfSum B j, add_apply]
    simp only [map_add]
    change T (E (P B j v)) + T (E (N v)) = E (T (P B j v)) + E (T (N v))
    rw [hpos, hneg]
  rw [hLive]
  by_cases hu : (dormantMark j).2 ∈ U <;> simp [hu, map_sub]

private theorem bounded_commutes_of_events {H : Hilbert} (A : Spectral H ClockLabel)
    (T : Op H) (hT : ∀ U, MeasurableSet U → Commute T (A.P U))
    {g : ClockLabel → ℂ} (hg : IsBoundedBorel g) :
    Commute T (A.bounded g) := by
  apply ContinuousLinearMap.ext
  intro v
  change T (A.bounded g v) = A.bounded g (T v)
  let := A.finite v
  let := A.finite (T v)
  let h : Represents (fromSpectral A).action v (A.law v) := (fromSpectral A).repr v
  let k : Represents (fromSpectral A).action (T v) (A.law (T v)) := (fromSpectral A).repr (T v)
  rw [boundedEval A hg, boundedEval A hg]
  change T (h.vec g) = k.vec g
  apply (indicators ClockLabel).induction (A.law v + A.law (T v)) (fun u => T (h.vec u) = k.vec u)
  · intro U
    have he : T (A.bounded (ind U.val) v) = A.bounded (ind U.val) (T v) := by
      rw [boundedInd A U.property]
      exact DFunLike.congr_fun (hT U.val U.property).eq v
    rw [boundedEval A (indBB U.property), boundedEval A (indBB U.property)] at he
    exact he
  · simp [Represents.vec]
  · intro u z hu hz eu ez
    rw [h.add (bbLp _ hu) (bbLp _ hz), k.add (bbLp _ hu) (bbLp _ hz), map_add, eu, ez]
  · intro d u hu eu
    rw [h.smul d (bbLp _ hu), k.smul d (bbLp _ hu), map_smul, eu]
  intro u bu eu hu
  have h₁ := sqMulLimit (Measure.le_add_right (μ := A.law v) le_rfl) bu hg bbOne hu
  have h₂ := sqMulLimit (Measure.le_add_left (μ := A.law (T v)) le_rfl) bu hg bbOne hu
  simp only [mul_one] at h₁ h₂
  exact tendsto_nhds_unique
    (((T.continuous.comp h.iso.continuous).tendsto _ |>.comp h₁).congr eu)
    ((k.iso.continuous.tendsto _).comp h₂)

private theorem supported_bounded_commutes (j : ℕ) (T T' : Op x.H)
    (hT : ∀ hj, PositiveIntertwines B (D j hj) T)
    (hAdj : ∀ hj, PositiveIntertwines B (D j hj) T.adjoint)
    (hT' : ∀ hj, PositiveIntertwines B (D j hj) T')
    (hAdj' : ∀ hj, PositiveIntertwines B (D j hj) T'.adjoint)
    (hMate : Function.Semiconj (IdleLaw.mate x) T' T) {g : ClockLabel → ℂ}
    (hg : IsBoundedBorel g) :
    Commute T (((Rσ B D j).bounded g).comp (lateProjection B.clock j)) := by
  by_cases hj : B.clock.s.floor ≤ j
  · obtain ⟨hQ, hE⟩ := paired_commutes B D hj T T' (hT hj) (hAdj hj) (hT' hj) (hAdj' hj) hMate
    exact (bounded_commutes_of_events (Rσ B D j) T hE hg).mul_right hQ
  · rw [lateProjection, ite_eq_right hj, comp_zero]
    exact Commute.zero_right _

end Paired

open PhysicalClockResolution (AngularActions)
open private source_eq from QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalClockResolution

private theorem momentum_adjoint {U : Set Space3} (hU : MeasurableSet U) :
    (momentumCut (x := x) U).adjoint = momentumCut (x := x) U :=
  (x.F.charge.symm _ (measurable_snd hU)).adjoint_eq

private theorem boost_adjoint (R : Lorentz) :
    (unitaryOp (x.F.boost R)).adjoint = unitaryOp (x.F.boost (QG.Boson.inverseBoost R)) :=
  (x.F.boost R).adjoint_eq_symm.trans
    (ContinuousLinearMap.ext (inverse_boost x.F R))

variable (D : PhysicalClockResolution.Coordinates B)

/-- Every bounded key and age multiplier supported on the original late
projection has the physical covariance, including both signed halves. -/
theorem boundedActions (h : PositiveActions B D) (j : ℕ) {g : ClockLabel → ℂ}
    (hg : IsBoundedBorel g) :
    AngularActions (((Rσ B D j).bounded g).comp (lateProjection B.clock j)) where
  momentum U hU := by
    let V := (fun q : Space3 => -q) ⁻¹' U
    have hV : MeasurableSet V := measurable_neg hU
    have hm : Function.Semiconj (IdleLaw.mate x) (momentumCut (x := x) V) (momentumCut U) := by
      have he : (fun q : Space3 => -q) ⁻¹' V = U := by ext q; simp [V]
      simpa only [he] using momentum_mate (x := x) hV
    exact (supported_bounded_commutes B D j (momentumCut U) (momentumCut V)
      (fun hj => h.momentum j hj U hU) (fun hj => by rw [momentum_adjoint hU]; exact h.momentum j hj U hU)
      (fun hj => h.momentum j hj V hV) (fun hj => by rw [momentum_adjoint hV]; exact h.momentum j hj V hV)
      hm hg).symm
  scalar := by
    let T := unitaryOp x.θ.boundary.symmetry.sign
    have hAdj : T.adjoint = T := (QG.Scalar.Binding.RowSign.sign_selfAdjoint _).adjoint_eq
    have ha (hj : B.clock.s.floor ≤ j) : PositiveIntertwines B (D j hj) T.adjoint := by
      rw [hAdj]
      exact h.scalar j hj
    have he := supported_bounded_commutes B D j T T (h.scalar j) ha
      (h.scalar j) ha (QG.Scalar.Binding.RowSign.mate_sign x) hg
    intro v
    exact DFunLike.congr_fun he.symm.eq v
  rotation R hR := by
    let T := unitaryOp (x.F.boost R)
    have he := supported_bounded_commutes B D j T T (fun hj => h.rotation j hj R hR)
      (fun hj => by
        change PositiveIntertwines B (D j hj) (unitaryOp (x.F.boost R)).adjoint
        rw [boost_adjoint]
        exact h.rotation j hj _ (vacancyInverse_rest R hR))
      (fun hj => h.rotation j hj R hR)
      (fun hj => by
        change PositiveIntertwines B (D j hj) (unitaryOp (x.F.boost R)).adjoint
        rw [boost_adjoint]
        exact h.rotation j hj _ (vacancyInverse_rest R hR))
      (QG.Scalar.Binding.BindingSourceMate.rotation x R hR) hg
    intro v
    exact DFunLike.congr_fun he.symm.eq v

section Consumers

open RadialEmissionBank (PhysicalSources FactorInputs)
open PhysicalClockFactor (ColumnInputs)

variable {S : PhysicalSources x} {E : FactorInputs S}
  (C : ColumnInputs E f) (T : QG.Canonical.BH.IdleLaw.Table B)
  (full : PhysicalClockResolution.FullLate B C)

private abbrev A := PhysicalClockResolution.inputs B (pairedFamily B D) C T full

/-- Covariance for the literal sine and cosine of the installed angle. -/
theorem angularActions (h : PositiveActions B D) (j : ℕ) :
    AngularActions (PhysicalClockFactor.cosine (A B D C T full) j) ∧
    AngularActions (PhysicalClockFactor.sine (A B D C T full) j) := by
  let a := A B D C T full
  constructor
  · change AngularActions (((Rσ B D j).bounded (fun y => (Real.cos (a.angle y) : ℂ))).comp
      ((C.defect j).source))
    rw [source_eq B C full]
    exact boundedActions B D h j a.cosineBorel
  · change AngularActions (((Rσ B D j).bounded (fun y => (Real.sin (a.angle y) : ℂ))).comp
      ((C.defect j).source))
    rw [source_eq B C full]
    exact boundedActions B D h j a.sineBorel

/-- The existing second-column and occupied laws extend the angular
covariance to the actual rotation, with its prescribed mate. -/
theorem actions (h : PositiveActions B D)
    (second : ∀ j, QG.Canonical.EmissionCovariance.Data (x := x) ((C.defect j).second))
    (occupied : ∀ U : Set Space3, MeasurableSet U →
      Function.Commute f.occupied (x.F.charge.P (Prod.snd ⁻¹' U))) :
    PhysicalClockFactor.Actions (A B D C T full) :=
  PhysicalClockResolution.actions B (pairedFamily B D) C T full
    (PhysicalClockMateCuts.pairedFamily_cutMate B D) second
    (fun j => (angularActions B D C T full h j).1)
    (fun j => (angularActions B D C T full h j).2) occupied

/-- The clock chart uses the same paired resolution and original measured
diagonal as the rotation. -/
def chart {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
    (P : PhysicalClockResolution.PlacementData B (pairedFamily B D) C T full (Y := Y))
    (h : PhysicalClockFactor.Actions (A B D C T full)) :
    QG.Canonical.BH.IdleLaw.Chart
      (PhysicalClockFactor.placement (A B D C T full)
        (PhysicalClockResolution.placementInputs B (pairedFamily B D) C T full P)) :=
  PhysicalClockResolution.chart B (pairedFamily B D) C T full P h

/-- The exact installed unitary carries both energy graph directions
from the original source band enclosures. -/
def clockRotation (b : ElementaryBoundary c)
    (h : PhysicalClockFactor.Actions (A B D C T full))
    (same : (⟨b.H, b.boundary⟩ : Sigma (BoundaryData c)) = ⟨x.H, x.θ.boundary⟩)
    (low : ∀ j v, QG.Scalar.Binding.BindingChainAssembly.lowNumber x ((C.defect j).source v) = 0)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d)
    (source : ∀ j v, x.F.energy.P (Icc (a * r j) (d * r j)) ((C.defect j).source v) =
      (C.defect j).source v) : FactorMap b :=
  PhysicalClockFactor.factorMapOfSourceBands (A B D C T full) b h same low ha had source

end Consumers

end QG.Scalar.Microscopic.PhysicalClockAngularActions
