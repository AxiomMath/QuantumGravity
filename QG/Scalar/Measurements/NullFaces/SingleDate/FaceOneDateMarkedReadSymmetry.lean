import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingGateCovariance
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalCollarLabels

/-! Rotation and Fourier reality of the one list selected by the compact
Gram of a radial position taper and the scalar-plus-TT gate. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Recognition Set
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingTensorRead (positionHilbert smoothPositionRead)
open QG.Scalar.Binding.PressureFillingSemiclassical (Spatial realMultiplier realMultiplier_ae realMultiplier_inner)
open QG.Scalar.Binding.PressureFillingWeylHilbert (ComponentSpace componentOperator FillingOperators)
open QG.Scalar.Binding.PressureFillingGateCovariance (componentMotion componentMotion_apply_spinFirst componentSpin_apply
  componentRealMate componentRealMate_apply componentGate_commutes_motion componentGate_commutes_realMate)
open QG.Scalar.Binding.PressureFillingWeylConjugateMotion (positionMotion positionConjugation)
open QG.Scalar.Binding.PressureFillingRetainedSupport (fillingTT_gate_adjoint)
open QG.Scalar.Binding.PressureFillingRetainedRange (retained starProjection_apply_eigenvector)
open private positionMotion_ae positionConjugation_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion

private theorem realMultiplier_positionRotation {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, |m p| ≤ 1) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (hRadial : ∀ p, m (R.symm p) = m p) (v : Spatial) :
    realMultiplier hm hb (positionMotion R 0 v) =
      positionMotion R 0 (realMultiplier hm hb v) := by
  apply Lp.ext
  filter_upwards [realMultiplier_ae hm hb (positionMotion R 0 v),
    positionMotion_ae R 0 v, positionMotion_ae R 0 (realMultiplier hm hb v),
    R.symm.measurePreserving.quasiMeasurePreserving.ae (realMultiplier_ae hm hb v)]
    with p h₁ h₂ h₃ h₄
  simp only [sub_zero] at h₂ h₃
  exact h₁.trans (by rw [h₂, h₃, h₄, hRadial])

private theorem smoothPositionRead_rotation {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, |m p| ≤ 1) (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (hRadial : ∀ p, m (R.symm p) = m p) :
    Function.Commute (smoothPositionRead hm hb) (componentMotion R 0) := by
  intro v
  apply PiLp.ext
  intro i
  change realMultiplier hm hb (componentMotion R 0 v i) =
    componentMotion R 0 (smoothPositionRead hm hb v) i
  rw [componentMotion_apply_spinFirst, componentMotion_apply_spinFirst,
    realMultiplier_positionRotation hm hb R hRadial, componentSpin_apply, componentSpin_apply]
  simp only [map_sum, map_smul]
  rfl

private theorem smoothPositionRead_mate {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, |m p| ≤ 1) :
    Function.Commute (smoothPositionRead hm hb) componentRealMate := by
  intro v
  apply PiLp.ext
  intro i
  change realMultiplier hm hb (componentRealMate v i) = componentRealMate (smoothPositionRead hm hb v) i
  rw [componentRealMate_apply, componentRealMate_apply]
  change realMultiplier hm hb (positionConjugation (v i)) =
    positionConjugation (realMultiplier hm hb (v i))
  apply Lp.ext
  filter_upwards [realMultiplier_ae hm hb (positionConjugation (v i)),
    positionConjugation_ae (v i), positionConjugation_ae (realMultiplier hm hb (v i)),
    realMultiplier_ae hm hb (v i)] with p h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,map_mul,Complex.conj_ofReal]

private theorem smoothPositionRead_adjoint {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, |m p| ≤ 1) : (smoothPositionRead hm hb).adjoint = smoothPositionRead hm hb := by
  apply IsSelfAdjoint.adjoint_eq
  apply LinearMap.IsSymmetric.isSelfAdjoint
  intro v w
  change ⟪smoothPositionRead hm hb v, w⟫_ℂ = ⟪v, smoothPositionRead hm hb w⟫_ℂ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => realMultiplier_inner hm hb (v j) (w j)

private theorem componentMate_smul (z : ℂ) (v : positionHilbert.E) :
    componentRealMate (z • v) = conj z • componentRealMate v := by
  apply PiLp.ext
  intro i
  change componentRealMate (z • v) i = conj z • componentRealMate v i
  rw [componentRealMate_apply, componentRealMate_apply]
  change positionConjugation (z • v i) = conj z • positionConjugation (v i)
  apply Lp.ext
  filter_upwards [positionConjugation_ae (z • v i), positionConjugation_ae (v i),
    Lp.coeFn_smul z (v i), Lp.coeFn_smul (conj z) (positionConjugation (v i))] with p h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₃, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h₂, map_mul]

private theorem taperedGram_commute {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, |m p| ≤ 1) {b α β δ ε αGate βGate d K : ℝ}
    (G : FillingOperators b α β δ ε αGate βGate d K)
    (T : positionHilbert.E → positionHilbert.E)
    (hG : Function.Commute (componentOperator G.gate) T)
    (hT : Function.Commute (smoothPositionRead hm hb) T) :
    let A := (smoothPositionRead hm hb).comp (componentOperator G.gate)
    Function.Commute (A.adjoint.comp A) T := by
  dsimp only
  rw [ContinuousLinearMap.adjoint_comp, smoothPositionRead_adjoint hm hb, fillingTT_gate_adjoint G]
  intro v
  simp only [ContinuousLinearMap.comp_apply, hG.eq, hT.eq]

private theorem starProjection_on_eigen {H : Hilbert} {κ : Type}
    (e : HilbertBasis κ ℂ H.E) (μ : κ → ℝ) (keep : Finset κ) {G : Op H}
    (hSelf : IsSelfAdjoint G) (hEig : ∀ i, G (e i) = (μ i : ℂ) • e i)
    (hKeep : ∀ i, i ∈ keep ↔ (1/2 : ℝ) ≤ μ i)
    {t : ℝ} {v : H.E} (hv : G v = (t : ℂ) • v) :
    (retained e keep).starProjection v = if (1/2 : ℝ) ≤ t then v else 0 := by
  let P := (retained e keep).starProjection
  have hTotal : Total e := (totalSpan _).mpr
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span)
  have hP : IsSelfAdjoint P := (isStarProjection_starProjection (U := retained e keep)).isSelfAdjoint
  apply eqByTotal hTotal
  intro i
  have h := G.adjoint_inner_right (e i) v
  rw [hSelf.adjoint_eq,hv,hEig,inner_smul_right,inner_smul_left,Complex.conj_ofReal] at h
  have hP' := P.adjoint_inner_right (e i) v
  rw [hP.adjoint_eq] at hP'
  change ⟪e i, P v⟫_ℂ = _
  rw [hP', show P (e i) = if (1/2 : ℝ) ≤ μ i then e i else 0 from
    starProjection_apply_eigenvector e μ keep hKeep i]
  by_cases hEq : t = μ i
  · rw [hEq]
    by_cases hi : (1/2 : ℝ) ≤ μ i
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi, inner_zero_left, inner_zero_right]
  · have hNZ : (t : ℂ) - (μ i : ℂ) ≠ 0 := sub_ne_zero.mpr (fun h' => hEq (Complex.ofReal_injective h'))
    have hZero : ⟪e i, v⟫_ℂ = 0 := (mul_eq_zero.mp (by rw [sub_mul, h, sub_self])).resolve_left hNZ
    have hRight : ⟪e i, if (1/2 : ℝ) ≤ t then v else 0⟫_ℂ = 0 := by
      split_ifs
      · exact hZero
      · exact inner_zero_right _
    rw [hRight]
    split_ifs
    · exact hZero
    · exact inner_zero_left _

/-- Full eigenspaces at and above the half-threshold are retained. A
continuous linear or conjugate-linear symmetry of the Gram commutes with
the resulting star projection, including at equality with the threshold. -/
theorem oneDate_halfThreshold_commutes {H : Hilbert} {κ : Type}
    (e : HilbertBasis κ ℂ H.E) (μ : κ → ℝ) (keep : Finset κ) {G : Op H}
    (hSelf : IsSelfAdjoint G) (hEig : ∀ i, G (e i) = (μ i : ℂ) • e i)
    (hKeep : ∀ i, i ∈ keep ↔ (1/2 : ℝ) ≤ μ i)
    (T : H.E → H.E) (hT : Continuous T) (hZero : T 0 = 0)
    (hAdd : ∀ x y, T (x+y) = T x + T y)
    (σ : ℂ → ℂ) (hSmul : ∀ z x, T (z • x) = σ z • T x)
    (hReal : ∀ r : ℝ, σ (r : ℂ) = r)
    (hG : Function.Commute G T) :
    Function.Commute (retained e keep).starProjection T := by
  let P := (retained e keep).starProjection
  have hOn (i : κ) : P (T (e i)) = T (P (e i)) := by
    have hEigen : G (T (e i)) = (μ i : ℂ) • T (e i) := by rw [hG.eq, hEig, hSmul, hReal]
    rw [starProjection_on_eigen e μ keep hSelf hEig hKeep hEigen,
      show P (e i) = if (1/2 : ℝ) ≤ μ i then e i else 0 from
        starProjection_apply_eigenvector e μ keep hKeep i]
    by_cases hi : (1/2 : ℝ) ≤ μ i
    · rw [ite_eq_left hi, ite_eq_left hi]
    · rw [ite_eq_right hi, ite_eq_right hi, hZero]
  intro v
  change P (T v) = T (P v)
  have hDense := Submodule.dense_iff_topologicalClosure_eq_top.mpr e.dense_span
  apply closure_minimal (t := {v | P (T v) = T (P v)}) _
    (isClosed_eq (P.continuous.comp hT) (hT.comp P.continuous)) (hDense v)
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact hOn i
  | zero => simp [hZero]
  | add x y _ _ hx hy =>
    change P (T x) = T (P x) at hx
    change P (T y) = T (P y) at hy
    change P (T (x+y)) = T (P (x+y))
    simp only [hAdd, map_add, hx, hy]
  | smul z x _ hx =>
    change P (T x) = T (P x) at hx
    change P (T (z • x)) = T (P (z • x))
    simp only [hSmul, map_smul, hx]

/-- For one radial taper and one scalar-plus-TT gate, the same complete
half-threshold subspace is invariant under all rotations and Fourier
reality. -/
theorem oneDate_taperedGate_threshold_symmetry {m : Space3 → ℝ} (hm : Measurable m)
    (hb : ∀ p, |m p| ≤ 1) (hRadial : ∀ R : Space3 ≃ₗᵢ[ℝ] Space3, ∀ p, m (R.symm p) = m p)
    {b α β δ ε αGate βGate d K : ℝ} (G : FillingOperators b α β δ ε αGate βGate d K)
    {κ : Type} (e : HilbertBasis κ ℂ positionHilbert.E) (μ : κ → ℝ) (keep : Finset κ)
    (hEig : let A := (smoothPositionRead hm hb).comp (componentOperator G.gate)
      ∀ i, (A.adjoint.comp A) (e i) = (μ i : ℂ) • e i)
    (hKeep : ∀ i, i ∈ keep ↔ (1/2 : ℝ) ≤ μ i) :
    (∀ R : Space3 ≃ₗᵢ[ℝ] Space3,
      Function.Commute (retained e keep).starProjection (componentMotion R 0)) ∧
    Function.Commute (retained e keep).starProjection componentRealMate := by
  let A := (smoothPositionRead hm hb).comp (componentOperator G.gate)
  have hSelf : IsSelfAdjoint (A.adjoint.comp A) := by
    change (A.adjoint.comp A).adjoint = A.adjoint.comp A
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  refine ⟨fun R => ?_, ?_⟩
  · let T := componentMotion R 0
    refine oneDate_halfThreshold_commutes e μ keep hSelf hEig hKeep T T.continuous
      T.map_zero T.map_add id T.map_smul (fun _ => rfl) ?_
    refine taperedGram_commute hm hb G T (fun v => ?_) (smoothPositionRead_rotation hm hb R (hRadial R))
    exact DFunLike.congr_fun (componentGate_commutes_motion G.gate_read R 0) v
  · refine oneDate_halfThreshold_commutes e μ keep hSelf hEig hKeep componentRealMate
      componentRealMate.continuous componentRealMate.map_zero componentRealMate.map_add
      (starRingEnd ℂ) componentMate_smul Complex.conj_ofReal ?_
    exact taperedGram_commute hm hb G componentRealMate
      (componentGate_commutes_realMate G.gate_read) (smoothPositionRead_mate hm hb)

end QG.Scalar.Laboratory
