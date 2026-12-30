import QG.Scalar.Scattering.Reserves.ReserveBandRotationMeasure
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Returning conjugation of the jointly chosen axial columns. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay
open private reserveAxialFactor reserveAxialScalar reserveAxialTT reserveAxialTensor
  from QG.Scalar.Scattering.Reserves.ReserveAxialSpin
open private reserveIsLargest reserveAxialUnitSpin from QG.Scalar.Scattering.Reserves.ReserveAxialColumns
open private reserveJointBandMass from QG.Scalar.Scattering.Reserves.ReserveHalfMeasurableColumns

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j m n : ℕ}

private def reserveRestRotation (R : Space3 ≃ₗᵢ[ℝ] Space3)
    (hR : LinearMap.det R.toLinearMap = 1) : Lorentz where
  L := (LinearEquiv.refl ℝ ℝ).prodCongr R.toLinearEquiv
  metric x y := by
    change -x.1 * y.1 + ⟪R x.2,R y.2⟫_ℝ = -x.1 * y.1 + ⟪x.2,y.2⟫_ℝ
    rw [R.inner_map_map]
  proper := by
    change LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap R.toLinearMap) = 1
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, hR]
  future := zero_lt_one

private theorem reserveJointBandMass_neg (C : Blocks M) (P : Space3)
    {D : Set ℝ} (hD : IsOpen D) :
    reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D (-P) =
      reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D P := by
  by_cases hP : P = 0
  · simp [hP]
  let e := reservePlaneE P
  let K := ℝ ∙ e
  let R := K.reflection
  have hframe := reservePlaneFrame_spec hP
  have hne : e ≠ 0 := fun hz => by
    have he : ‖e‖ = 1 := hframe.1
    simp [hz] at he
  have heK : e ∈ (ℝ ∙ P)ᗮ := by
    rw [← hframe.2.2.2]
    exact (show (ℝ ∙ e) ≤ (ℝ ∙ reservePlaneE P) ⊔ (ℝ ∙ reservePlaneF P) from le_sup_left)
      (Submodule.mem_span_singleton_self e)
  have hpK : P ∈ Kᗮ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have he : ⟪P,e⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp heK
    exact (real_inner_comm P e).trans he
  have hdim : Module.finrank ℝ Kᗮ = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal K
    have hK : Module.finrank ℝ K = 1 := finrank_span_singleton hne
    have h3 : Module.finrank ℝ Space3 = 3 := by simp [Space3]
    omega
  have hR : LinearMap.det R.toLinearMap = 1 := by
    rw [Submodule.det_reflection, hdim]
    norm_num
  let A := reserveRestRotation R hR
  have hA (x : Four) : A.L x = (x.1, R x.2) := rfl
  have hRP : R P = -P := K.reflection_mem_subspace_orthogonalComplement_eq_neg hpK
  simpa only [hRP] using reserveJointBandMass_rotate (c := c) (ϑ := ϑ) (j := j) (m := m) C R A hA P hD

private theorem reserveAxialPhase_neg (e f k : Space3) (s : ℤ) :
    reserveAxialPhase e (-f) s (-k) = (-1 : ℂ) ^ s * conj (reserveAxialPhase e f s k) := by
  have h : reserveAxialCoordinate e (-f) (-k) = -conj (reserveAxialCoordinate e f k) := by
    apply Complex.ext <;> simp [reserveAxialCoordinate, Complex.mul_re, Complex.mul_im]
  rw [reserveAxialPhase, reserveAxialPhase, h, norm_neg, Complex.norm_conj, neg_div,
    ← neg_one_mul, mul_zpow, map_zpow₀, map_div₀, Complex.conj_ofReal]

private theorem reserveAxialSpinColumn_return (P : Space3) (q : Shell n) (odd : Bool) (i : Fin n)
    (a : Spins n) : reserveAxialSpinColumn (-P) (-q) odd i a = conj (reserveAxialSpinColumn P q odd i a) := by
  have hP (k : Space3) : reserveAxialTensor (-P) (-k) = reserveAxialTensor P k := by
    have hQ : Project (-k) = Project k := by
      ext b d
      simp [Project, PiLp.neg_apply]
    simp [reserveAxialTensor, TTproject, hQ]
  unfold reserveAxialSpinColumn
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases hk : odd = true ∧ k = i
  · simp [reserveAxialFactor, reserveAxialScalar, hk]
  · simp only [reserveAxialFactor, ite_eq_right hk, Pi.neg_apply]
    rcases a k with ⟨b,d⟩ | t <;> simp [reserveAxialTT, hP]

private theorem reserveAxialUnitSpin_return (P e f : Space3) (s : ℤ) (odd : Bool) (q : Shell n)
    (i : Fin n) (a : Spins n) :
    (reserveAxialUnitSpin (-P) e (-f) s odd (-q) i).ofLp a =
      (-1 : ℂ) ^ s * conj ((reserveAxialUnitSpin P e f s odd q i).ofLp a) := by
  let u : ReserveSpinSpace n := WithLp.toLp 2 (reserveAxialSpinColumn P q odd i)
  let v : ReserveSpinSpace n := WithLp.toLp 2 (reserveAxialSpinColumn (-P) (-q) odd i)
  have hn : ‖v‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun b _ => by
      change ‖reserveAxialSpinColumn (-P) (-q) odd i b‖ ^ 2 = ‖reserveAxialSpinColumn P q odd i b‖ ^ 2
      rw [reserveAxialSpinColumn_return, Complex.norm_conj]
  change (reserveAxialPhase e (-f) s (-q i) * (‖v‖ : ℂ)⁻¹) *
      reserveAxialSpinColumn (-P) (-q) odd i a = _
  rw [hn, reserveAxialPhase_neg, reserveAxialSpinColumn_return]
  change _ = (-1 : ℂ) ^ s * conj ((reserveAxialPhase e f s (q i) * (‖u‖ : ℂ)⁻¹) *
    reserveAxialSpinColumn P q odd i a)
  simp only [map_mul, map_inv₀, Complex.conj_ofReal]
  ring

/-- The returning map is conjugation with the fixed, known phase `(-1)^s`.
The phase is the same in both halves and independent of momentum. -/
theorem reserveHalfAxialColumn_return (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (right : Bool) (s : ℤ) (odd : Bool) (l : ℕ) (P : Space3)
    (q : Shell (m+4)) (a : Spins (m+4)) :
    (reserveHalfAxialColumn (c := c) C ϑ j m right s odd l (-P) (-q)).ofLp a =
      (-1 : ℂ) ^ s * conj ((reserveHalfAxialColumn (c := c) C ϑ j m right s odd l P q).ofLp a) := by
  let D := reserveAxialInterval (reserveHalfBandIndex right l)
  let U (P : Space3) := reserveAxialBand (c := c) C ϑ j m P D
  let R : Space3 ≃ₗᵢ[ℝ] Space3 := LinearIsometryEquiv.neg ℝ
  have hU : -q ∈ U (-P) ↔ q ∈ U P := reserveAxialBand_joint_rotate C R P q D
  have hunit : -q ∈ unitShapes (m+4) ↔ q ∈ unitShapes (m+4) := reserveAxialUnit_rotate R q
  have hcut : -q ∈ unitShapes (m+4) ∩ U (-P) ↔ q ∈ unitShapes (m+4) ∩ U P := and_congr hunit hU
  have hl (i : Fin (m+4)) : reserveIsLargest (-q) i ↔ reserveIsLargest q i := by
    simp [reserveIsLargest]
  have hμ := reserveJointBandMass_neg (c := c) (ϑ := ϑ) (j := j) (m := m) C P (D := D) isOpen_Ioo
  let α := (Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D P))⁻¹
  have he : (reserveAxialColumn (U (-P)) (-P) (reservePlaneE (-P)) (reservePlaneF (-P)) s odd (-q)).ofLp a =
      (-1 : ℂ) ^ s * conj ((reserveAxialColumn (U P) P (reservePlaneE P) (reservePlaneF P) s odd q).ofLp a) := by
    rw [reservePlaneE_neg, reservePlaneF_neg]
    unfold reserveAxialColumn
    by_cases h : q ∈ unitShapes (m+4) ∩ U P
    · simp only [ite_eq_left h, ite_eq_left (hcut.mpr h), WithLp.ofLp_sum, Finset.sum_apply, map_sum,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : reserveIsLargest q i
      · simp only [ite_eq_left hi, ite_eq_left ((hl i).mpr hi), reserveAxialUnitSpin_return]
      · simp [hi, mt (hl i).mp hi]
    · simp [h, mt hcut.mp h]
  change (((Real.sqrt (reserveJointBandMass (c := c) (ϑ := ϑ) (j := j) (m := m) C D (-P)))⁻¹ : ℝ) : ℂ) *
      (reserveAxialColumn (U (-P)) (-P) (reservePlaneE (-P)) (reservePlaneF (-P)) s odd (-q)).ofLp a =
    (-1 : ℂ) ^ s * conj ((α : ℂ) *
      (reserveAxialColumn (U P) P (reservePlaneE P) (reservePlaneF P) s odd q).ofLp a)
  rw [hμ, he, map_mul, Complex.conj_ofReal]
  change (α : ℂ) * _ = _
  ring

end QG.Scalar.Scattering
