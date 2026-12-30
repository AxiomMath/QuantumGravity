import QG.Scalar.Measurements.Area.IntervalRelative
import QG.Scalar.Measurements.Area.Resolvent.AreaIntervalResolvent
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFarTail
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet

/-! Resolvent density in the unbounded variable and the change of reference. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area

open ScalarModel Witness Recognition QG.Scalar.Laboratory QG.Scalar.Laboratory.RelativeVariational QG.Scalar.Laboratory.Enlargement
open private generatedStarAlgebra generatedStarAlgebra_coe from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCompactAlphabet

variable {H : Hilbert} {M : Algebra H}

/-- The full test envelope with its compactification Jacobian. -/
def costDensity (M : Algebra H) (ρ σ : State H) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1+s)⁻¹ ^ 2) * relativeEnvelope M ρ σ (1+s)⁻¹

theorem costDensity_measurable (M : Algebra H) (ρ σ : State H) :
    Measurable (costDensity M ρ σ) :=
  (((measurable_const.add measurable_id).inv.pow_const 2).ennreal_ofReal).mul
    ((relativeEnvelope_measurable M ρ σ).comp (measurable_const.add measurable_id).inv)

theorem intervalCost_resolvent (M : Algebra H) (ρ σ : State H) :
    intervalCost M ρ σ = ∫⁻ s in Ioi (0 : ℝ), costDensity M ρ σ s := by
  let f (s : ℝ) := (1+s)⁻¹
  have him : f '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h : 1 < 1+s := lt_add_of_pos_right _ hs
      exact ⟨inv_pos.mpr (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩
    · rintro ⟨hx, h1⟩
      exact ⟨x⁻¹-1, sub_pos.mpr (one_lt_inv₀ hx |>.mpr h1), by simp [f]⟩
  have hd (s : ℝ) (hs : s ∈ Ioi (0 : ℝ)) : HasDerivAt f (-(f s ^ 2)) s := by
    have h : 0 < s := hs
    refine (((hasDerivAt_id' s).const_add 1).inv (by positivity)).congr_deriv ?_
    simp [f, div_eq_mul_inv]
  have hinj : InjOn f (Ioi 0) := fun _ _ _ _ h => add_left_cancel (inv_injective h)
  rw [intervalCost, ← him, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun s hs => (hd s hs).hasDerivWithinAt) hinj]
  simp only [abs_neg, abs_of_nonneg (sq_nonneg (_ : ℝ)), costDensity, f]

private theorem centered_eq {v o : H.E} (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    {s : ℝ} (hs : 0 < s) (Z : Op H) :
    (1+s)⁻¹ ^ 2 * operatorTest (Density.pure v hv) (Density.pure o ho) Z (1+s)⁻¹ =
      (areaColumnTrial s v v o (areaCenteredTrial (1+s)⁻¹ Z) - (1+s)⁻¹) / s := by
  have hp : 0 < 1+s := by positivity
  have h := areaColumnTrial_centered v o hv ho (inv_pos.mpr hp).ne' Z
  rw [show (1-(1+s)⁻¹)/(1+s)⁻¹ = s by field_simp; ring] at h
  rw [h]
  field_simp
  ring

private theorem center_mem {Z : Op H} (hZ : Z ∈ generated M) (x : ℝ) :
    areaCenteredTrial x Z ∈ generated M := by
  rw [← generatedStarAlgebra_coe] at *
  let S := generatedStarAlgebra M
  exact S.add_mem (S.smul_mem S.one_mem _) (S.smul_mem (S.star_mem' hZ) _)

private theorem center_onto (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1)
    {X : Op H} (hX : X ∈ generated M) :
    ∃ Z ∈ generated M, areaCenteredTrial x Z = X := by
  let a := ((x * (1-x) : ℝ) : ℂ)
  let Y := a⁻¹ • (X - (x : ℂ) • 1)
  have hmem : Y.adjoint ∈ generated M := by
    rw [← generatedStarAlgebra_coe] at hX ⊢
    let S := generatedStarAlgebra M
    exact S.star_mem' (S.smul_mem (S.sub_mem hX (S.smul_mem S.one_mem _)) _)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'
  refine ⟨Y.adjoint, hmem, ?_⟩
  rw [areaCenteredTrial, ContinuousLinearMap.adjoint_adjoint, show Y =
    a⁻¹ • (X - (x : ℂ) • 1) from rfl, smul_smul, mul_inv_cancel₀ ha, one_smul, add_sub_cancel]

/-- An upper test need only control the uncentered column on this algebra. -/
theorem costDensity_le_of_trial {v o : H.E} (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    {σ ω : State H} (hσ : ∀ A, σ.read A = ev v A) (hω : ∀ A, ω.read A = ev o A)
    {s : ℝ} (hs : 0 < s) {b : ℝ}
    (h : ∀ X ∈ generated M, areaColumnTrial s v v o X ≤ b) :
    costDensity (generated M) σ ω s ≤ ENNReal.ofReal ((b - (1+s)⁻¹)/s) := by
  rw [costDensity, relativeEnvelope, ENNReal.mul_iSup]
  refine iSup_le fun Z => ?_
  have hz : operatorTest σ ω Z.val (1+s)⁻¹ =
      operatorTest (Density.pure v hv) (Density.pure o ho) Z.val (1+s)⁻¹ := by
    simp only [operatorTest, hσ, hω, pureRead, ev]
  rw [hz, ← ENNReal.ofReal_mul (sq_nonneg _), centered_eq hv ho hs]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (sub_le_sub (h _ (center_mem Z.property _)) le_rfl) hs.le)

/-- Changing the reference to a mixture charges only the extra adjoint
column. This bound is uniform all the way to zero probability. -/
theorem mixedTrial_le_costDensity {v o : H.E} (hv : ‖v‖ = 1) (ho : ‖o‖ = 1)
    {σ ρ : State H} {p : ℝ} (hp : 0 ≤ p)
    (hσ : ∀ A, σ.read A = ev v A)
    (hρ : ∀ A, ρ.read A = ((1-p : ℝ) : ℂ) * ev o A + (p : ℂ) * σ.read A)
    {s : ℝ} (hs : 0 < s) {X : Op H} (hX : X ∈ generated M) :
    ENNReal.ofReal ((areaColumnTrial s v v o X - (1+s)⁻¹)/s - p*‖X‖^2) ≤
      costDensity (generated M) σ ρ s := by
  let q := (1+s)⁻¹
  have hq : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨by unfold q; positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ hs)⟩
  obtain ⟨Z, hz, hZX⟩ := center_onto q hq hX
  have hlin : operatorTest σ ρ Z q =
      (1-p)*operatorTest (Density.pure v hv) (Density.pure o ho) Z q +
      p*operatorTest (Density.pure v hv) (Density.pure v hv) Z q := by
    simp only [operatorTest, hρ, hσ, pureRead, ev, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  rw [costDensity, relativeEnvelope]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_iSup
    (fun A : generated M => ENNReal.ofReal (operatorTest σ ρ A.val q)) ⟨Z,hz⟩) bot_le)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), hlin]
  apply ENNReal.ofReal_le_ofReal
  have hn : ‖X.adjoint v‖^2 ≤ ‖X‖^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    simpa only [hv, mul_one, ContinuousLinearMap.adjoint.norm_map] using X.adjoint.le_opNorm v
  have he : q^2 * ((1-p)*operatorTest (Density.pure v hv) (Density.pure o ho) Z q +
      p*operatorTest (Density.pure v hv) (Density.pure v hv) Z q) =
      (areaColumnTrial s v v o X - q)/s + p * (‖X.adjoint o‖^2 - ‖X.adjoint v‖^2) := by
    rw [mul_add, mul_left_comm (q^2) (1-p), mul_left_comm (q^2) p,
      centered_eq hv ho hs, centered_eq hv hv hs, hZX, areaColumnTrial, areaColumnTrial]
    unfold q
    field_simp
    ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_left hn hp, mul_nonneg hp (sq_nonneg ‖X.adjoint o‖)]

end QG.Scalar.Measurements.Area
