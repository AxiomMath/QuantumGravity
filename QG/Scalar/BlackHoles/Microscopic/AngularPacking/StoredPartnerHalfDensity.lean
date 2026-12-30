import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerRegularity
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerColumns

/-! Normalize smooth angular half-densities directly in the Cartesian
Fock sector, with compact support separated from every singular locus. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical
open QG.Canonical.BindingRanges
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Microscopic.StoredPartnerHalfDensity

open StoredPolygonCoordinates StoredPartnerRegularity
open StoredPartnerColumns (Profile count)

variable {c : Constants} {s : IdleLaw.Setting} {e m τ C : ℝ} {odd : Bool}

private abbrev shell (odd : Bool) := Shell (count odd)

private def numerator (c : Constants) (A : Space3 → ℝ → shell odd → ℂ) (k : shell odd) : ℂ :=
  A (Body.momentum c k) (Body.energy c k) (shape k)

/-- The precise regularity and occupancy interface for a smooth stored
shape profile in Cartesian Lebesgue coordinates. -/
structure Data (c : Constants) (s : IdleLaw.Setting) (e m τ C : ℝ) (odd : Bool) where
  coefficient : Space3 → ℝ → shell odd → ℂ
  angular : ∀ P E y, (∑ j, y j) = 0 → (∑ j, ‖y j‖) = 1 →
    ∃ a ∈ Driven.degree (Jp s), ∀ G, spinFrame G → a G = coefficient P E (spun G y)
  smooth : ∀ k ∈ tsupport (numerator c coefficient), ContDiffAt ℝ ∞ (numerator c coefficient) k
  compact : HasCompactSupport (numerator c coefficient)
  regular : tsupport (numerator c coefficient) ⊆ {k | Regular c k}
  perm : ∀ π : Equiv.Perm (Fin (count odd)), ∀ k, pull c coefficient (k ∘ π) = pull c coefficient k
  support : ∀ k, numerator c coefficient k ≠ 0 →
    (∀ j, frequency c (k j) ∈ BodyPlacement.partnerBand s C) ∧
    |Body.energy c k-e| + ‖Body.momentum c k‖ ≤ C*m^(-1+τ)
  nonzero : ∃ k, numerator c coefficient k ≠ 0

variable (D : Data c s e m τ C odd)

private theorem count_pos : 0 < count odd := by cases odd <;> decide

private theorem pull_smooth : ContDiff ℝ ∞ (pull c D.coefficient) :=
  smooth_div_halfDensity count_pos D.smooth D.regular

private theorem pull_compact : HasCompactSupport (pull c D.coefficient) := by
  apply HasCompactSupport.intro D.compact
  intro k hk
  have hz : numerator c D.coefficient k = 0 := by
    by_contra h
    exact hk (subset_tsupport _ h)
  change numerator c D.coefficient k / _ = 0
  rw [hz, zero_div]

private def mass : ℝ := ∫ k, ‖pull c D.coefficient k‖ ^ 2

private theorem mass_pos : 0 < mass D := by
  let q (k : shell odd) := ‖pull c D.coefficient k‖ ^ 2
  have hq : Continuous q := (pull_smooth D).continuous.norm.pow 2
  have hc : HasCompactSupport q :=
    (pull_compact D).comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  obtain ⟨k, hk⟩ := D.nonzero
  have hd := halfDensity_pos count_pos (D.regular (subset_tsupport _ hk))
  have hn : pull c D.coefficient k ≠ 0 :=
    div_ne_zero hk (Complex.ofReal_ne_zero.mpr hd.ne')
  exact integral_pos_of_integrable_nonneg_nonzero hq (hq.integrable_of_hasCompactSupport hc)
    (fun _ => sq_nonneg _) (x := k) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))

/-- The normalized physical profile with its exact angular law. -/
def profile : Profile c s e m τ C odd := by
  let L : ℝ := (Real.sqrt (mass D))⁻¹
  have hL : 0 < L := inv_pos.mpr (Real.sqrt_pos.mpr (mass_pos D))
  refine ⟨fun k => (L : ℂ) * pull c D.coefficient k, contDiff_const.mul (pull_smooth D),
    (pull_compact D).mul_left, fun π k => congrArg ((L : ℂ) * ·) (D.perm π k), ?_, ?_, ?_⟩
  · let A (P : Space3) (E : ℝ) (y : shell odd) := (L : ℂ) * D.coefficient P E y
    have he (k : shell odd) : pull c A k = (L : ℂ) * pull c D.coefficient k := by
      simp only [pull, A, mul_div_assoc]
    simp_rw [← he]
    apply StoredPolygonCoordinates.angular count_pos A
    intro P E y hy hper
    obtain ⟨a, ha, hread⟩ := D.angular P E y hy hper
    exact ⟨(L : ℂ) • a, Submodule.smul_mem _ _ ha, fun G hG =>
      congrArg ((L : ℂ) * ·) (hread G hG)⟩
  · intro k hk
    apply D.support k
    intro hz
    exact (right_ne_zero_of_mul hk) (show numerator c D.coefficient k / _ = 0 by rw [hz, zero_div])
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, mul_pow,
      integral_const_mul]
    change (Real.sqrt (mass D))⁻¹ ^ 2 * mass D = 1
    rw [inv_pow, Real.sq_sqrt (mass_pos D).le, inv_mul_cancel₀ (mass_pos D).ne']

theorem profile_eq_zero {k : shell odd}
    (h : D.coefficient (Body.momentum c k) (Body.energy c k) (shape k) = 0) :
    (profile D).fn k = 0 := by
  change (↑((Real.sqrt (mass D))⁻¹) : ℂ) * pull c D.coefficient k = 0
  rw [pull, h, zero_div, mul_zero]

theorem profile_parity (ε : ℂ)
    (h : ∀ k, pull c D.coefficient (-k) = ε * pull c D.coefficient k) (k : shell odd) :
    (profile D).fn (-k) = ε * (profile D).fn k := by
  change (↑((Real.sqrt (mass D))⁻¹) : ℂ) * pull c D.coefficient (-k) =
    ε * ((↑((Real.sqrt (mass D))⁻¹) : ℂ) * pull c D.coefficient k)
  rw [h]
  ring

end QG.Scalar.Microscopic.StoredPartnerHalfDensity
