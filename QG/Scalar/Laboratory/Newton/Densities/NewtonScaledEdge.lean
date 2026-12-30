import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeWindow
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledDensity
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledWindow

/-! Uniform inverse-width bounds on the physical lower-edge density multipliers. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096

private abbrev PhaseJet := Space3 →L[ℝ] ↥freeSpace
private abbrev PhaseHessian := Space3 →L[ℝ] PhaseJet
private abbrev First := Space3 →L[ℝ] ℝ
private local instance : NormedAddCommGroup PhaseJet := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseJet := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup PhaseHessian := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ PhaseHessian := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup First := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ First := ContinuousLinearMap.toNormedSpace

/-- A common strong ball gives the weak contraction and both density
multiplier bounds with one inverse width per Cartesian derivative. -/
theorem newton_scaled_edge (c : Constants) {s : ℝ} (hs : 0 < s) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 1 ≤ C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let L := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ {y : Amp}, X 2 y → ‖newtonPoint y‖ ≤ r →
        let z := fun b => L.localize b (newtonPoint y)
        weakNorm (newtonPoint y) ≤ 1 ∧ (∀ b, weakNorm (z b) ≤ 1 ∧ ‖z b‖ ≤ s) ∧
        (∀ {β : ℝ}, 0 ≤ β → β ≤ r →
          let f := fun b => trialEinsteinDensity c (j^4-2) β (z b)
          Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ ∀ b,
            |f b| ≤ C ∧ ‖fderiv ℝ f b‖ ≤ C * ℓ⁻¹ ∧ ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ C * (ℓ⁻¹)^2) ∧
        (∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M),
          let f := fun b => newtonGramDensity hw hwC (z b)
          Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ ∀ b,
            |f b| ≤ C * M ∧ ‖fderiv ℝ f b‖ ≤ C * M * ℓ⁻¹ ∧
              ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ C * M * (ℓ⁻¹)^2) := by
  obtain ⟨K₀, hK₀, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨J₀, _, hPrices⟩ := newton_scaled_window
    (trialPositionBump_contDiff 4) positionBump_compactSupport
  obtain ⟨ρ, D, hρ, hD, hDensity⟩ := newton_scaled_density c
  obtain ⟨G, hG, hGram⟩ := newton_scaled_gram
  let t := min s (min 1 ρ)
  have ht : 0 < t := lt_min hs (lt_min zero_lt_one hρ)
  have hts : t ≤ s := min_le_left _ _
  have ht₁ : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htρ : t ≤ ρ := (min_le_right _ _).trans (min_le_right _ _)
  let K := max (max K₀ J₀) ‖weakHilbert‖
  have hKloc : K₀ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKjet : J₀ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKweak : ‖weakHilbert‖ ≤ K := le_max_right _ _
  have hK₁ : 1 ≤ K := hK₀.trans hKloc
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  let r := t / K
  have hr : 0 < r := div_pos ht hK
  have hKr : K * r = t := by
    dsimp only [r]
    rw [mul_comm, div_mul_cancel₀ _ hK.ne']
  have hrt : r ≤ t := (le_mul_of_one_le_left hr.le hK₁).trans_eq hKr
  let C := max 1 (max D G)
  have hDC : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hGC : G ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hTaylorPrice : D * t ^ 5 ≤ C :=
    (mul_le_of_le_one_right hD.le (pow_le_one₀ ht.le ht₁)).trans hDC
  refine ⟨r, C, hr, hrt.trans ht₁, le_max_left _ _, ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L y hy hx z
  have hInv : 0 ≤ ℓ⁻¹ := inv_nonneg.mpr hℓ.le
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  obtain ⟨_, hLoc⟩ := hInstalled L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁
  obtain ⟨J⟩ := newton_edge_window_jets c F j hj hq ℓ hℓ hy
  have hPrice := hPrices L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ hy J
  have hScale {a : ℝ} (ha : a ≤ K) : a * ‖newtonPoint y‖ ≤ t :=
    (mul_le_mul ha hx (norm_nonneg _) hK.le).trans_eq hKr
  have hWeak : weakNorm (newtonPoint y) ≤ 1 :=
    ((weakHilbert.le_opNorm _).trans (hScale hKweak)).trans ht₁
  have hz₁ (b : Space3) : HasFDerivAt z (J.first b) b := by
    simpa only [z, newton_point_eq hy] using J.first_rule b
  have hSize (b : Space3) : ‖z b‖ ≤ t :=
    ((L.localize b).le_opNorm _).trans (hScale ((hLoc b).1.trans hKloc))
  have hJets (b : Space3) :
      ‖z b‖ ≤ t ∧ ‖J.first b‖ ≤ t * ℓ⁻¹ ∧ ‖J.second b‖ ≤ t * (ℓ⁻¹)^2 := by
    have hJ := hPrice b
    rw [← newton_point_eq hy] at hJ
    exact ⟨hSize b, hJ.1.trans (mul_le_mul_of_nonneg_right (hScale hKjet) hInv),
      hJ.2.trans (mul_le_mul_of_nonneg_right (hScale hKjet) (sq_nonneg _))⟩
  have enlarge {f : Space3 → ℝ} {B B' : ℝ} (hB : B ≤ B')
      (hf : Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ ∀ b,
        |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
          ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2) :
      Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧ ∀ b,
        |f b| ≤ B' ∧ ‖fderiv ℝ f b‖ ≤ B' * ℓ⁻¹ ∧
          ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B' * (ℓ⁻¹)^2 := by
    refine ⟨hf.1, hf.2.1, fun b => ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := hf.2.2 b
    exact ⟨h₀.trans hB, h₁.trans (mul_le_mul_of_nonneg_right hB hInv),
      h₂.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))⟩
  refine ⟨hWeak, fun b => ⟨((hLoc b).2.2 _).trans hWeak, (hSize b).trans hts⟩, ?_, ?_⟩
  · intro β hβ hβr
    exact enlarge hTaylorPrice
      (hDensity (j^4-2) t β hℓ₁ z J.first J.second
        hβ (hβr.trans hrt) htρ hz₁ J.second_rule hJets)
  · intro w M hw hwC
    have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
    have hGramPrice : G * M * t ^ 4 ≤ C * M :=
      (mul_le_of_le_one_right (mul_nonneg hG.le hM) (pow_le_one₀ ht.le ht₁)).trans
        (mul_le_mul_of_nonneg_right hGC hM)
    exact enlarge hGramPrice
      (hGram hw hwC hℓ₁ z J.first J.second hz₁ J.second_rule hJets)

end QG.Scalar.Laboratory
