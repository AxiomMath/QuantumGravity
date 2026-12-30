import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeWindow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionJetPrices

/-! Uniform position multiplier bounds for the density at the lower edges. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private local instance : NormedAddCommGroup (Space3 →L[ℝ] ↥freeSpace) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Space3 →L[ℝ] ↥freeSpace) :=
  ContinuousLinearMap.toNormedSpace

private theorem newton_edge_multiplier_of_jets (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ (N : ℕ) {t β : ℝ} {y : Amp} (hy : X 2 y), TrialEinsteinWindowPositionJets L hy →
          0 ≤ β → β ≤ t → t ≤ r → ‖trialStrongPoint hy‖ ≤ t →
          trialEinsteinMultiplierBound
            (fun b => trialEinsteinDensity c N β (L.localize b (trialStrongPoint hy))) (C * t ^ 5) := by
  obtain ⟨K₀, hK₀, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨J₀, _, hPrices⟩ := trialEinsteinInstalledPositionJetPrices
    (trialPositionBump_contDiff 4) positionBump_compactSupport
  obtain ⟨s, C, hs, hC, hDensity⟩ := trialEinsteinDensity_positionBounds c
  let K := max K₀ J₀
  have hK : 1 ≤ K := hK₀.trans (le_max_left _ _)
  have hK_pos := zero_lt_one.trans_le hK
  refine ⟨s / K, C * K ^ 5, div_pos hs hK_pos, mul_pos hC (pow_pos hK_pos _), ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L N t β y hy J hβ hβt ht hx
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  obtain ⟨_, hLoc⟩ := hInstalled L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁
  have hJet := hPrices L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ hy J
  have hβK := hβt.trans (le_mul_of_one_le_left (hβ.trans hβt) hK)
  have hKt : K * t ≤ s := by
    rw [mul_comm K, ← le_div_iff₀ hK_pos]
    exact ht
  have hBounds (b : Space3) :
      ‖L.localize b (trialStrongPoint hy)‖ ≤ K * t ∧
        ‖J.first b‖ ≤ K * t ∧ ‖J.second b‖ ≤ K * t := by
    have hJ : J₀ * ‖trialStrongPoint hy‖ ≤ K * t :=
      mul_le_mul (le_max_right _ _) hx (norm_nonneg _) hK_pos.le
    exact ⟨((L.localize b).le_opNorm _).trans
      (mul_le_mul ((hLoc b).1.trans (le_max_left _ _)) hx (norm_nonneg _) hK_pos.le),
      (hJet b).1.trans hJ, (hJet b).2.trans hJ⟩
  simpa only [mul_pow, ← mul_assoc] using
    hDensity N (K * t) β (fun b => L.localize b (trialStrongPoint hy)) J.first J.second
      hβ hβK hKt J.first_rule J.second_rule hBounds


/-- Uniform in the lower-edge cutoffs, center, window scale and retained
degree, the localized density has the position multiplier bound of order five. -/
theorem newton_edge_multiplier (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ (N : ℕ) {t β : ℝ} (u : ↥freeSpace),
          0 ≤ β → β ≤ t → t ≤ r → ‖u‖ ≤ t →
          trialEinsteinMultiplierBound (fun b => trialEinsteinDensity c N β (L.localize b u))
            (C * t ^ 5) := by
  obtain ⟨r, C, hr, hC, hBound⟩ := newton_edge_multiplier_of_jets c
  refine ⟨r, C, hr, hC, ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L N t β u hβ hβt ht hu
  obtain ⟨y, hy, hyu⟩ := freeSpace_realize u.property
  have hEq : trialStrongPoint hy = u := Subtype.ext hyu
  subst u
  obtain ⟨J⟩ := newton_edge_window_jets c F j hj hq ℓ hℓ hy
  exact hBound F j hj hq ℓ hℓ hℓ₁ N hy J hβ hβt ht hu

end QG.Scalar.Laboratory
