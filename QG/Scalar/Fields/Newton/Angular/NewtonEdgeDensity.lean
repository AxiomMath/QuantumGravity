import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

/-! Uniform center-density bound for the actual lower-edge operators. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
  QG.Scalar.Geometry.Dirichlet
open private positionBump_compactSupport positionBump_abs_le_one edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The center density is continuous in position and uniformly bounded on
a fixed strong free-space ball, for all lower-edge tapers and retained degrees. -/
theorem newton_edge_density (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ),
        1 ≤ ℓ → ∀ (N : ℕ) (β : ℝ) (x : ↥freeSpace), 0 ≤ β → β ≤ r → ‖x‖ ≤ r →
          let d (b : Space3) :=
            trialEinsteinDensity c N β ((newtonEdgeOperators c F j hj hq ℓ hℓ).localize b x)
          Continuous d ∧ ∀ b, |d b| ≤ C := by
  have hη := trialPositionBump_contDiff 2
  obtain ⟨K, hK, hInstalled⟩ :=
    trialEinsteinInstalledLocalizer_bounds hη positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨s, B, hs, hB, hDensity⟩ := trialEinsteinDensity_bounds c
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨s / K, B * s ^ 5, div_pos hs hK₀, mul_pos hB (pow_pos hs _), ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ N β x hβ hβr hxr d
  let L := newtonEdgeOperators c F j hj hq ℓ hℓ
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  obtain ⟨_, hLoc⟩ := hInstalled L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁
  have hLocCont := trialEinsteinInstalledLocalizer_continuous L hη
    positionBump_compactSupport positionBump_abs_le_one hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ x
  have hDensityCont : Continuous (trialEinsteinDensity c N β) :=
    continuous_iff_continuousAt.mpr fun z => (trialEinsteinDensity_hasFDerivAt c N β z).continuousAt
  refine ⟨hDensityCont.comp hLocCont, ?_⟩
  intro b
  have hxs : ‖L.localize b x‖ ≤ s := by
    calc
      ‖L.localize b x‖ ≤ ‖L.localize b‖ * ‖x‖ := (L.localize b).le_opNorm x
      _ ≤ K * (s / K) := mul_le_mul (hLoc b).1 hxr (norm_nonneg _) hK₀.le
      _ = s := by rw [mul_comm, div_mul_cancel₀ _ hK₀.ne']
  exact (hDensity N s β (L.localize b x) hβ (hβr.trans (div_le_self hs.le hK)) hxs le_rfl).1

end QG.Scalar.Fields
