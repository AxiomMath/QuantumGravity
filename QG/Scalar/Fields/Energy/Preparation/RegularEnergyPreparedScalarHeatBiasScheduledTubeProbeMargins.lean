import QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

/-! Uniform recentering on the reference family before tube admission. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry
open private cutoff_lipschitz from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private centre_le_of_uniform_margins from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth

/-- A compact radial reference family with an active probe point at
every profile supplies both positive normalization and a uniform
Lipschitz bound on the recentered probe centre. The prices depend on
the reference family, probes and cutoff. They are chosen before any
coefficient perturbation. -/
theorem regularHeatScheduledTube_compact_probe_margins {s : Schedule} {j : ℕ} (S : Stage s j)
    {ι : Type*} [TopologicalSpace ι] [CompactSpace ι] (f : ι → Amp)
    (hf : ∀ t, Amplitude (f t)) (hrad : ∀ t, radialScalar (f t))
    (hc : Continuous (fun t => ((hf t).1 sc).toLp (fun k => f t k sc)))
    (hHit : ∀ t, ∃ y : Space3, 0 < weight S.probe S.cutoff (f t) y) :
    ∃ δ > (0 : ℝ), ∃ lower > (0 : ℝ), ∃ H > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ t z, Amplitude z → lpNorm (fun k => z k sc - f t k sc) 2 volume < δ →
        Function.support (weight S.probe S.cutoff z) ⊆ closedBall (0 : Space3) H ∧
        Integrable (weight S.probe S.cutoff z) ∧
        Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
        lower ≤ normalization S.probe S.cutoff z ∧
        ‖centre S.probe S.cutoff z‖ ≤ K * lpNorm (fun k => z k sc - f t k sc) 2 volume := by
  obtain ⟨d, hd, lower, hLower, H, hH, hMarg⟩ :=
    stage_probe_margins_of_compact_scalar_family S f hf hc hHit
  obtain ⟨B₀, hB₀⟩ := (isCompact_univ : IsCompact (univ : Set ι)).exists_bound_of_continuousOn hc.continuousOn
  let B := max B₀ 0
  have hB (t : ι) : lpNorm (fun k => f t k sc) 2 volume ≤ B := by
    have h := hB₀ t (mem_univ t)
    rw [Lp.norm_toLp] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := cutoff_lipschitz S
  let K := (L : ℝ) * (2 * B + 1) * (∑ i, (lpNorm (fun k => S.probe i k sc) 2 volume)^2) *
    H * (volume : Measure Space3).real (closedBall (0 : Space3) H) / lower
  have hK : 0 ≤ K := by dsimp [K, B]; positivity
  refine ⟨min d 1, lt_min hd zero_lt_one, lower, hLower, H, hH, K, hK, fun t z hz hNear => ?_⟩
  obtain ⟨hS, hI, hMom, hNorm⟩ := hMarg z hz ⟨t, hNear.trans_le (min_le_left _ _)⟩
  have hSelf : lpNorm (fun k => f t k sc - f t k sc) 2 volume < d := by
    rw [show (fun k => f t k sc - f t k sc) = (0 : Space3 → ℂ) from funext fun _ => sub_self _, lpNorm_zero]
    exact hd
  obtain ⟨hSf, _, hMomf, hNormf⟩ := hMarg (f t) (hf t) ⟨t, hSelf⟩
  refine ⟨hS, hI, hMom, hNorm, ?_⟩
  exact centre_le_of_uniform_margins S (hf t) hz (hrad t) (hB t)
    (hNear.le.trans (min_le_right _ _)) hLower hSf hS hMomf hMom hNormf hNorm hL

/-- If the compact probe radius and Lipschitz constant have been paid
at the stage clock cap, the inverse-eighth width enters the probe
neighborhood and the recentered centre costs at most the inverse
squared bandwidth. -/
theorem regularHeatScheduledTube_paid_probe_budget {b δ K D : ℝ}
    (hb : 2 ≤ b) (hδ : 0 < δ) (hδBand : δ⁻¹ ≤ 2 * b)
    (hKBand : K ≤ 2 * b) (hD : 0 ≤ D) (hDBand : D < 1 / b ^ (8 : ℕ)) :
    D < δ ∧ K * D ≤ 1 / b ^ (2 : ℕ) := by
  have hb₀ : 0 < b := by linarith
  have hbb : 1 ≤ b := by linarith
  have hB (n : ℕ) (hn : 1 ≤ n) : 2 ≤ b ^ n :=
    hb.trans (le_self_pow₀ hbb (by omega))
  have hCancel : 2 * b ≤ b ^ (8 : ℕ) := by
    rw [show (8 : ℕ) = 7 + 1 by rfl, pow_succ]
    exact mul_le_mul_of_nonneg_right (hB 7 (by decide)) hb₀.le
  have hRadius : 1 / b ^ (8 : ℕ) ≤ δ := by
    rw [one_div]
    exact (inv_le_comm₀ (by positivity) hδ).mpr (hδBand.trans hCancel)
  refine ⟨hDBand.trans_le hRadius, ?_⟩
  calc
    _ ≤ (2 * b) * (1 / b ^ (8 : ℕ)) :=
      mul_le_mul hKBand hDBand.le hD (by positivity)
    _ = 2 / b ^ (7 : ℕ) := by field_simp
    _ ≤ 1 / b ^ (2 : ℕ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul, show (7 : ℕ) = 5 + 2 by rfl, pow_add]
      exact mul_le_mul_of_nonneg_right (hB 5 (by decide)) (by positivity)

end QG.Scalar.Fields
