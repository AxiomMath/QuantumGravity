import QG.Scalar.Geometry.Flow.CutCompact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-! Physical accuracy upgrades to order two uniformly on compact reference sets. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X)
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem orderTwo_tendsto_of_physical_tendsto {u : ℕ → Amp} {w : Amp} {B : ℝ}
    (hB : 0 ≤ B) (hu : ∀ n, X 3 (u n)) (hNorm : ∀ n, xNorm 3 (u n) ≤ B) (hw : X 2 w)
    (h : Tendsto (fun n => ampLp (u n)) atTop (𝓝 (ampLp w))) :
    Tendsto (fun n => xNorm 2 (u n - w)) atTop (𝓝 0) := by
  have hu₂ (n : ℕ) : X 2 (u n) := (lower_X (by decide : 2 ≤ 3) (hu n)).1
  have huAmp (n : ℕ) : Amplitude (u n) := (amplitude_norm_of_order (hu n)).1
  have hCauchy : CauchySeq (fun n => coordinates 2 (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    let A := 1 + 4 * B / η
    have hA : 0 < A := by dsimp only [A]; positivity
    have hTail : A⁻¹ * (2 * B) ≤ η / 2 := by
      rw [← div_eq_inv_mul, div_le_iff₀ hA]
      have hEq : (η / 2) * A = η / 2 + 2 * B := by
        dsimp only [A]
        field_simp [hη.ne']
        ring
      rw [hEq]
      exact le_add_of_nonneg_left (half_pos hη).le
    let d := (η / 2) / A^2
    have hd : 0 < d := div_pos (half_pos hη) (pow_pos hA 2)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq d hd
    refine ⟨N, fun n hn k hk => ?_⟩
    have hPhys : normAmp (u n - u k) < d := by
      rw [← ampLp_norm (amplitude_sub (huAmp n) (huAmp k)), ampLp_sub (huAmp n) (huAmp k),
        ← dist_eq_norm]
      exact hN n hn k hk
    have hHigh : xNorm 3 (u n - u k) ≤ 2 * B :=
      (xNorm_sub_le_add (hu n) (hu k)).trans
        ((add_le_add (hNorm n) (hNorm k)).trans_eq (two_mul B).symm)
    rw [dist_eq_norm, ← coordinates_sub (hu₂ n) (hu₂ k)]
    calc
      _ ≤ xNorm 2 (u n - u k) := coordinates_norm_le_xNorm (x_sub (hu₂ n) (hu₂ k))
      _ ≤ A ^ 2 * normAmp (u n - u k) + A⁻¹ * xNorm 3 (u n - u k) :=
        xNorm_split_bound hA (x_sub (hu n) (hu k))
      _ < A ^ 2 * d + η / 2 :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hPhys (pow_pos hA _))
          ((mul_le_mul_of_nonneg_left hHigh (inv_nonneg.mpr hA.le)).trans hTail)
      _ = η := by
        rw [show A ^ 2 * d = η / 2 by rw [mul_comm]; exact div_mul_cancel₀ _ (pow_ne_zero _ hA.ne')]
        ring
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hpFree := freeSpace_closed.mem_of_tendsto hp
    (.of_forall fun n => coordinates_mem_freeSpace (hu₂ n))
  obtain ⟨v, hv, hvp⟩ := freeSpace_realize hpFree
  rw [← hvp] at hp
  have hAmpEq : ampLp v = ampLp w := tendsto_nhds_unique (ampLp_tendsto_of_coordinates hv hu₂ hp) h
  have hAe := ae_of_ampLp_eq (amplitude_norm_of_order hv).1 (amplitude_norm_of_order hw).1 hAmpEq
  rw [Canonical.SmallBranch.coordinates_congr hv hw hAe] at hp
  exact xNorm_sub_tendsto_of_coordinates hw (.of_forall hu₂) hp

/-- A uniform order-three bound on the approximants upgrades ordinary
amplitude accuracy to uniform order-two accuracy on a compact reference set. -/
theorem newton_compact_accuracy {Q : Set Amp} (hQ : ∀ w ∈ Q, X 2 w)
    (hc : IsCompact (coordinates 2 '' Q)) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ w ∈ Q, ∀ {y : Amp}, X 3 y → xNorm 3 y ≤ B →
      normAmp (y - w) ≤ δ → xNorm 2 (y - w) ≤ ε := by
  by_contra! hFail
  have hBad (n : ℕ) : ∃ w ∈ Q, ∃ y : Amp, X 3 y ∧ xNorm 3 y ≤ B ∧
      normAmp (y - w) ≤ 1 / ((n : ℝ) + 1) ∧ ε < xNorm 2 (y - w) :=
    hFail _ (by positivity)
  choose w hw y hy hYNorm hNear hFar using hBad
  obtain ⟨p, ⟨w₀, hw₀, rfl⟩, φ, hφ, hWCoords⟩ :=
    hc.tendsto_subseq (x := fun n => coordinates 2 (w n)) (fun n => mem_image_of_mem _ (hw n))
  have hw₂ (n : ℕ) : X 2 (w (φ n)) := hQ _ (hw _)
  have hW := ampLp_tendsto_of_coordinates (hQ _ hw₀) hw₂ hWCoords
  have hClose : Tendsto (fun n => ampLp (y (φ n)) - ampLp (w (φ n))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hRate : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hRate.comp hφ.tendsto_atTop) (fun _ => norm_nonneg _) (fun n => ?_)
    rw [← ampLp_sub (amplitude_norm_of_order (hy _)).1 (amplitude_norm_of_order (hw₂ n)).1,
      ampLp_norm (amplitude_norm_of_order (x_sub (lower_X (by decide : 2 ≤ 3) (hy _)).1 (hw₂ n))).1]
    exact hNear (φ n)
  have hY : Tendsto (fun n => ampLp (y (φ n))) atTop (𝓝 (ampLp w₀)) := by
    simpa only [sub_add_cancel, zero_add] using hClose.add hW
  have hW₂ := xNorm_sub_tendsto_of_coordinates (hQ _ hw₀) (.of_forall hw₂) hWCoords
  have hY₂ := orderTwo_tendsto_of_physical_tendsto hB (fun n => hy (φ n))
    (fun n => hYNorm (φ n)) (hQ _ hw₀) hY
  have hSum : Tendsto (fun n => xNorm 2 (y (φ n) - w₀) + xNorm 2 (w (φ n) - w₀))
      atTop (𝓝 0) := by simpa only [add_zero] using hY₂.add hW₂
  apply hε.not_ge
  refine ge_of_tendsto' hSum (fun n => (hFar (φ n)).le.trans ?_)
  rw [← sub_sub_sub_cancel_right (y (φ n)) (w (φ n)) w₀]
  exact xNorm_sub_le_add (x_sub (lower_X (by decide : 2 ≤ 3) (hy _)).1 (hQ _ hw₀))
    (x_sub (hw₂ n) (hQ _ hw₀))

end QG.Scalar.Laboratory
