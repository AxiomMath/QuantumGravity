import QG.ScalarModel.Particle
import QG.Spectral.SparseDisplacement
import Mathlib.Analysis.Calculus.MeanValue

/-! Two chronological Stone factors controlled by their initial columns. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

/-- The chronological product is bounded by the sum of the two changes
on the same initial vector. -/
theorem poleStonePrice {H : Hilbert} {G : Fin 2 → Spectrum H}
    {U : Fin 2 → ℝ → Unitary H H} (h : ∀ i, Stone (G i) (U i))
    (t : ℝ) (v : H.E) {K : ℝ} (hg : ∀ i, ∃ w, Graph (G i).operator v w ∧ ‖w‖ ≤ K) :
    ‖((U 0 t).trans (U 1 t)) v - v‖ ≤ 2 * |t| * K := by
  have hu (i : Fin 2) : ‖U i t v - v‖ ≤ |t| * K := by
    obtain ⟨w, hw, hK⟩ := hg i
    have h0 : U i 0 v = v := by
      have he : U i 0 v = (G i).bounded (wave 0) v := (h i).1 0 v
      rw [he, waveZero, boundedOne]
    have hspeed (s : ℝ) (_ : s ∈ uIcc 0 t) : ‖Complex.I • U i s w‖ ≤ K := by
      simpa only [norm_smul, Complex.norm_I, one_mul, LinearIsometryEquiv.norm_map] using hK
    have hmean := (convex_uIcc (𝕜 := ℝ) 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => ((stoneAlong (h i) hw s).2).hasDerivWithinAt) hspeed
      left_mem_uIcc right_mem_uIcc
    simpa only [h0, sub_zero, Real.norm_eq_abs, mul_comm K] using hmean
  change ‖U 1 t (U 0 t v) - v‖ ≤ _
  calc
    _ ≤ ‖U 1 t (U 0 t v) - U 1 t v‖ + ‖U 1 t v - v‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖U 0 t v - v‖ + ‖U 1 t v - v‖ := by rw [← (U 1 t).map_sub, (U 1 t).norm_map]
    _ ≤ |t| * K + |t| * K := add_le_add (hu 0) (hu 1)
    _ = _ := by ring

/-- Uniform annular bounds for both initial generator columns give the same
annular rate for their chronological product at any fixed time. -/
theorem poleStonePrice_annular {c : Constants} {x : Realized c} {p : Packets x}
    {G : Fin 2 → Spectrum x.H} {U : Fin 2 → ℝ → Unitary x.H x.H}
    (h : ∀ i, Stone (G i) (U i)) (t : ℝ) (a b : ℝ)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ g, Amplitude g → inBand (a/L) (b/L) g →
      ∀ i, ∃ w, Graph (G i).operator (p.single g) w ∧ ‖w‖ ≤ L^(-1+ε) * normAmp g) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ g, Amplitude g → inBand (a/L) (b/L) g →
      ‖((U 0 t).trans (U 1 t)) (p.single g) - p.single g‖ ≤ L^(-1+ε) * normAmp g := by
  intro ε hε
  have hε₂ := half_pos hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), hg (ε/2) hε₂,
    (tendsto_rpow_atTop hε₂).eventually_ge_atTop (2 * |t|)] with L hL hgraph hfactor g hĝ hband
  apply (poleStonePrice h t (p.single g) (hgraph g hĝ hband)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ L^(ε/2) * L^(-1+ε/2) := mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; congr 1; ring

end QG.Scalar.Scattering
