import QG.Scalar.Scattering.Clustering.FastPacketNet
import QG.Scalar.Scattering.Products.OrderedPacketLinear

/-! Uniform testing of weakly null split columns after conversion. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition

variable {c : Constants} {x : Realized c}

/-- Strong adjoint convergence suffices to test weakly null split columns
against any sequence from the supported smooth packet family. -/
theorem fastConversion_split_pair (p : Packets x) {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)}
    (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ) (hlegs : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖)
    (hF : SmoothPackets c F P) {T : ℕ → Op x.H} {Y : Op x.H} {C : ℝ}
    (hT : ∀ j, ‖T j‖ ≤ C) (hs : ∀ v, Tendsto (fun j => (T j).adjoint v) atTop (𝓝 (Y v)))
    {u : ℕ → x.H.E} {B : ℝ} (hb : ∀ j, ‖u j‖ ≤ B)
    (hw : ∀ v, Tendsto (fun j => ⟪v, u j⟫_ℂ) atTop (𝓝 0))
    (f : ℕ → Sector n) (hf : ∀ j, f j ∈ F) :
    Tendsto (fun j => ⟪p.inject n (f j), T j (u j)⟫_ℂ) atTop (𝓝 0) := by
  have hC := (norm_nonneg (T 0)).trans (hT 0)
  have hB := (norm_nonneg (u 0)).trans (hb 0)
  have hFixed (v : x.H.E) : Tendsto (fun j => ⟪v, T j (u j)⟫_ℂ) atTop (𝓝 0) := by
    have herror : Tendsto (fun j => ⟪(T j).adjoint v - Y v, u j⟫_ℂ) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have hd := ((hs v).sub_const (Y v)).norm.mul_const B
      rw [sub_self, norm_zero, zero_mul] at hd
      exact squeeze_zero (fun _ => norm_nonneg _) (fun j =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb j) (norm_nonneg _))) hd
    simpa only [inner_sub_left, sub_add_cancel, adjoint_inner_left, zero_add] using
      herror.add (hw (Y v))
  have hBound (j : ℕ) : ‖T j (u j)‖ ≤ C * B :=
    ((T j).le_of_opNorm_le (hT j) (u j)).trans (mul_le_mul_of_nonneg_left (hb j) hC)
  have hOrd (g : Sector n) (hg : g ∈ F) : Ordered (cartesian c g) := (hF.1 g hg).2.1
  apply Metric.tendsto_nhds.2
  intro ε hε
  let η := (ε / 2) / (C * B + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  obtain ⟨G, hG, hGF, hNet⟩ := smoothPackets_finite_net hP hδ hlegs hF η hη
  have hCenters : ∀ᶠ j in atTop, ∀ g ∈ G, ‖⟪p.inject n g, T j (u j)⟫_ℂ‖ < ε / 2 :=
    (eventually_all_finite hG).mpr fun g _ => by
      simpa only [dist_zero_right] using
        Metric.tendsto_nhds.1 (hFixed (p.inject n g)) (ε / 2) (half_pos hε)
  filter_upwards [hCenters] with j hj
  obtain ⟨g, hg, hNearSect⟩ := hNet (f j) (hf j)
  have hSub : Ordered (cartesian c (f j - g)) := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_packet_linear c (hOrd g (hGF hg)) (hOrd (f j) (hf j)) (-1)
  have hInject : p.inject n (f j - g) = p.inject n (f j) - p.inject n g := by
    simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
      ordered_inject_linear p (hOrd g (hGF hg)) (hOrd (f j) (hf j)) (-1)
  have hNear : ‖p.inject n (f j) - p.inject n g‖ < η :=
    (hInject ▸ inject_norm_le_normSector p hSub).trans_lt hNearSect
  have hMove : ‖⟪p.inject n (f j) - p.inject n g, T j (u j)⟫_ℂ‖ ≤ ε / 2 := by
    calc
      _ ≤ ‖p.inject n (f j) - p.inject n g‖ * (C * B) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hBound j) (norm_nonneg _))
      _ ≤ η * (C * B) := mul_le_mul_of_nonneg_right hNear.le (mul_nonneg hC hB)
      _ ≤ η * (C * B + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le
      _ = ε / 2 := div_mul_cancel₀ _ (show C * B + 1 ≠ 0 by positivity)
  rw [dist_zero_right, ← sub_add_cancel ⟪p.inject n (f j), T j (u j)⟫_ℂ
    ⟪p.inject n g, T j (u j)⟫_ℂ, ← inner_sub_left]
  exact (norm_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hMove (hj g hg)).trans_eq (add_halves ε))

end QG.Scalar.Scattering
