import QG.ScalarModel.Waves
import QG.Scalar.Scattering.Products.FieldRemainder

/-! Eventual norm approximation transfers one-date and two-date field limits. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel

variable {c : Constants} {x : Realized c}

/-- A family can be approximated to any norm precision eventually at the given end. -/
def FieldApproximation (x : Realized c) (P : (ℝ → x.H.E) → Prop)
    (out : Bool) (u : ℝ → x.H.E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w, P w ∧ ∀ᶠ t in times out, ‖u t - w t‖ ≤ ε

variable {P Q : (ℝ → x.H.E) → Prop} {u v : ℝ → x.H.E}

/-- Weak convergence to zero passes to an eventual norm approximation. -/
theorem FieldApproximation.weak {out : Bool} (hu : FieldApproximation x P out u)
    (h : ∀ w, P w → ∀ z, Tendsto (fun t => ⟪z, w t⟫_ℂ) (times out) (𝓝 0))
    (z : x.H.E) : Tendsto (fun t => ⟪z, u t⟫_ℂ) (times out) (𝓝 0) := by
  simp only [Metric.tendsto_nhds, dist_zero_right] at h ⊢
  intro ε hε
  let δ := (ε / 2) / (‖z‖ + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨w, hw, hclose⟩ := hu δ hδ
  filter_upwards [hclose, h w hw z (ε / 2) (half_pos hε)] with t ht hwlim
  have htest : ‖⟪z, u t - w t⟫_ℂ‖ ≤ ε / 2 := calc
    _ ≤ ‖z‖ * ‖u t - w t‖ := norm_inner_le_norm _ _
    _ ≤ (‖z‖ + 1) * δ :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) ht (norm_nonneg _) (by positivity)
    _ = ε / 2 := by
      dsimp [δ]
      rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  calc
    ‖⟪z, u t⟫_ℂ‖ = ‖⟪z, u t - w t⟫_ℂ + ⟪z, w t⟫_ℂ‖ := by
      rw [← inner_add_right, sub_add_cancel]
    _ ≤ ‖⟪z, u t - w t⟫_ℂ‖ + ‖⟪z, w t⟫_ℂ‖ := norm_add_le _ _
    _ < ε := by linarith

/-- The pairing limit transfers to bounded families at their respective ends. -/
theorem FieldApproximation.pair (hu : FieldApproximation x P false u)
    (hv : FieldApproximation x Q true v) (B : Op x.H)
    (bu : ∃ b, ∀ t, ‖u t‖ ≤ b) (bv : ∃ b, ∀ t, ‖v t‖ ≤ b)
    (h : ∀ w y, P w → Q y →
      Tendsto (fun t : ℝ × ℝ => ⟪y t.2, B (w t.1)⟫_ℂ) (atBot ×ˢ atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ × ℝ => ⟪v t.2, B (u t.1)⟫_ℂ) (atBot ×ˢ atTop) (𝓝 0) := by
  obtain ⟨U, hU⟩ := bu
  obtain ⟨V, hV⟩ := bv
  have hU₀ : 0 ≤ U := (norm_nonneg _).trans (hU 0)
  have hV₀ : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  let K := ‖B‖ * (U + V + 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  simp only [Metric.tendsto_nhds, dist_zero_right] at h ⊢
  intro ε hε
  let δ := min 1 ((ε / 2) / (K + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hKδ : K * δ ≤ ε / 2 := calc
    _ ≤ (K + 1) * ((ε / 2) / (K + 1)) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) hδ.le (by positivity)
    _ = ε / 2 := by rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  obtain ⟨w, hw, hwu⟩ := hu δ hδ
  obtain ⟨y, hy, hyv⟩ := hv δ hδ
  have hwu' : ∀ᶠ t : ℝ × ℝ in atBot ×ˢ atTop, ‖u t.1 - w t.1‖ ≤ δ :=
    tendsto_fst.eventually hwu
  have hyv' : ∀ᶠ t : ℝ × ℝ in atBot ×ˢ atTop, ‖v t.2 - y t.2‖ ≤ δ :=
    tendsto_snd.eventually hyv
  filter_upwards [hwu', hyv', h w y hw hy (ε / 2) (half_pos hε)] with t hwu hyv hlim
  have hW : ‖w t.1‖ ≤ U + 1 := calc
    ‖w t.1‖ = ‖w t.1 - u t.1 + u t.1‖ := by rw [sub_add_cancel]
    _ ≤ ‖w t.1 - u t.1‖ + ‖u t.1‖ := norm_add_le _ _
    _ ≤ 1 + U := add_le_add (by rw [norm_sub_rev]; exact hwu.trans hδ₁) (hU _)
    _ = U + 1 := add_comm _ _
  have hright : ‖⟪v t.2, B (u t.1 - w t.1)⟫_ℂ‖ ≤ V * (‖B‖ * δ) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul (hV _)
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hwu (norm_nonneg _)))
      (norm_nonneg _) hV₀)
  have hleft : ‖⟪v t.2 - y t.2, B (w t.1)⟫_ℂ‖ ≤ δ * (‖B‖ * (U + 1)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hyv
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hW (norm_nonneg _)))
      (norm_nonneg _) hδ.le)
  have hclose : ‖⟪v t.2, B (u t.1)⟫_ℂ - ⟪y t.2, B (w t.1)⟫_ℂ‖ ≤ ε / 2 := calc
    _ = ‖⟪v t.2, B (u t.1 - w t.1)⟫_ℂ + ⟪v t.2 - y t.2, B (w t.1)⟫_ℂ‖ := by
      simp only [map_sub, inner_sub_right, inner_sub_left]
      congr 1
      abel
    _ ≤ ‖⟪v t.2, B (u t.1 - w t.1)⟫_ℂ‖ + ‖⟪v t.2 - y t.2, B (w t.1)⟫_ℂ‖ :=
      norm_add_le _ _
    _ ≤ V * (‖B‖ * δ) + δ * (‖B‖ * (U + 1)) := add_le_add hright hleft
    _ = K * δ := by dsimp [K]; ring
    _ ≤ ε / 2 := hKδ
  calc
    ‖⟪v t.2, B (u t.1)⟫_ℂ‖ ≤
        ‖⟪v t.2, B (u t.1)⟫_ℂ - ⟪y t.2, B (w t.1)⟫_ℂ‖ + ‖⟪y t.2, B (w t.1)⟫_ℂ‖ := by
      simpa only [sub_add_cancel] using
        norm_add_le (⟪v t.2, B (u t.1)⟫_ℂ - ⟪y t.2, B (w t.1)⟫_ℂ)
          ⟪y t.2, B (w t.1)⟫_ℂ
    _ < ε := by linarith

end QG.Scalar.Scattering
