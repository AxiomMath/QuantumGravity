import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Dirichlet.VariationForcing

/-! Local bounds for affine variations on a common enlarged time interval. -/

noncomputable section
open Set

namespace QG.Scalar.Geometry
open QG.ScalarModel Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

namespace EinsteinFlow

variable {c : Constants} (F : EinsteinFlow c)

/-- The same trajectory solves on any radius larger than its uniform order-six bound. -/
theorem solves_of_growth_bound {r δ : ℝ} {y : Amp} (hy : SmoothEnergy y)
    (hsize : xNorm 6 y ≤ δ) (hδ : δ ∈ Ioc 0 (2 * F.size)) (hr : F.growth * δ < r) :
    solves r F.gradient.grad y (F.flow y) (4 * F.time / δ) := by
  obtain ⟨hf, hb⟩ := F.solved y hy δ hsize hδ
  refine ⟨hf.1, fun t ht => ?_⟩
  have h := hf.2 t ht
  exact ⟨⟨h.1.1, ((lower_X (by decide : 2 ≤ 6) (h.2.1 6)).2.trans
    (hb t (abs_le.mpr ht))).trans_lt hr⟩, h.2⟩

/-- A common small affine variation has uniform flow bounds at every
weighted energy order. The difference quotient has the preliminary bound
given by dividing the diameter estimate by the variation parameter. -/
theorem affine_family {r : ℝ} (hr : 0 < r) :
    ∃ d > 0, d ≤ F.size ∧ ∀ {δ : ℝ} {x w : Amp}, δ ∈ Ioc 0 d →
      SmoothEnergy x → xNorm 6 x ≤ δ → SmoothEnergy w →
      ∃ ρ > 0, ∃ T > F.time / δ, ∃ L : ℕ → ℝ,
        (∀ h : ℝ, |h| ≤ ρ →
          solves r F.gradient.grad (x + h • w) (F.flow (x + h • w)) T) ∧
        (∀ h : ℝ, |h| ≤ ρ → ∀ t, |t| ≤ T → ∀ m, xNorm m (F.flow (x + h • w) t) ≤ L m) ∧
        (∀ m : ℕ, ∃ D > 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ ρ → ∀ t, |t| ≤ T →
          xNorm m (variationQuotient h (F.flow (x + h • w) t)
            (F.flow (x + (0 : ℝ) • w) t)) ≤ D / |h|) := by
  have hgrow : 0 < F.growth := zero_lt_one.trans_le (F.bound_ge_one.trans F.sizes.2.2.1)
  let d := min F.size (r / (4 * F.growth))
  have hd : 0 < d := lt_min F.sizes.1 (div_pos hr (mul_pos (by norm_num) hgrow))
  refine ⟨d, hd, min_le_left _ _, ?_⟩
  intro δ x w hδ hx hsize hw
  have hδ₀ := hδ.1
  have hδ₂ : 2 * δ ∈ Ioc 0 (2 * F.size) :=
    ⟨by positivity, mul_le_mul_of_nonneg_left (hδ.2.trans (min_le_left ..)) (by norm_num)⟩
  have hsmall : F.growth * (2 * δ) < r := by
    have hcap : δ ≤ r / (4 * F.growth) := hδ.2.trans (min_le_right ..)
    have hprod := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hgrow)).mp hcap
    linarith
  let ρ := δ / (1 + xNorm 6 w)
  let T := 4 * F.time / (2 * δ)
  let L₀ (m : ℕ) := xNorm m x + ρ * xNorm m w
  have hden : 0 < 1 + xNorm 6 w := by linarith [xNorm_nonneg 6 w]
  have hρ : 0 < ρ := div_pos hδ₀ hden
  have hT : F.time / δ < T := by
    have hp : 0 < F.time / δ := div_pos F.sizes.2.1 hδ₀
    have he : T = 2 * (F.time / δ) := by
      dsimp only [T]
      field_simp
      ring
    rw [he]
    linarith
  have hρw : ρ * xNorm 6 w ≤ δ := by
    calc
      _ ≤ ρ * (1 + xNorm 6 w) := mul_le_mul_of_nonneg_left (by linarith) hρ.le
      _ = δ := div_mul_cancel₀ _ hden.ne'
  have hxS (h : ℝ) : SmoothEnergy (x + h • w) := fun m => x_add (hx m) (x_smul h (hw m))
  have hxL (h : ℝ) (hh : |h| ≤ ρ) (m : ℕ) : xNorm m (x + h • w) ≤ L₀ m := by
    calc
      _ ≤ xNorm m x + xNorm m (h • w) := xNorm_add_le (hx m) (x_smul h (hw m))
      _ = xNorm m x + |h| * xNorm m w := by rw [xNorm_smul h (hw m)]
      _ ≤ L₀ m := add_le_add le_rfl (mul_le_mul_of_nonneg_right hh (xNorm_nonneg m w))
  have hxsmall (h : ℝ) (hh : |h| ≤ ρ) : xNorm 6 (x + h • w) ≤ 2 * δ := by
    have hb := hxL h hh 6
    dsimp only [L₀] at hb
    linarith
  obtain ⟨L, hL⟩ := F.uniform (2 * δ) hδ₂ L₀
  have hsol (h : ℝ) (hh : |h| ≤ ρ) :
      solves r F.gradient.grad (x + h • w) (F.flow (x + h • w)) T :=
    F.solves_of_growth_bound (hxS h) (hxsmall h hh) hδ₂ hsmall
  have hflow (h : ℝ) (hh : |h| ≤ ρ) (t : ℝ) (ht : |t| ≤ T) (m : ℕ) :
      xNorm m (F.flow (x + h • w) t) ≤ L m :=
    hL (x + h • w) (hxS h) (hxsmall h hh) (hxL h hh) t ht m
  refine ⟨ρ, hρ, T, hT, L, hsol, hflow, fun m => ?_⟩
  let D := 2 * max 0 (L m) + 1
  have hD : 0 < D := by dsimp only [D]; linarith [le_max_left (0 : ℝ) (L m)]
  refine ⟨D, hD, fun h _ hh t ht => ?_⟩
  have hzero : |(0 : ℝ)| ≤ ρ := by simpa only [abs_zero] using hρ.le
  have hu := ((hsol h hh).2 t (abs_le.mp ht)).2.1 m
  have hy := ((hsol 0 hzero).2 t (abs_le.mp ht)).2.1 m
  rw [variationQuotient, xNorm_smul _ (x_sub hu hy), abs_inv, div_eq_mul_inv, mul_comm D]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg h))
  have hb := (xNorm_sub_le_add hu hy).trans (add_le_add (hflow h hh t ht m) (hflow 0 hzero t ht m))
  dsimp only [D]
  linarith [le_max_right (0 : ℝ) (L m)]

end EinsteinFlow
end QG.Scalar.Geometry
