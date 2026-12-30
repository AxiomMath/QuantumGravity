import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

/-! Lift uniform strong convergence through an unchanged second factor. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Witness Recognition
open private splitLeft_strong from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedWeylDensity

set_option autoImplicit false

theorem flight_uniform_idle {H K Y : Hilbert} (J : Split H K Y)
    {α : ℝ → Type*} (A B : ∀ l, α l → Op H) {M : ℝ}
    (hb : ∀ l i, ‖A l i - B l i‖ ≤ M)
    (h : ∀ v, ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l, ‖A l i v - B l i v‖ ≤ ε) :
    ∀ v, ∀ ε > (0:ℝ), ∀ᶠ l in atTop, ∀ i : α l,
      ‖J.left.pull (A l i) v - J.left.pull (B l i) v‖ ≤ ε := by
  classical
  intro v ε hε
  by_contra hUniform
  have hBad (n : ℕ) : ∃ (l : ℝ) (_ : (n:ℝ) ≤ l) (i : α l),
      ε < ‖J.left.pull (A l i) v - J.left.pull (B l i) v‖ := by
    obtain ⟨l,hl,hi⟩ := frequently_atTop.mp (not_eventually.mp hUniform) (n:ℝ)
    push Not at hi
    exact ⟨l,hl,hi⟩
  choose l hl i hfail using hBad
  have hScale : Tendsto l atTop atTop := tendsto_atTop_mono hl tendsto_natCast_atTop_atTop
  let D := fun n => A (l n) (i n) - B (l n) (i n)
  have h₀ (u : H.E) : Tendsto (fun n => D n u) atTop (𝓝 ((0 : Op H) u)) := by
    apply Metric.tendsto_nhds.mpr
    intro d hd
    filter_upwards [hScale.eventually (h u _ (half_pos hd))] with n hn
    change dist (D n u) 0 < d
    rw [dist_zero_right]
    exact (hn (i n)).trans_lt (half_lt_self hd)
  have h₁ := splitLeft_strong J (A := D) (T := 0) (fun n => hb _ (i n)) h₀ v
  rw [map_zero] at h₁
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp h₁ ε hε).exists
  dsimp only [D] at hn
  rw [map_sub,sub_apply,zero_apply,dist_zero_right] at hn
  exact (hfail n).not_ge hn.le

end QG.Scalar.Fields
