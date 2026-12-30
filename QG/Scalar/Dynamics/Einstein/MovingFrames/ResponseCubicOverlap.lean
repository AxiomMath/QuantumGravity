import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicScalar

/-! Cubic expansions for a moving unitary and its inverse after inserting a reference overlap. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- The overlap from the same unit reference column supplies both bounded
scalar curves, with polynomial coefficients and uniform cubic errors. -/
theorem ScaleCubic.overlap {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {U : ℕ → ℝ → Unitary H H} {o : H.E} (h : ScaleCubic E s U)
    (g : ScaleCubic E s (fun n t => (U n t).symm)) (ho : ‖o‖ = 1)
    (hc : ScaleColumn E s 1 (fun _ => o)) :
    let z := fun n t => ⟪U n t o, U n 0 o⟫_ℂ
    let A := fun n t => z n t • unitaryOp (U n t)
    let B := fun n t => conj (z n t) • unitaryOp (U n t).symm
    (∀ᶠ n in atTop, ResponseStrong (A n)) ∧ (∀ᶠ n in atTop, ResponseStrong (B n)) ∧
      (∀ {u}, ScaleColumn E s 1 u → ∃ d e, ScalePolynomial E s d ∧ ScalePolynomial E s e ∧
        ResponseCubic s (fun n t => A n t (u n)) d e) ∧
      (∀ {u}, ScaleColumn E s 1 u → ∃ d e, ScalePolynomial E s d ∧ ScalePolynomial E s e ∧
        ResponseCubic s (fun n t => B n t (u n)) d e) := by
  intro z A B
  have hUnit {u : ℕ → H.E} (hu : ScaleColumn E s 1 u) : ScalePolynomial E s u :=
    hu.polynomial (k := 0) (.of_forall fun _ => by simp only [Pi.one_apply, pow_zero, le_refl])
  have hObserve (n : ℕ) (x : H.E) : ‖⟪x, U n 0 o⟫_ℂ‖ ≤ ‖x‖ := by
    simpa only [LinearIsometryEquiv.norm_map, ho, mul_one] using norm_inner_le_norm x (U n 0 o)
  have hz (n : ℕ) (t : ℝ) : ‖z n t‖ ≤ 1 :=
    (hObserve n (U n t o)).trans_eq (by rw [LinearIsometryEquiv.norm_map, ho])
  obtain ⟨d, e, _, hd, he, hReference⟩ := h.expand (hUnit hc)
  let p (n : ℕ) := ⟪d n, U n 0 o⟫_ℂ
  let q (n : ℕ) := ⟪e n, U n 0 o⟫_ℂ
  have hPrice {x : ℕ → H.E} (hx : ScalePolynomial E s x) :
      ∃ k : ℕ, ∀ᶠ n in atTop, ‖⟪x n, U n 0 o⟫_ℂ‖ ≤ (s.L n)^k := by
    obtain ⟨k, hk⟩ := hx.norm
    exact ⟨k, hk.mono fun n hn => (hObserve n (x n)).trans hn⟩
  have hZ : ResponseCubic s z p q := by
    obtain ⟨k, hk⟩ := hReference
    refine ⟨k, ?_⟩
    filter_upwards [hk] with n hn t ht
    have heq : ⟪U n t o - U n 0 o - t • d n - (t^2/2 : ℝ) • e n, U n 0 o⟫_ℂ =
        z n t - z n 0 - t • p n - (t^2/2 : ℝ) • q n := by
      simp only [z, p, q, inner_sub_left, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal,
        smul_eq_mul]
    rw [← heq]
    exact (hObserve n _).trans (hn t ht)
  have hConj : ResponseCubic s (fun n t => conj (z n t))
      (fun n => conj (p n)) (fun n => conj (q n)) := by
    obtain ⟨k, hk⟩ := hZ
    refine ⟨k, ?_⟩
    filter_upwards [hk] with n hn t ht
    have hBound : ‖conj (z n t - z n 0 - t • p n - (t^2/2 : ℝ) • q n)‖ ≤ (s.L n)^k * |t|^3 := by
      simpa only [Complex.norm_conj] using hn t ht
    simpa only [map_sub, Complex.real_smul, map_mul, Complex.conj_ofReal] using hBound
  have hStrongZ : ∀ᶠ n in atTop, Tendsto (z n) (𝓝[≠] (0 : ℝ)) (𝓝 (z n 0)) := by
    filter_upwards [h.strong] with n hn
    have hFixed := hn (F := fun _ => o) (v := o) tendsto_const_nhds
    exact hFixed.inner tendsto_const_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hStrongZ, h.strong] with n hZ hU
    intro F x hF
    exact hZ.smul (hU hF)
  · filter_upwards [hStrongZ, g.strong] with n hZ hU
    intro F x hF
    exact ((Complex.continuous_conj.tendsto (z n 0)).comp hZ).smul (hU hF)
  · intro u hu
    obtain ⟨x, y, h₀, h₁, h₂, hExpansion⟩ := h.expand (hUnit hu)
    exact hZ.smul hExpansion hz (hPrice hd) (hPrice he) h₀ h₁ h₂
  · intro u hu
    obtain ⟨x, y, h₀, h₁, h₂, hExpansion⟩ := g.expand (hUnit hu)
    have hp : ∃ k : ℕ, ∀ᶠ n in atTop, ‖conj (p n)‖ ≤ (s.L n)^k := by
      simpa only [Complex.norm_conj] using hPrice hd
    have hq : ∃ k : ℕ, ∀ᶠ n in atTop, ‖conj (q n)‖ ≤ (s.L n)^k := by
      simpa only [Complex.norm_conj] using hPrice he
    exact hConj.smul hExpansion (fun n t => by simpa only [Complex.norm_conj] using hz n t)
      hp hq h₀ h₁ h₂

end QG.Scalar.Fields
