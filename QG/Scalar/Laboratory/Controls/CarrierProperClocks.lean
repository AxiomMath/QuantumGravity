import QG.Canonical.Carrier
import QG.Scalar.Laboratory.Controls.ProperClock

/-! Proper-time clocks on the two physical histories of a carrier trial. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Canonical.AppliedStress

private theorem properClock_of_scaledSlab {c : Constants} (R : Smoothing)
    {z : Development} {a e d b S C ε : ℝ} {I : Set ℝ}
    (hd : 0 < d) (hlen : d ≤ e - a)
    (hdates : MapsTo (fun u : ℝ => b⁻¹ * u) (Icc a e) I)
    (hslab : Canonical.Lab.GlobalSlab c z I S C ε) (hε : ε ≤ 3/4)
    (hcont : ContinuousOn (fun p : Four => z.1 p 0 0) {p | p.1 ∈ I}) :
    ∀ p : Four, p.1 ∈ Icc a e →
      Nonempty (Clock R (Icc a e) d (fun q => z.1 (b⁻¹ • q)) p) := by
  intro p hp
  have hmaps : MapsTo (fun u : ℝ => b⁻¹ • (u, p.2)) (Icc a e) {p : Four | p.1 ∈ I} :=
    fun u hu => hdates hu
  apply properClock_on_closedHistory R hd hlen hp
  · exact hcont.comp (by fun_prop) hmaps
  · intro u hu
    obtain ⟨_, _, _, _, _, _, hmetric, _⟩ := hslab _ (hmaps hu)
    exact (hmetric 0 0).1.trans hε

/-- The actual signed first flight gives a clock on the entire original
closed first history, including the marked opening date. -/
theorem carrier_first_proper_clocks {c : Constants} (R : Smoothing)
    {S t C ε : ℝ} {n : ℕ} {Z : Development} {P : Four}
    (hS : 0 < S) (hn : 0 < n) (hstart : cell S n ≤ t + S) (hstop : t ≤ 3*S)
    (hε : ε ≤ 3/4)
    (hslab : Canonical.Lab.GlobalSlab c Z (Icc (-2) 5) S C ε)
    (hflight : Canonical.Lab.Flight c Z (Icc (-2) 5) P) :
    let b := S*c.length
    let d := cell S n*c.length
    ∀ p : Four, p.1 ∈ Icc (-b) (t*c.length) →
      Nonempty (Clock R (Icc (-b) (t*c.length)) d (fun q => Z.1 (b⁻¹ • q)) p) := by
  dsimp only
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hb : 0 < S*c.length := mul_pos hS hl
  have hd : 0 < cell S n*c.length := by
    unfold cell link
    positivity
  have hlen : cell S n*c.length ≤ t*c.length - -(S*c.length) := by
    convert mul_le_mul_of_nonneg_right hstart hl.le using 1
    ring
  refine properClock_of_scaledSlab R hd hlen ?_ hslab hε ?_
  · intro r hr
    change -2 ≤ (S*c.length)⁻¹*r ∧ (S*c.length)⁻¹*r ≤ 5
    rw [inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hb).2 (by linarith [hr.1]),
      (div_le_iff₀ hb).2 (hr.2.trans (by nlinarith [mul_le_mul_of_nonneg_right hstop hl.le]))⟩
  · intro p hp
    exact (hflight.metric p hp 0 0 0).continuousAt.continuousWithinAt

/-- The carrier and restarted metrics supply their own clock at every mark
of the original closed histories. The same smoothing and cell width apply
to both, including the common opening. -/
theorem carrier_proper_clocks {c : Constants} (R : Smoothing)
    {S t C Q δ : ℝ} {n : ℕ} {u v : CarrierData} {Z Z' : ℝ → Development}
    (hS : 0 < S) (hn : 0 < n) (hstart : cell S n ≤ t + S) (hstop : t ≤ 3*S)
    (hε : S ^ (-1 + δ) ≤ 3/4)
    (h : Canonical.CarrierEstimates c S Q C δ (t/S) u v Z Z')
    (hBefore : ∀ θ, ContinuousOn (fun p : Four => (Z θ).1 p 0 0)
      {p | p.1 ∈ Icc (-2 : ℝ) 5})
    (hAfter : ∀ θ, ContinuousOn (fun p : Four => (Z' θ).1 p 0 0)
      {p | p.1 ∈ Icc (t/S) 5}) :
    let b := S*c.length
    let d := cell S n*c.length
    ∀ θ,
      (∀ p : Four, p.1 ∈ Icc (-b) (t*c.length) →
        Nonempty (Clock R (Icc (-b) (t*c.length)) d
          (fun q => (Z θ).1 (b⁻¹ • q)) p)) ∧
      (∀ p : Four, p.1 ∈ Icc (t*c.length) (4*b) →
        Nonempty (Clock R (Icc (t*c.length) (4*b)) d
          (fun q => (Z' θ).1 (b⁻¹ • q)) p)) := by
  dsimp only
  intro θ
  have hl : 0 < c.length := Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)
  have hb : 0 < S*c.length := mul_pos hS hl
  have hd : 0 < cell S n*c.length := by
    unfold cell link
    positivity
  have hdS : cell S n ≤ S := by
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlink : link S n ≤ S := div_le_self hS.le hnR
    unfold cell
    linarith
  have hlen₁ : cell S n*c.length ≤ t*c.length - -(S*c.length) := by
    convert mul_le_mul_of_nonneg_right hstart hl.le using 1; ring
  have hlen₂ : cell S n*c.length ≤ 4*(S*c.length) - t*c.length := by
    have hd₄ : cell S n ≤ 4*S-t := by linarith
    convert mul_le_mul_of_nonneg_right hd₄ hl.le using 1; ring
  have hSlabs := h.2.2
  obtain ⟨A, A', _, _, _, history⟩ := hSlabs
  obtain ⟨before, _, after, _, _⟩ := history θ
  constructor
  · refine properClock_of_scaledSlab R hd hlen₁ ?_ before hε (hBefore θ)
    intro r hr
    have hLo := hr.1
    have hHi := hr.2
    change -2 ≤ (S*c.length)⁻¹*r ∧ (S*c.length)⁻¹*r ≤ 5
    rw [inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hb).2 (by linarith),
      (div_le_iff₀ hb).2 (hHi.trans (by nlinarith [mul_le_mul_of_nonneg_right hstop hl.le]))⟩
  · refine properClock_of_scaledSlab R hd hlen₂ ?_ after hε (hAfter θ)
    intro r hr
    change t/S ≤ (S*c.length)⁻¹*r ∧ (S*c.length)⁻¹*r ≤ 5
    rw [inv_mul_eq_div]
    have hscale : t/S*(S*c.length) = t*c.length := by field_simp
    exact ⟨(le_div_iff₀ hb).2 (hscale ▸ hr.1), (div_le_iff₀ hb).2 (by linarith [hr.2])⟩

end QG.Scalar.Laboratory
