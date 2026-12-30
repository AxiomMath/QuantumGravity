import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeOscillation
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardDivisor

/-! One integration by parts against a nonvanishing normalized phase.
The tested forcing has one power of the carrier scale, while the
divisor supplies two. This costs no derivatives of the defect. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {q : Ξ → E} {l D : Ξ → ℝ} {b : ℝ} {n m : ℕ}
    {u v : Ξ → ℝ → ℂ}

private theorem time_step_price {t D A B M b C R : ℝ} (ht : 1 ≤ t)
    (hD : t^2 ≤ D) (hB : 0 ≤ B) (hM : 0 ≤ M) (hb : 0 < b)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hn : n ≤ m)
    (h : D * A ≤ B * (M * (t⁻¹)^m) * b + C * (t⁻¹)^n + t * (R * (t⁻¹)^n)) :
    A ≤ (B*M*b + C + R) * (t⁻¹)^(n+1) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hD₀ := (pow_pos ht₀ 2).trans_le hD
  have hi := inv_nonneg.mpr ht₀.le
  have hle := pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ ht) hn
  apply (mul_le_mul_iff_right₀ hD₀).mp
  calc
    D * A ≤ B * (M * (t⁻¹)^n) * b + C * (t⁻¹)^n + t * (R * (t⁻¹)^n) := by
      exact h.trans (by gcongr)
    _ ≤ t * (B * (M * (t⁻¹)^n) * b + C * (t⁻¹)^n) + t * (R * (t⁻¹)^n) :=
      add_le_add (le_mul_of_one_le_left (by positivity) ht) le_rfl
    _ = t^2 * ((B*M*b + C + R) * (t⁻¹)^(n+1)) := by
      rw [pow_succ t⁻¹ n]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)

theorem FlightFrameTimeRate.step_ne (hu : FlightFrameTimeRate K q l b n u)
    (hv : FlightFrameTimeRate K q l b n v) (hK : IsCompact K)
    (hq : ∀ x, q x ∈ K) (hb : 0 < b) (hl : ∀ x, 1 ≤ l x) (hD : ∀ x, (l x)^2 ≤ D x)
    {H : E × ℝ → ℝ} (hH : ∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ H p)
    (hne : ∀ p ∈ K ×ˢ Icc 0 b, H p ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (hn : n ≤ m)
    (hder : ∀ x, ∀ s ∈ Icc 0 b, ∃ e : ℂ, ‖e‖ ≤ M * ((l x)⁻¹)^m ∧
      HasDerivAt (u x) (Complex.I * ((D x * H (q x,s) : ℝ) : ℂ) * u x s +
        (l x : ℂ) * v x s + e) s) :
    FlightFrameTimeRate K q l b (n+1) u := by
  refine ⟨hu.1,?_⟩
  intro f hf hs
  obtain ⟨a,ha,has,hd,hds,B,hB,price⟩ := flight_frame_ward_divisor hK hf hs hH hne
  let d := fun p : E × ℝ => deriv (fun s => a (p.1,s)) p.2
  obtain ⟨C,hC,first⟩ := hu.2 d hd hds
  obtain ⟨R,hR,second⟩ := hv.2 a ha has
  refine ⟨B*M*b + C + R,by positivity,?_⟩
  intro x
  have hderA (s) (hs : s ∈ Icc 0 b) : DifferentiableAt ℝ (fun t => a (q x,t)) s :=
    ((ha (q x,s) ⟨hq x,hs⟩).differentiableAt (by simp)).comp s
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (q x) s).differentiableAt
  have hcont : ContinuousOn (deriv (fun s => a (q x,s))) (Icc 0 b) :=
    fun s hs => (((hd (q x,s) ⟨hq x,hs⟩).continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hphase : ContinuousOn (fun s => H (q x,s)) (Icc 0 b) :=
    fun s hs => (((hH (q x,s) ⟨hq x,hs⟩).continuousAt).comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hzero (s : ℝ) (hs : s ∉ Ioo 0 b) : a (q x,s) = 0 :=
    Function.notMem_support.mp (fun h => hs (has _ (hq x) (subset_tsupport _ h)))
  have hi := flight_frame_time_oscillation hb (zero_le_one.trans (hl x))
    ((sq_nonneg _).trans (hD x)) (hder x) hphase (hv.1 x) hderA hcont
    (hzero 0 (by simp)) (hzero b (by simp)) (B := B) (fun s hs => (price _ (hq x) s hs).1)
    (f := fun s => f (q x,s)) (fun s hs => (price _ (hq x) s hs).2)
  exact time_step_price (hl x) (hD x) hB hM hb hC hR hn (hi.trans
    (add_le_add (add_le_add le_rfl (first x))
      (mul_le_mul_of_nonneg_left (second x) (zero_le_one.trans (hl x)))))

theorem FlightFrameTimeRate.step (hu : FlightFrameTimeRate K q l b n u)
    (hv : FlightFrameTimeRate K q l b n v) (hK : IsCompact K)
    (hq : ∀ x, q x ∈ K) (hb : 0 < b) (hl : ∀ x, 1 ≤ l x) (hD : ∀ x, (l x)^2 ≤ D x)
    {H : E × ℝ → ℝ} (hH : ∀ p ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ H p)
    (hpos : ∀ p ∈ K ×ˢ Icc 0 b, 0 < H p)
    {M : ℝ} (hM : 0 ≤ M) (hn : n ≤ m)
    (hder : ∀ x, ∀ s ∈ Icc 0 b, ∃ e : ℂ, ‖e‖ ≤ M * ((l x)⁻¹)^m ∧
      HasDerivAt (u x) (Complex.I * ((D x * H (q x,s) : ℝ) : ℂ) * u x s +
        (l x : ℂ) * v x s + e) s) :
    FlightFrameTimeRate K q l b (n+1) u := by
  exact hu.step_ne hv hK hq hb hl hD hH (fun p hp => (hpos p hp).ne') hM hn hder

end QG.Scalar.Fields
