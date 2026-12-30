import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Spectral.Core

/-! Rapid norm errors between polynomially bounded columns on fixed energy graphs. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_lower)

set_option autoImplicit false

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {v u : ℕ → H.E} {a : ℕ → ℝ}

/-- Rapid norm agreement gives rapid agreement in every fixed energy graph. -/
theorem ScaleColumn.rapid_sub (hE : E.nonnegative) (hu : ScaleColumn E s a u)
    (ha : ∀ᶠ n in atTop, 1 ≤ a n ∧ a n ≤ (s.L n)^2)
    (hv : ∀ j : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop, E.graphBound j (v n) ((s.L n)^k))
    (h : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - u n‖ ≤ (s.L n)^(-p))
    (j : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop, E.graphBound j (v n - u n) ((s.L n)^(-p)) := by
  let m := 2*j
  obtain ⟨k, hvTop⟩ := hv m
  obtain ⟨C, hC, huTop⟩ := hu.2 m 1 one_pos
  let d := max k (m+3) + 1
  filter_upwards [s.range, ha, hvTop, huTop, s.large.eventually_ge_atTop (1+C),
    h (2*p+(d : ℝ)) (by positivity)] with n hr haN hvN huN hLarge hSmall
  let l := s.L n
  have hl : 1 ≤ l := hr.1.trans hr.2
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨x, hx, hxNorm⟩ := hvN
  obtain ⟨y, hy, hyNorm⟩ := huN m le_rfl
  have hY : ‖y‖ ≤ C*l^(m+3) := by
    calc
      _ ≤ (s.R n)^m * (C*l * a n) := by simpa only [Real.rpow_one, l] using hyNorm
      _ ≤ l^m * (C*l * l^2) :=
        mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hr.1) hr.2 m)
          (mul_le_mul_of_nonneg_left haN.2 (mul_nonneg hC hl₀.le))
          (mul_nonneg (mul_nonneg hC hl₀.le) (zero_le_one.trans haN.1)) (pow_nonneg hl₀.le _)
      _ = _ := by rw [pow_add]; ring
  have hHigh : ‖x-y‖ ≤ l^d := calc
    _ ≤ l^k + C*l^(m+3) := (norm_sub_le _ _).trans (add_le_add hxNorm hY)
    _ ≤ l^(max k (m+3)) + C*l^(max k (m+3)) :=
      add_le_add (pow_le_pow_right₀ hl (le_max_left _ _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (le_max_right _ _)) hC)
    _ = (1+C)*l^(max k (m+3)) := by ring
    _ ≤ l*l^(max k (m+3)) := mul_le_mul_of_nonneg_right hLarge (pow_nonneg hl₀.le _)
    _ = _ := by
      change l*l^(max k (m+3)) = l^(max k (m+3)+1)
      rw [pow_succ, mul_comm]
  have hZero : Graph (E.power 0) (v n - u n) (v n - u n) :=
    (powerZero E _ _).mpr rfl
  obtain ⟨z, hz, hzNorm⟩ := powerMidpoint hE (Nat.cast_nonneg m) hZero (graphSub hx hy)
  rw [show (0+(m : ℝ))/2 = (j : ℝ) by dsimp only [m]; push_cast; ring] at hz
  refine ⟨z, hz, (sq_le_sq₀ (norm_nonneg z) (Real.rpow_nonneg hl₀.le _)).mp ?_⟩
  calc
    ‖z‖^2 ≤ ‖v n - u n‖ * ‖x-y‖ := hzNorm
    _ ≤ l^(-(2*p+(d : ℝ))) * l^d :=
      mul_le_mul hSmall hHigh (norm_nonneg _) (Real.rpow_nonneg hl₀.le _)
    _ = (l^(-p))^2 := by
      rw [← Real.rpow_natCast l d, ← Real.rpow_add hl₀, ← Real.rpow_mul_natCast hl₀.le]
      congr 1
      push_cast
      ring

/-- A polynomially bounded column inherits the prices of a rapidly close column. -/
theorem ScaleColumn.of_rapid (hE : E.nonnegative) (hu : ScaleColumn E s a u)
    (ha : ∀ᶠ n in atTop, 1 ≤ a n ∧ a n ≤ (s.L n)^2)
    (hv : ∀ j : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop, E.graphBound j (v n) ((s.L n)^k))
    (h : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - u n‖ ≤ (s.L n)^(-p)) :
    ScaleColumn E s a v := by
  have hd : ScaleColumn E s 1 (fun n => v n - u n) := by
    refine ⟨Eventually.of_forall (fun _ => zero_le_one), fun m ε hε => ⟨1, zero_le_one, ?_⟩⟩
    filter_upwards [ScaleColumn.rapid_sub hE hu ha hv h m one_pos, s.range] with n hn hr j hj
    have hl := hr.1.trans hr.2
    apply bound_enlarge (bound_lower hE hj hn)
    simp only [Pi.one_apply, one_mul, mul_one]
    exact (Real.rpow_le_one_of_one_le_of_nonpos hl (by norm_num)).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr.1) (Real.one_le_rpow hl hε.le))
  have ha' : (1 : ℕ → ℝ) ≤ᶠ[atTop] a := ha.mono fun _ hn => hn.1
  simpa only [sub_add_cancel] using (hd.mono ha').add hu

end QG.Scalar.Fields
