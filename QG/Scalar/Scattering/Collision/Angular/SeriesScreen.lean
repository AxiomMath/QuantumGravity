import QG.Scalar.Scattering.Collision.Angular.Series
import QG.Boson.Sectors

/-! Both tensor screen conditions are preserved by angular powers and the series. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

def AngularScreens (B : AngularKernel) : Prop :=
  ∀ v u i j, Screen v.val (Sum.elim (fun a => B v u a j) 0) ∧
    Screen u.val (Sum.elim (B v u i) 0)

private theorem screen_tensor_smul {k : Space3} {f : Hel → ℂ} (z : ℂ)
    (hf : Screen k (Sum.elim f 0)) : Screen k (Sum.elim (fun a => z * f a) 0) := by
  convert Boson.screen_smul z hf using 1
  funext a
  cases a <;> simp [Pi.smul_apply, smul_eq_mul]

private theorem screen_tensor_sum {k : Space3} (F : Hel → Hel → ℂ)
    (hF : ∀ a, Screen k (Sum.elim (F a) 0)) :
    Screen k (Sum.elim (fun b => ∑ a, F a b) 0) := by
  let G (a : Hel) : Fibre := Sum.elim (F a) 0
  have hsum : Screen k (∑ a, G a) :=
    Finset.sum_induction G (Screen k) (fun _ _ => Boson.screen_add) (Boson.screen_zero _)
      (fun a _ => hF a)
  have he : (∑ a, G a) = Sum.elim (fun b => ∑ a, F a b) 0 := by
    funext b
    cases b <;> simp [G, Finset.sum_apply]
  rwa [he] at hsum

private theorem screen_tensor_integral {k : Space3} {F : Angle → Hel → ℂ}
    (hint : ∀ a, Integrable (fun w => F w a) phaseTwo)
    (hF : ∀ w, Screen k (Sum.elim (F w) 0)) :
    Screen k (Sum.elim (fun a => ∫ w, F w a ∂phaseTwo) 0) := by
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · exact integral_congr_ae (Eventually.of_forall fun w => (hF w).1 i j)
  · change (∑ i : Axis, ∫ w, F w (i, i) ∂phaseTwo) = 0
    rw [← integral_finsetSum _ (fun i _ => hint (i, i))]
    calc
      _ = ∫ _w : Angle, (0 : ℂ) ∂phaseTwo :=
        integral_congr_ae (Eventually.of_forall fun w => (hF w).2.1)
      _ = 0 := by simp
  · change (∑ i : Axis, (k i : ℂ) * ∫ w, F w (i, j) ∂phaseTwo) = 0
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun i _ => (hint (i, j)).const_mul (k i : ℂ))]
    calc
      _ = ∫ _w : Angle, (0 : ℂ) ∂phaseTwo :=
        integral_congr_ae (Eventually.of_forall fun w => (hF w).2.2 j)
      _ = 0 := by simp

theorem screen_angularPower {B : AngularKernel} (hB : AngularScreens B)
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∃ C : ℝ, ∀ v u i j, ‖B v u i j‖ ≤ C) (n : ℕ) :
    AngularScreens (angularPower B n) := by
  obtain ⟨C, hC⟩ := hb
  induction n with
  | zero => exact hB
  | succ n ih =>
    intro v u i j
    constructor
    · apply screen_tensor_integral (fun a => integrable_angularPower_mul hmeas hC n v u a j)
      intro w
      apply screen_tensor_sum
      intro a
      simpa only [mul_comm (angularPower B n w u a j)] using
        screen_tensor_smul (angularPower B n w u a j) (hB v w i a).1
    · apply screen_tensor_integral (fun a => integrable_angularPower_mul hmeas hC n v u i a)
      intro w
      apply screen_tensor_sum
      intro a
      exact screen_tensor_smul (B v w i a) (ih w u a j).2

private theorem screen_tensor_tsum {k : Space3} {F : ℕ → Hel → ℂ}
    (hsum : ∀ a, Summable (fun n => F n a))
    (hF : ∀ n, Screen k (Sum.elim (F n) 0)) :
    Screen k (Sum.elim (fun a => ∑' n, F n a) 0) := by
  refine ⟨fun i j => ?_, ?_, fun j => ?_⟩
  · exact tsum_congr (fun n => (hF n).1 i j)
  · change (∑ i : Axis, ∑' n, F n (i, i)) = 0
    rw [← Summable.tsum_finsetSum (fun i _ => hsum (i, i))]
    exact (tsum_congr (fun n => (hF n).2.1)).trans tsum_zero
  · change (∑ i : Axis, (k i : ℂ) * ∑' n, F n (i, j)) = 0
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun i _ => (hsum (i, j)).mul_left (k i : ℂ))]
    exact (tsum_congr (fun n => (hF n).2.2 j)).trans tsum_zero

theorem screen_angularSeries {B : AngularKernel} (hB : AngularScreens B)
    (hmeas : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∃ C : ℝ, ∀ v u i j, ‖B v u i j‖ ≤ C) : AngularScreens (angularSeries B) := by
  have hpower := screen_angularPower hB hmeas hb
  intro v u i j
  let d (n : ℕ) : ℂ := Complex.I ^ (n + 1) / (n + 1).factorial
  have hd (n : ℕ) (z : ℂ) :
      d n * z = Complex.I ^ (n + 1) * z / (n + 1).factorial := by
    dsimp only [d]
    ring
  constructor
  · apply screen_tensor_tsum (fun a => (summable_norm_angularSeries hb v u a j).of_norm)
    intro n
    simpa only [← hd] using screen_tensor_smul (d n) (hpower n v u i j).1
  · apply screen_tensor_tsum (fun a => (summable_norm_angularSeries hb v u i a).of_norm)
    intro n
    simpa only [← hd] using screen_tensor_smul (d n) (hpower n v u i j).2

end QG.Scalar.Scattering
