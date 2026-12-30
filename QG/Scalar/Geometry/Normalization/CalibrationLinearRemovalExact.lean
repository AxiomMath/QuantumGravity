import QG.Boson.Removal.Realizes

/-! The exact one-mode cost for the ordinary linear Stone generator. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace QG.Boson.Removal
open ScalarModel

open private dm_zero_probability modeProd_zero cost_zero one_mode_pair one_mode_norm_sq
  weightedMode from QG.Boson.Removal.Linear

/-- Polynomial ultraviolet cost and the inverse square-root infrared cost
of one creation or annihilation kernel. -/
def linearRemovalWeight (m : ℕ) (k : Space3) : ℝ :=
  (1 + ‖k‖)^m * removalWeight k

private theorem weightedMode_exact (m : ℕ) (a : Amp) :
    weightedMode m a = modeProd (d := 1) (weightAmp (linearRemovalWeight m) a) := by
  funext x
  simp [weightedMode, modeProd, cost, weightAmp, linearRemovalWeight, mul_comm]

/-- The linear symbols have the exact one-mode removal cost on both kernels. -/
theorem linear_symbols_exact (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Amp, Amplitude a → Amplitude (weightAmp (linearRemovalWeight m) a) →
      ∃ (K10 : Modes 1 × Modes 0 → ℂ) (K01 : Modes 0 × Modes 1 → ℂ),
        (MemLp K10 2 ((dm 1).prod (dm 0)) ∧
          MemLp (costly m K10) 2 ((dm 1).prod (dm 0)) ∧
          (∫ p, ‖costly m K10 p‖ ^ 2 ∂(dm 1).prod (dm 0)) ≤
            C * normAmp (weightAmp (linearRemovalWeight m) a) ^ 2) ∧
        (MemLp K01 2 ((dm 0).prod (dm 1)) ∧
          MemLp (costly m K01) 2 ((dm 0).prod (dm 1)) ∧
          (∫ p, ‖costly m K01 p‖ ^ 2 ∂(dm 0).prod (dm 1)) ≤
            C * normAmp (weightAmp (linearRemovalWeight m) a) ^ 2) ∧
        ∀ f g : Amp, Amplitude f → Amplitude g →
          symbol K10 f g = pairAmp f a ∧ symbol K01 f g = pairAmp a g := by
  let _ := dm_zero_probability
  refine ⟨1, one_pos, ?_⟩
  intro a ha hw
  let K10 (p : Modes 1 × Modes 0) : ℂ := modeProd a p.1
  let K01 (p : Modes 0 × Modes 1) : ℂ := conj (modeProd a p.2)
  have hfst : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
      ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
      ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
  have hw10 : costly m K10 = weightedMode m a ∘ Prod.fst := by
    funext p
    simp [costly, K10, weightedMode]
  have hw01 : costly m K01 = (fun x => conj (weightedMode m a x)) ∘ Prod.snd := by
    funext p
    simp [costly, K01, weightedMode]
  have hExact := weightedMode_exact m a
  have hLp : MemLp (weightedMode m a) 2 (dm 1) := hExact ▸ modeProd_memLp hw
  have hnorm : (∫ p, ‖weightedMode m a p‖ ^ 2 ∂dm 1) =
      normAmp (weightAmp (linearRemovalWeight m) a) ^ 2 := by
    rw [hExact, one_mode_norm_sq hw]
  refine ⟨K10, K01, ⟨(modeProd_memLp ha).comp_measurePreserving hfst, ?_, ?_⟩,
    ⟨(modeProd_memLp ha).star.comp_measurePreserving hsnd, ?_, ?_⟩, ?_⟩
  · rw [hw10]
    exact hLp.comp_measurePreserving hfst
  · simp only [hw10, Function.comp_apply]
    rw [integral_fun_fst (fun x => ‖weightedMode m a x‖ ^ 2), measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    rw [hnorm, one_mul]
  · rw [hw01]
    exact hLp.star.comp_measurePreserving hsnd
  · simp only [hw01, Function.comp_apply, Complex.norm_conj]
    rw [integral_fun_snd (fun x => ‖weightedMode m a x‖ ^ 2), measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    rw [hnorm, one_mul]
  · intro f g hf hg
    constructor
    · calc
        symbol K10 f g =
            ∫ p : Modes 1 × Modes 0, conj (modeProd f p.1) * modeProd a p.1
              ∂(dm 1).prod (dm 0) := by
          simp [symbol, K10, mul_comm]
        _ = _ := by
          rw [integral_fun_fst (fun x : Modes 1 => conj (modeProd f x) * modeProd a x),
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact one_mode_pair hf ha
    · calc
        symbol K01 f g =
            ∫ p : Modes 0 × Modes 1, conj (modeProd a p.2) * modeProd g p.2
              ∂(dm 0).prod (dm 1) := by
          simp [symbol, K01]
        _ = _ := by
          rw [integral_fun_snd (fun x : Modes 1 => conj (modeProd a x) * modeProd g x),
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact one_mode_pair ha hg

end QG.Boson.Removal
