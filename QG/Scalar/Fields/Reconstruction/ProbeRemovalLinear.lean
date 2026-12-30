import QG.Boson.Removal.Realizes

/-! Linear removal at the infrared power of the canonical probe. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private dm_zero_probability modeProd_zero cost_zero one_mode_pair one_mode_norm_sq
  weightedMode from QG.Boson.Removal.Linear

/-- The exact one-leg removal weight with an ordinary polynomial factor. -/
def probeRemovalWeight (m : ℕ) (k : Space3) : ℝ :=
  (1 + ‖k‖)^m * removalWeight k

private theorem probeRemovalMode (m : ℕ) (a : Amp) :
    weightedMode m a = modeProd (weightAmp (probeRemovalWeight m) a) := by
  funext x
  simp only [weightedMode, modeProd, Fin.prod_univ_one, weightAmp, Pi.smul_apply, smul_eq_mul,
    cost, probeRemovalWeight]
  ring

private theorem probeRemovalLinearSymbols (m : ℕ) (a : Amp) (ha : Amplitude a)
    (hw : Amplitude (weightAmp (probeRemovalWeight m) a)) :
    ∃ (K10 : Modes 1 × Modes 0 → ℂ) (K01 : Modes 0 × Modes 1 → ℂ),
      (MemLp K10 2 ((dm 1).prod (dm 0)) ∧
        MemLp (costly m K10) 2 ((dm 1).prod (dm 0)) ∧
        (∫ p, ‖costly m K10 p‖ ^ 2 ∂(dm 1).prod (dm 0)) =
          normAmp (weightAmp (probeRemovalWeight m) a) ^ 2) ∧
      (MemLp K01 2 ((dm 0).prod (dm 1)) ∧
        MemLp (costly m K01) 2 ((dm 0).prod (dm 1)) ∧
        (∫ p, ‖costly m K01 p‖ ^ 2 ∂(dm 0).prod (dm 1)) =
          normAmp (weightAmp (probeRemovalWeight m) a) ^ 2) ∧
      ∀ f g : Amp, Amplitude f → Amplitude g →
        symbol K10 f g = pairAmp f a ∧ symbol K01 f g = pairAmp a g := by
  let _ := dm_zero_probability
  let K10 (p : Modes 1 × Modes 0) : ℂ := modeProd a p.1
  let K01 (p : Modes 0 × Modes 1) : ℂ := conj (modeProd a p.2)
  let A := weightAmp (probeRemovalWeight m) a
  have hfst : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
      ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
      ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
  have hw10 : costly m K10 = modeProd A ∘ Prod.fst := by
    rw [← probeRemovalMode m a]
    funext p
    simp [costly, K10, weightedMode, cost_zero]
  have hw01 : costly m K01 = (fun x => conj (modeProd A x)) ∘ Prod.snd := by
    rw [← probeRemovalMode m a]
    funext p
    simp [costly, K01, weightedMode, cost_zero]
  have hLp : MemLp (modeProd A) 2 (dm 1) := modeProd_memLp hw
  refine ⟨K10, K01, ⟨(modeProd_memLp ha).comp_measurePreserving hfst, ?_, ?_⟩,
    ⟨(modeProd_memLp ha).star.comp_measurePreserving hsnd, ?_, ?_⟩, ?_⟩
  · rw [hw10]
    exact hLp.comp_measurePreserving hfst
  · simp only [hw10, Function.comp_apply]
    rw [integral_fun_fst (fun x => ‖modeProd A x‖ ^ 2), measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    exact one_mode_norm_sq hw
  · rw [hw01]
    exact hLp.star.comp_measurePreserving hsnd
  · simp only [hw01, Function.comp_apply, Complex.norm_conj]
    rw [integral_fun_snd (fun x => ‖modeProd A x‖ ^ 2), measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    exact one_mode_norm_sq hw
  · intro f g hf hg
    constructor
    · calc
        symbol K10 f g =
            ∫ p : Modes 1 × Modes 0, conj (modeProd f p.1) * modeProd a p.1
              ∂(dm 1).prod (dm 0) := by simp [symbol, K10, modeProd_zero, mul_comm]
        _ = _ := by
          rw [integral_fun_fst (fun x : Modes 1 => conj (modeProd f x) * modeProd a x),
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact one_mode_pair hf ha
    · calc
        symbol K01 f g =
            ∫ p : Modes 0 × Modes 1, conj (modeProd a p.2) * modeProd g p.2
              ∂(dm 0).prod (dm 1) := by simp [symbol, K01, modeProd_zero]
        _ = _ := by
          rw [integral_fun_snd (fun x : Modes 1 => conj (modeProd a x) * modeProd g x),
            measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
          exact one_mode_pair ha hg

/-- The ordinary creation and annihilation terms realize the linear
symbol with only the natural one-leg infrared weight. -/
theorem probeRemoval_realizes_linear {H : Hilbert} (S : Sectors H) {h s : ℝ}
    (hh : 0 < h) (hs : 0 ≤ s) (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m))
    (hw : InverseWaves S (leg h s) G) (m : ℕ) :
    ∃ C > 0, ∀ a : Amp, Amplitude a → Amplitude (weightAmp (probeRemovalWeight (m+1)) a) →
      Realizes S G m (fun u v => -Complex.I *
        (pairAmp (configuration u) a - pairAmp a (configuration v)))
        (C * normAmp (weightAmp (probeRemovalWeight (m+1)) a)) := by
  obtain ⟨C, hC, hkernel⟩ := realizes_kernel S hh hs G hG hw m
  refine ⟨2*C, by positivity, ?_⟩
  intro a ha haw
  obtain ⟨K10, K01, ⟨h10, hc10, hn10⟩, ⟨h01, hc01, hn01⟩, hsymbol⟩ :=
    probeRemovalLinearSymbols (m+1) a ha haw
  let B := normAmp (weightAmp (probeRemovalWeight (m+1)) a)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hr10 := hkernel (by decide : 1 + 0 ≤ 2) K10 hB h10 hc10 hn10.le
  have hr01 := hkernel (by decide : 0 + 1 ≤ 2) K01 hB h01 hc01 hn01.le
  convert (hr10.smul (-Complex.I)).add (hr01.smul Complex.I) using 1
  · funext u v
    obtain ⟨hpu, hpv⟩ := hsymbol _ _ (config_valid u) (config_valid v)
    rw [hpu, hpv]
    ring
  · simp only [norm_neg, Complex.norm_I, one_mul, B]
    ring

end QG.Scalar.Fields
