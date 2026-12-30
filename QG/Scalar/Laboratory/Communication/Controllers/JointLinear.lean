import QG.Scalar.Laboratory.Communication.Controllers.JointRemoval

/-! The ordinary linear coherent symbol on the joint energy scale, with
the exact polynomial cost of its creation and annihilation kernels. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Removal
open private dm_zero_probability modeProd_zero one_mode_pair one_mode_norm_sq
  from QG.Boson.Removal.Linear

private theorem joint_linear_symbols (m : ℕ) (a : Amp) (ha : Amplitude a)
    (hw : Amplitude (weightAmp (jointLabelWeight m) a)) :
    ∃ (K10 : Modes 1 × Modes 0 → ℂ) (K01 : Modes 0 × Modes 1 → ℂ),
      (MemLp K10 2 ((dm 1).prod (dm 0)) ∧
        MemLp (jointCostly m K10) 2 ((dm 1).prod (dm 0)) ∧
        (∫ p, ‖jointCostly m K10 p‖ ^ 2 ∂(dm 1).prod (dm 0)) =
          normAmp (weightAmp (jointLabelWeight m) a) ^ 2) ∧
      (MemLp K01 2 ((dm 0).prod (dm 1)) ∧
        MemLp (jointCostly m K01) 2 ((dm 0).prod (dm 1)) ∧
        (∫ p, ‖jointCostly m K01 p‖ ^ 2 ∂(dm 0).prod (dm 1)) =
          normAmp (weightAmp (jointLabelWeight m) a) ^ 2) ∧
      ∀ f g : Amp, Amplitude f → Amplitude g →
        symbol K10 f g = pairAmp f a ∧ symbol K01 f g = pairAmp a g := by
  let _ := dm_zero_probability
  let K10 (p : Modes 1 × Modes 0) : ℂ := modeProd a p.1
  let K01 (p : Modes 0 × Modes 1) : ℂ := conj (modeProd a p.2)
  let A := weightAmp (jointLabelWeight m) a
  have hfst : MeasurePreserving (Prod.fst : Modes 1 × Modes 0 → Modes 1)
      ((dm 1).prod (dm 0)) (dm 1) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Modes 0 × Modes 1 → Modes 1)
      ((dm 0).prod (dm 1)) (dm 1) := measurePreserving_snd
  have hw10 : jointCostly m K10 = modeProd A ∘ Prod.fst := by
    funext p
    simp [jointCostly, jointCost, K10, A, modeProd, weightAmp, mul_comm]
  have hw01 : jointCostly m K01 = (fun x => conj (modeProd A x)) ∘ Prod.snd := by
    funext p
    simp [jointCostly, jointCost, K01, A, modeProd, weightAmp, mul_comm]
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

private theorem joint_realizes_kernel {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h 1) G) (m : ℕ) :
    ∃ C > 0, ∀ {d e : ℕ}, d + e ≤ 1 → ∀ (K : Modes d × Modes e → ℂ) {B : ℝ}, 0 ≤ B →
      MemLp K 2 ((dm d).prod (dm e)) → MemLp (jointCostly (m + 1) K) 2 ((dm d).prod (dm e)) →
      (∫ p, ‖jointCostly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ B ^ 2 →
      Realizes S G m (fun u v => symbol K (configuration u) (configuration v)) (C * B) := by
  obtain ⟨C, hC, hbounds⟩ := joint_normal_bounds S hh G hG hw m
  refine ⟨C, hC, ?_⟩
  intro d e hde K B hB hK hcK hnorm
  obtain ⟨T, U, Q, ht, hu, hq, hpair, hU, hQ⟩ := hbounds hde K hK hcK
  have hnorm' : C * Real.sqrt (∫ p, ‖jointCostly (m + 1) K p‖ ^ 2 ∂(dm d).prod (dm e)) ≤
      C * B :=
    mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hnorm).trans_eq (Real.sqrt_sq hB)) hC.le
  refine ⟨T, U, Q, ht.trans hnorm', hu.trans hnorm', hq.trans hnorm', ?_, hU, hQ⟩
  intro u v w hv
  rw [hpair, hv, normal_coherent S hK (config_valid u) (config_valid v)]
  rfl

theorem joint_realizes_linear {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h 1) G) (m : ℕ) :
    ∃ C > 0, ∀ a : Amp, Amplitude a → Amplitude (weightAmp (jointLabelWeight (m + 1)) a) →
      Realizes S G m (fun u v => -Complex.I *
        (pairAmp (configuration u) a - pairAmp a (configuration v)))
        (C * normAmp (weightAmp (jointLabelWeight (m + 1)) a)) := by
  obtain ⟨C, hC, hkernel⟩ := joint_realizes_kernel S hh G hG hw m
  refine ⟨2 * C, by positivity, ?_⟩
  intro a ha haw
  obtain ⟨K10, K01, ⟨h10, hc10, hn10⟩, ⟨h01, hc01, hn01⟩, hsymbol⟩ :=
    joint_linear_symbols (m + 1) a ha haw
  let B := normAmp (weightAmp (jointLabelWeight (m + 1)) a)
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hr10 := hkernel (by decide : 1 + 0 ≤ 1) K10 hB h10 hc10 hn10.le
  have hr01 := hkernel (by decide : 0 + 1 ≤ 1) K01 hB h01 hc01 hn01.le
  convert (hr10.smul (-Complex.I)).add (hr01.smul Complex.I) using 1
  · funext u v
    obtain ⟨hpu, hpv⟩ := hsymbol _ _ (config_valid u) (config_valid v)
    rw [hpu, hpv]
    ring
  · simp only [norm_neg, Complex.norm_I, one_mul, B]
    ring

end QG.Scalar.Measurements.Laboratory
