import QG.Boson.Removal.Realizes
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairSymbol

/-! A coherent pair symbol with the infrared removal weight on the free-energy graph. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Removal
open private cubic_pair_join cubic_pair_join_apply cubic_pair_join_law cubic_pair_prod_memLp
  from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPairSymbol

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem broad_pair_tensor_kernel (n : ℕ) {d e d' e' : ℕ}
    {F : Modes d × Modes e → ℂ} {G : Modes d' × Modes e' → ℂ}
    (hF : MemLp F 2 ((dm d).prod (dm e))) (hG : MemLp G 2 ((dm d').prod (dm e')))
    (hwF : MemLp (costly n F) 2 ((dm d).prod (dm e)))
    (hwG : MemLp (costly n G) 2 ((dm d').prod (dm e'))) :
    ∃ T : Modes (d+d') × Modes (e+e') → ℂ,
      MemLp T 2 ((dm (d+d')).prod (dm (e+e'))) ∧
      MemLp (costly n T) 2 ((dm (d+d')).prod (dm (e+e'))) ∧
      (∫ p, ‖costly n T p‖ ^ 2 ∂(dm (d+d')).prod (dm (e+e'))) =
        (∫ p, ‖costly n F p‖ ^ 2 ∂(dm d).prod (dm e)) *
        (∫ p, ‖costly n G p‖ ^ 2 ∂(dm d').prod (dm e')) ∧
      ∀ f g : Amp, symbol T f g = symbol F f g * symbol G f g := by
  let μ := (dm d).prod (dm e)
  let ν := (dm d').prod (dm e')
  let ρ := (dm (d+d')).prod (dm (e+e'))
  let J := cubic_pair_join d e d' e'
  have hJ : MeasurePreserving J (μ.prod ν) ρ := cubic_pair_join_law d e d' e'
  let T := (fun p : (Modes d × Modes e) × (Modes d' × Modes e') => F p.1 * G p.2) ∘ J.symm
  have hT (p : (Modes d × Modes e) × (Modes d' × Modes e')) : T (J p) = F p.1 * G p.2 := by
    simp only [T, Function.comp_apply, MeasurableEquiv.symm_apply_apply]
  have hWeight (p : (Modes d × Modes e) × (Modes d' × Modes e')) :
      costly n T (J p) = costly n F p.1 * costly n G p.2 := by
    unfold costly
    rw [hT, show J p = _ from cubic_pair_join_apply p]
    simp only [cost, join, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Complex.ofReal_mul]
    ring
  refine ⟨T, (cubic_pair_prod_memLp hF hG).comp_measurePreserving (hJ.symm J), ?_, ?_, ?_⟩
  · have hCost : costly n T =
        (fun p => costly n F p.1 * costly n G p.2) ∘ J.symm := by
      funext q
      obtain ⟨p, rfl⟩ := J.surjective q
      simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using hWeight p
    rw [hCost]
    exact (cubic_pair_prod_memLp hwF hwG).comp_measurePreserving (hJ.symm J)
  · change (∫ p, ‖costly n T p‖ ^ 2 ∂ρ) = _
    rw [← hJ.integral_comp' (fun p => ‖costly n T p‖ ^ 2)]
    simp only [hWeight, norm_mul, mul_pow]
    exact integral_prod_mul (fun p => ‖costly n F p‖ ^ 2) (fun p => ‖costly n G p‖ ^ 2)
  · intro f g
    let left (p : Modes d × Modes e) := F p * conj (modeProd f p.1) * modeProd g p.2
    let right (p : Modes d' × Modes e') := G p * conj (modeProd f p.1) * modeProd g p.2
    change (∫ p, T p * conj (modeProd f p.1) * modeProd g p.2 ∂ρ) =
      (∫ p, left p ∂μ) * (∫ p, right p ∂ν)
    rw [← hJ.integral_comp' (fun p => T p * conj (modeProd f p.1) * modeProd g p.2),
      ← integral_prod_mul left right]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    change T (J p) * conj (modeProd f (J p).1) * modeProd g (J p).2 = left p.1 * right p.2
    rw [hT, show J p = _ from cubic_pair_join_apply p]
    simp only [left, right, modeProd, join, Fin.prod_univ_add, Fin.append_left, Fin.append_right, map_mul]
    ring

/-- Products of the two ordinary linear coherent symbols admit the inverse
energy graph realization for every nonnegative occupation offset. -/
theorem broad_pair_symbol {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h) {s : ℝ} (hs : 0 ≤ s)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h s) G) (m : ℕ) :
    ∃ C > 0, ∀ a b : Amp, Amplitude a → Amplitude b →
      Amplitude (weightAmp (labelWeight (m + 1)) a) →
      Amplitude (weightAmp (labelWeight (m + 1)) b) →
      Realizes S G m (fun u v =>
        (-Complex.I * (pairAmp (configuration u) a - pairAmp a (configuration v))) *
        (-Complex.I * (pairAmp (configuration u) b - pairAmp b (configuration v))))
        (C * normAmp (weightAmp (labelWeight (m + 1)) a) *
          normAmp (weightAmp (labelWeight (m + 1)) b)) := by
  obtain ⟨C, hC, hKernel⟩ := realizes_kernel S hh hs G hG hw m
  obtain ⟨D, hD, hLinear⟩ := linear_symbols (m+1)
  refine ⟨4*(C*D), by positivity, ?_⟩
  intro a b ha hb hwa hwb
  obtain ⟨a10, a01, ⟨ha10, hwa10, hna10⟩, ⟨ha01, hwa01, hna01⟩, hSymbolA⟩ :=
    hLinear a ha hwa
  obtain ⟨b10, b01, ⟨hb10, hwb10, hnb10⟩, ⟨hb01, hwb01, hnb01⟩, hSymbolB⟩ :=
    hLinear b hb hwb
  let A := normAmp (weightAmp (labelWeight (m+1)) a)
  let B := normAmp (weightAmp (labelWeight (m+1)) b)
  have hAB : 0 ≤ D*(A*B) := mul_nonneg hD.le (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have realizeProduct {d e d' e' : ℕ} {F : Modes d × Modes e → ℂ} {L : Modes d' × Modes e' → ℂ}
      (hF : MemLp F 2 ((dm d).prod (dm e))) (hL : MemLp L 2 ((dm d').prod (dm e')))
      (hwF : MemLp (costly (m+1) F) 2 ((dm d).prod (dm e)))
      (hwL : MemLp (costly (m+1) L) 2 ((dm d').prod (dm e')))
      (hnF : (∫ p, ‖costly (m+1) F p‖ ^ 2 ∂(dm d).prod (dm e)) ≤ D*A^2)
      (hnL : (∫ p, ‖costly (m+1) L p‖ ^ 2 ∂(dm d').prod (dm e')) ≤ D*B^2)
      (hdegree : (d+d')+(e+e') ≤ 2) :
      Realizes S G m (fun u v =>
        symbol F (configuration u) (configuration v) * symbol L (configuration u) (configuration v))
        (C * (D*(A*B))) := by
    obtain ⟨T, hT, hwT, hnT, hSymbol⟩ := broad_pair_tensor_kernel (m+1) hF hL hwF hwL
    have hBound : (∫ p, ‖costly (m+1) T p‖ ^ 2 ∂(dm (d+d')).prod (dm (e+e'))) ≤ (D*(A*B))^2 := by
      rw [hnT, show (D*(A*B))^2 = (D*A^2)*(D*B^2) by ring]
      exact mul_le_mul hnF hnL (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))
    simpa only [hSymbol] using hKernel hdegree T hAB hT hwT hBound
  have r20 := realizeProduct ha10 hb10 hwa10 hwb10 hna10 hnb10 (by decide)
  have r11ab := realizeProduct ha10 hb01 hwa10 hwb01 hna10 hnb01 (by decide)
  have r11ba := realizeProduct ha01 hb10 hwa01 hwb10 hna01 hnb10 (by decide)
  have r02 := realizeProduct ha01 hb01 hwa01 hwb01 hna01 hnb01 (by decide)
  convert (((r20.smul (-1)).add r11ab).add r11ba).add (r02.smul (-1)) using 1
  · funext u v
    obtain ⟨hap, haq⟩ := hSymbolA _ _ (config_valid u) (config_valid v)
    obtain ⟨hbp, hbq⟩ := hSymbolB _ _ (config_valid u) (config_valid v)
    rw [hap, haq, hbp, hbq, mul_mul_mul_comm, neg_mul_neg, Complex.I_mul_I]
    ring
  · simp only [norm_neg, norm_one, one_mul, A, B]
    ring

end QG.Scalar.Dynamics.Radiation
