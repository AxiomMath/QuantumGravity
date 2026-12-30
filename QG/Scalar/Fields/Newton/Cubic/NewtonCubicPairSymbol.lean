import QG.Scalar.Dynamics.Einstein.Fluctuations.JointPairRemoval
import QG.Scalar.Laboratory.Communication.Controllers.JointLinear

/-! The normal product of two ordinary linear coherent symbols on the joint graph. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Scalar.Measurements.Laboratory
open private joint_linear_symbols from QG.Scalar.Laboratory.Communication.Controllers.JointLinear
open private joint_pair_realizes_kernel from QG.Scalar.Dynamics.Einstein.Fluctuations.JointPairRemoval

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem cubic_pair_join_preserving (d e : ℕ) :
    MeasurePreserving (joinEquiv d e) ((dm d).prod (dm e)) (dm (d+e)) := by
  simpa only [funext (joinEquiv_apply (d := d) (n := e)), Function.uncurry_def] using
    join_preserving d e

private theorem cubic_pair_prod_memLp {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν]
    {F : A → ℂ} {G : B → ℂ} (hF : MemLp F 2 μ) (hG : MemLp G 2 ν) :
    MemLp (fun p : A × B => F p.1 * G p.2) 2 (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun p : A × B => F p.1 * G p.2) (μ.prod ν) :=
    hF.aestronglyMeasurable.comp_fst.mul hG.aestronglyMeasurable.comp_snd
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  simpa only [norm_mul, mul_pow] using
    (hF.integrable_norm_pow (by decide)).mul_prod (hG.integrable_norm_pow (by decide))

/-- Join the bra modes and the ket modes separately, preserving their product law. -/
private def cubic_pair_join (d e d' e' : ℕ) :
    ((Modes d × Modes e) × (Modes d' × Modes e')) ≃ᵐ
      (Modes (d+d') × Modes (e+e')) :=
  let I := MeasurableEquiv.refl (Modes d)
  let I' := MeasurableEquiv.refl (Modes e')
  MeasurableEquiv.prodAssoc.trans <|
    (I.prodCongr MeasurableEquiv.prodAssoc.symm).trans <|
    (I.prodCongr (MeasurableEquiv.prodComm.prodCongr I')).trans <|
    (I.prodCongr MeasurableEquiv.prodAssoc).trans <|
    MeasurableEquiv.prodAssoc.symm.trans <|
    (joinEquiv d d').prodCongr (joinEquiv e e')

private theorem cubic_pair_join_apply {d e d' e' : ℕ} (p : (Modes d × Modes e) × (Modes d' × Modes e')) :
    cubic_pair_join d e d' e' p = (join p.1.1 p.2.1, join p.1.2 p.2.2) := by
  change (joinEquiv d d' (p.1.1, p.2.1), joinEquiv e e' (p.1.2, p.2.2)) = _
  rw [joinEquiv_apply, joinEquiv_apply]

private theorem cubic_pair_join_law (d e d' e' : ℕ) :
    MeasurePreserving (cubic_pair_join d e d' e')
      (((dm d).prod (dm e)).prod ((dm d').prod (dm e')))
      ((dm (d+d')).prod (dm (e+e'))) :=
  ((cubic_pair_join_preserving d d').prod (cubic_pair_join_preserving e e')).comp <|
    ((measurePreserving_prodAssoc (dm d) (dm d') ((dm e).prod (dm e'))).symm
      MeasurableEquiv.prodAssoc).comp <|
    ((MeasurePreserving.id (dm d)).prod (measurePreserving_prodAssoc (dm d') (dm e) (dm e'))).comp <|
    ((MeasurePreserving.id (dm d)).prod
      ((Measure.measurePreserving_swap (μ := dm e) (ν := dm d')).prod
        (MeasurePreserving.id (dm e')))).comp <|
    ((MeasurePreserving.id (dm d)).prod
      ((measurePreserving_prodAssoc (dm e) (dm d') (dm e')).symm MeasurableEquiv.prodAssoc)).comp <|
    measurePreserving_prodAssoc (dm d) (dm e) ((dm d').prod (dm e'))

private theorem cubic_pair_tensor_kernel (n : ℕ) {d e d' e' : ℕ}
    {F : Modes d × Modes e → ℂ} {G : Modes d' × Modes e' → ℂ}
    (hF : MemLp F 2 ((dm d).prod (dm e))) (hG : MemLp G 2 ((dm d').prod (dm e')))
    (hwF : MemLp (jointCostly n F) 2 ((dm d).prod (dm e)))
    (hwG : MemLp (jointCostly n G) 2 ((dm d').prod (dm e'))) :
    ∃ T : Modes (d+d') × Modes (e+e') → ℂ,
      MemLp T 2 ((dm (d+d')).prod (dm (e+e'))) ∧
      MemLp (jointCostly n T) 2 ((dm (d+d')).prod (dm (e+e'))) ∧
      (∫ p, ‖jointCostly n T p‖ ^ 2 ∂(dm (d+d')).prod (dm (e+e'))) =
        (∫ p, ‖jointCostly n F p‖ ^ 2 ∂(dm d).prod (dm e)) *
        (∫ p, ‖jointCostly n G p‖ ^ 2 ∂(dm d').prod (dm e')) ∧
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
      jointCostly n T (J p) = jointCostly n F p.1 * jointCostly n G p.2 := by
    unfold jointCostly
    rw [hT, show J p = _ from cubic_pair_join_apply p]
    simp only [jointCost, join, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Complex.ofReal_mul]
    ring
  refine ⟨T, (cubic_pair_prod_memLp hF hG).comp_measurePreserving (hJ.symm J), ?_, ?_, ?_⟩
  · have hCost : jointCostly n T =
        (fun p => jointCostly n F p.1 * jointCostly n G p.2) ∘ J.symm := by
      funext q
      obtain ⟨p, rfl⟩ := J.surjective q
      simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using hWeight p
    rw [hCost]
    exact (cubic_pair_prod_memLp hwF hwG).comp_measurePreserving (hJ.symm J)
  · change (∫ p, ‖jointCostly n T p‖ ^ 2 ∂ρ) = _
    rw [← hJ.integral_comp' (fun p => ‖jointCostly n T p‖ ^ 2)]
    simp only [hWeight, norm_mul, mul_pow]
    exact integral_prod_mul (fun p => ‖jointCostly n F p‖ ^ 2) (fun p => ‖jointCostly n G p‖ ^ 2)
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

/-- The normal product of two ordinary linear symbols has a joint graph
realization priced by the product of their polynomial label norms. -/
theorem newton_cubic_pair_symbol {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 ≤ h)
    (G : ℕ → Op H) (hG : ∀ m, IsSelfAdjoint (G m)) (hw : InverseWaves S (leg h 1) G) (m : ℕ) :
    ∃ C > 0, ∀ a b : Amp, Amplitude a → Amplitude b →
      Amplitude (weightAmp (jointLabelWeight (m + 1)) a) →
      Amplitude (weightAmp (jointLabelWeight (m + 1)) b) →
      Realizes S G m (fun u v =>
        (-Complex.I * (pairAmp (configuration u) a - pairAmp a (configuration v))) *
        (-Complex.I * (pairAmp (configuration u) b - pairAmp b (configuration v))))
        (C * normAmp (weightAmp (jointLabelWeight (m + 1)) a) *
          normAmp (weightAmp (jointLabelWeight (m + 1)) b)) := by
  obtain ⟨C, hC, hKernel⟩ := joint_pair_realizes_kernel S hh G hG hw m
  refine ⟨4*C, by positivity, ?_⟩
  intro a b ha hb hwa hwb
  obtain ⟨a10, a01, ⟨ha10, hwa10, hna10⟩, ⟨ha01, hwa01, hna01⟩, hSymbolA⟩ :=
    joint_linear_symbols (m+1) a ha hwa
  obtain ⟨b10, b01, ⟨hb10, hwb10, hnb10⟩, ⟨hb01, hwb01, hnb01⟩, hSymbolB⟩ :=
    joint_linear_symbols (m+1) b hb hwb
  let A := normAmp (weightAmp (jointLabelWeight (m+1)) a)
  let B := normAmp (weightAmp (jointLabelWeight (m+1)) b)
  have hAB : 0 ≤ A*B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have realizeProduct {d e d' e' : ℕ} {F : Modes d × Modes e → ℂ} {L : Modes d' × Modes e' → ℂ}
      (hF : MemLp F 2 ((dm d).prod (dm e))) (hL : MemLp L 2 ((dm d').prod (dm e')))
      (hwF : MemLp (jointCostly (m+1) F) 2 ((dm d).prod (dm e)))
      (hwL : MemLp (jointCostly (m+1) L) 2 ((dm d').prod (dm e')))
      (hnF : (∫ p, ‖jointCostly (m+1) F p‖ ^ 2 ∂(dm d).prod (dm e)) = A^2)
      (hnL : (∫ p, ‖jointCostly (m+1) L p‖ ^ 2 ∂(dm d').prod (dm e')) = B^2)
      (hdegree : (d+d')+(e+e') ≤ 2) :
      Realizes S G m (fun u v =>
        symbol F (configuration u) (configuration v) * symbol L (configuration u) (configuration v))
        (C * (A*B)) := by
    obtain ⟨T, hT, hwT, hnT, hSymbol⟩ := cubic_pair_tensor_kernel (m+1) hF hL hwF hwL
    have hBound : (∫ p, ‖jointCostly (m+1) T p‖ ^ 2 ∂(dm (d+d')).prod (dm (e+e'))) ≤ (A*B)^2 := by
      rw [hnT, hnF, hnL, mul_pow]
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

end QG.Scalar.Fields
