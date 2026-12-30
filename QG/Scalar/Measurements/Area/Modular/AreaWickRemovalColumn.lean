import QG.Scalar.Measurements.Area.Modular.AreaWickRemovalFibre

/-! Both outgoing normal-order weights on the physical quadratic. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Removal QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private firstLeg_apply planeCycle from QG.Boson.Removal.Spin

/-- The physical quadratic kernel obeys the squared normal-order graph
price with both inverse half-energy factors, at each fixed order. -/
theorem areaWick_outgoing_removal_bound (cut : ShearCut) {C : ℝ} (hC : 0 ≤ C)
    {K : Shell 3 → Spins 3 → ℂ} (hMeas : ∀ a, Measurable (fun k => K k a))
    (hK : ∀ k a, ‖K k a‖ ≤ C * (∑ j, ‖k j‖) / Real.sqrt (∏ j, ‖k j‖))
    (hZero : ∀ k a, cut.weight k = 0 → K k a = 0)
    {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) (m : ℕ)
    (hPrice : Amplitude (weightAmp (labelWeight (2*m+1)) f)) (a : Spins 3) :
    let W := weightAmp (labelWeight (2*m+1)) f
    let F := firstLeg (a 0) (rareReturn_dilatedShell L (fun k => K k a)) f
    let D := 24576 * Real.pi * C^2 * (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5))
    MemLp (costPlane m F) 2 volume ∧
      (∫ z, ‖costPlane m F z‖^2) ≤
        D * (1 + Real.log L)^(2*m+5) / L^2 * (∫ k : Space3, ‖W k (a 0)‖^2) := by
  let w := labelWeight (2*m+1)
  let W := weightAmp w f
  let J := rareReturn_dilatedShell L (fun k => K k a)
  let F := firstLeg (a 0) J f
  let D := 24576 * Real.pi * C^2 * (16 * (2 : ℝ)^(4*m) * (4+(2*m+5 : ℕ))^(2*m+5))
  let B := D * (1 + Real.log L)^(2*m+5) / L^2
  let Ψ (q : MomentumPair) := ‖costPlane m F (planeCycle q)‖^2
  let μ : Measure Space3 := volume
  have hV : (volume : Measure MomentumPair) = μ.prod μ := Measure.volume_eq_prod _ _
  have hT : MeasurePreserving planeCycle (volume : Measure MomentumPair) volume :=
    plane_pair 1 2 (by decide)
  have hW (k : Space3) : ‖W k (a 0)‖^2 = (w k)^2 * ‖f k (a 0)‖^2 := by
    change ‖(w k : ℂ) * f k (a 0)‖^2 = _
    rw [norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have hM : Integrable (fun u : Space3 => B * ‖W u (a 0)‖^2) :=
    ((hPrice.1 (a 0)).integrable_norm_pow (by decide)).const_mul B
  have hWeight : Measurable (fun k : Space3 => (1+‖k‖)^m * removalWeight k) :=
    ((measurable_const.add measurable_norm).pow_const m).mul
      (measurable_const.add (measurable_norm.pow_const _))
  have hF : AEStronglyMeasurable (costPlane m F) (volume : Measure MomentumPair) := by
    unfold costPlane
    exact (firstLeg_meas _ (rareReturn_dilatedShell_measurable L (hMeas a)) hf).mul
      ((hWeight.complex_ofReal.comp measurable_fst).aestronglyMeasurable) |>.mul
      ((hWeight.complex_ofReal.comp measurable_snd).aestronglyMeasurable)
  have hΨ : AEStronglyMeasurable Ψ (μ.prod μ) := by
    rw [← hV]
    exact (hF.norm.pow 2).comp_quasiMeasurePreserving hT.quasiMeasurePreserving
  have hEach (u : Space3) : Integrable (fun v => Ψ (u,v)) ∧
      (∫ v, Ψ (u,v)) ≤ B * ‖W u (a 0)‖^2 := by
    let V (v : Space3) := ‖costPlane m (fun z : MomentumPair => J (planeTriple (u,z.1)))
      (v,-u-v)‖^2
    have hEq : (fun v => Ψ (u,v)) = fun v => V v * ‖f u (a 0)‖^2 := by
      funext v
      have hz : -v - (-u-v) = u := by abel
      change ‖costPlane m F (v,-u-v)‖^2 = _
      have hMul : costPlane m F (v,-u-v) =
          costPlane m (fun z : MomentumPair => J (planeTriple (u,z.1))) (v,-u-v) * f u (a 0) := by
        unfold costPlane F
        rw [firstLeg_apply, hz]
        change J (planeTriple (u,v)) * f u (a 0) * _ * _ = _
        ring
      rw [hMul, norm_mul, mul_pow]
    obtain ⟨hi,hb⟩ := areaWick_scaled_removal_fibre cut hC hMeas hK hZero hL u a m
    change Integrable V at hi
    change (∫ v, V v) ≤ B * (w u)^2 at hb
    rw [hEq, integral_mul_const, hW, ← mul_assoc]
    exact ⟨hi.mul_const _, mul_le_mul_of_nonneg_right hb (sq_nonneg _)⟩
  have hAbs : (fun u : Space3 => ∫ v : Space3, ‖Ψ (u,v)‖) = fun u => ∫ v, Ψ (u,v) := by
    funext u
    exact integral_congr_ae (ae_of_all _ fun v => Real.norm_of_nonneg (sq_nonneg _))
  have hInner : Integrable (fun u : Space3 => ∫ v : Space3, Ψ (u,v)) := by
    refine hM.mono' hΨ.integral_prod_right' (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun v => sq_nonneg _)]
    exact (hEach u).2
  have hΨInt : Integrable Ψ := by
    rw [hV, integrable_prod_iff hΨ, hAbs]
    exact ⟨ae_of_all _ fun u => (hEach u).1,hInner⟩
  change MemLp (costPlane m F) 2 volume ∧ (∫ z, ‖costPlane m F z‖^2) ≤ _
  refine ⟨(memLp_two_iff_integrable_sq_norm hF).mpr
    ((hT.integrable_comp_emb planeCycle.measurableEmbedding).mp hΨInt), ?_⟩
  calc
    _ = ∫ q, Ψ q := (hT.integral_comp' _).symm
    _ = ∫ u : Space3, ∫ v : Space3, Ψ (u,v) := integral_prod _ (hV ▸ hΨInt)
    _ ≤ ∫ u : Space3, B * ‖W u (a 0)‖^2 := integral_mono hInner hM fun u => (hEach u).2
    _ = _ := integral_const_mul _ _

end QG.Scalar.Laboratory
