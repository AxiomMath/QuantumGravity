import QG.Scalar.Measurements.Area.Traces.TensorOpticalFourier
import QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleFlux

/-! Ordinary line packets of compact annular momentum densities. -/

noncomputable section
open Filter MeasureTheory Set FourierTransform QG.ScalarModel QG.ScalarModel.Null
open scoped Topology FourierTransform InnerProductSpace

namespace QG.Scalar.Measurements.Area.Cone
open QG.Scalar.Laboratory QG.Scalar.Barriers

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

open private positiveTime from QG.Scalar.Measurements.Area.Multipoles.DilationGram
open private raiseKernel raiseResolvent raiseWeight_integrable
  from QG.Scalar.Measurements.Area.Traces.RadialAdjoint
open private polar_complex from QG.Scalar.Measurements.Area.Modular.AreaFlux
open private signedLine_fourierInv_ae from QG.Scalar.Measurements.Area.Modular.AreaSignedMonopoleFlux
open private LineL2 from QG.Scalar.Measurements.Area.Focusing.FlatConePairing
open private tensorFrequency from QG.Scalar.Measurements.Area.Traces.TensorMaster
open private raisedExp from QG.Scalar.Measurements.Area.Traces.TensorPhase

private def packetPlane (k : Space3) (r : ℝ) : ℂ := cis (2*‖k‖*r)

private theorem packetPlane_continuous : Continuous (Function.uncurry packetPlane) := by
  unfold packetPlane Function.uncurry cis
  fun_prop

private theorem packetPlane_eq_exp (k : Space3) (r : ℝ) :
    packetPlane k r = Complex.exp (tensorFrequency k * (r : ℂ)) := by
  unfold packetPlane cis tensorFrequency
  push_cast
  ring_nf

private def freePacket (w : Space3 → ℂ) (r : ℝ) : ℂ :=
  ∫ k : Space3, w k * packetPlane k r

private theorem freePacket_data {w : Space3 → ℂ} (hw : Integrable w) :
    Continuous (freePacket w) ∧ ∀ r, ‖freePacket w r‖ ≤ ∫ k : Space3, ‖w k‖ := by
  have hCont (r : ℝ) : Continuous (fun k : Space3 => packetPlane k r) := by
    have hEmbed : Continuous (fun k : Space3 => (k,r)) := continuous_id.prodMk continuous_const
    simpa only [Function.comp_def, Function.uncurry] using packetPlane_continuous.comp hEmbed
  have hNorm (r : ℝ) (k : Space3) : ‖w k * packetPlane k r‖ ≤ ‖w k‖ := by
    rw [norm_mul, packetPlane, norm_cis, mul_one]
  refine ⟨?_, fun r => norm_integral_le_of_norm_le hw.norm (ae_of_all _ (hNorm r))⟩
  apply continuous_of_dominated (F := fun r k => w k * packetPlane k r) (bound := fun k => ‖w k‖)
  · exact fun r => hw.aestronglyMeasurable.mul (hCont r).aestronglyMeasurable
  · exact fun r => ae_of_all _ (hNorm r)
  · exact hw.norm
  · refine ae_of_all _ fun k => continuous_const.mul ?_
    have hEmbed : Continuous (fun r : ℝ => (k,r)) := continuous_const.prodMk continuous_id
    simpa only [Function.comp_def, Function.uncurry] using packetPlane_continuous.comp hEmbed

private def packetSpectrum (w : Space3 → ℂ) (p : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun p => (p : ℂ)^2 * (∫ n : Angle, w (p • n.val) ∂solid)) p

private theorem packetSpectrum_data {w : Space3 → ℂ} (hw : Continuous w) {a b : ℝ}
    (ha : 0 < a) (hSupp : ∀ k : Space3, ‖k‖ ∉ Icc a b → w k = 0) :
    Continuous (packetSpectrum w) ∧ HasCompactSupport (packetSpectrum w) := by
  let F (p : ℝ) := (p : ℂ)^2 * (∫ n : Angle, w (p • n.val) ∂solid)
  have hF : Continuous F := by
    apply (Complex.continuous_ofReal.pow _).mul
    have h : Continuous (fun p : ℝ × Angle => w (p.1 • p.2.val)) :=
      hw.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := solid) h isCompact_univ
  have hZero (p : ℝ) (hp : 0 < p) (hpb : p ∉ Icc a b) : F p = 0 := by
    unfold F
    have hn (n : Angle) : ‖p • n.val‖ = p := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg hp.le, mul_one]
    simp_rw [fun n : Angle => hSupp (p • n.val) (by rwa [hn n])]
    simp
  refine ⟨continuous_iff_continuousAt.mpr fun p => ?_,
    HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun p hp => ?_⟩
  · by_cases hp : 0 < p
    · apply hF.continuousAt.congr
      filter_upwards [Ioi_mem_nhds hp] with t ht
      exact (indicator_of_mem ht _).symm
    · apply (continuousAt_const (y := (0 : ℂ))).congr
      filter_upwards [Iio_mem_nhds ((le_of_not_gt hp).trans_lt ha)] with t ht
      by_cases ht₀ : 0 < t
      · rw [packetSpectrum, indicator_of_mem (show t ∈ Ioi 0 from ht₀)]
        exact (hZero t ht₀ (fun h => (show t < a from ht).not_ge h.1)).symm
      · exact (indicator_of_notMem ht₀ _).symm
  · by_cases hp₀ : 0 < p
    · rw [packetSpectrum, indicator_of_mem (show p ∈ Ioi 0 from hp₀)]
      exact hZero p hp₀ hp
    · exact indicator_of_notMem hp₀ _

private theorem freePacket_radial {w : Space3 → ℂ} (hw : Integrable w) (r : ℝ) :
    freePacket w r = ∫ p : ℝ, cis (2*p*r) * packetSpectrum w p := by
  have hI : Integrable (fun k : Space3 => w k * packetPlane k r) := by
    have hEmbed : Continuous (fun k : Space3 => (k,r)) := continuous_id.prodMk continuous_const
    have hPlaneC : Continuous (fun k : Space3 => packetPlane k r) := by
      simpa only [Function.comp_def, Function.uncurry] using packetPlane_continuous.comp hEmbed
    refine hw.norm.mono'
      (hw.aestronglyMeasurable.mul hPlaneC.aestronglyMeasurable)
      (ae_of_all _ fun k => by rw [norm_mul, packetPlane, norm_cis, mul_one])
  rw [freePacket, polar_complex hI]
  have he (p : ℝ) : cis (2*p*r) * packetSpectrum w p =
      (Ioi (0 : ℝ)).indicator (fun p => cis (2*p*r) * ((p : ℂ)^2 *
        ∫ n : Angle, w (p • n.val) ∂solid)) p := by
    by_cases hp : p ∈ Ioi (0 : ℝ)
    · simp [packetSpectrum, indicator_of_mem hp]
    · simp [packetSpectrum, indicator_of_notMem hp]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro p hp
  have hn (n : Angle) : ‖p • n.val‖ = p := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp n.property, Real.norm_of_nonneg (le_of_lt hp), mul_one]
  simp only [packetPlane, hn, integral_mul_const]
  ring

private theorem freePacket_memLp {w : Space3 → ℂ} (hw : Continuous w) (hwI : Integrable w)
    {a b : ℝ} (ha : 0 < a) (hSupp : ∀ k : Space3, ‖k‖ ∉ Icc a b → w k = 0) :
    MemLp (freePacket w) 2 volume := by
  let W := packetSpectrum w
  let V (k : ℝ) := W (Real.pi * k)
  obtain ⟨hC, hK⟩ := packetSpectrum_data hw ha hSupp
  have hPi := Real.pi_pos
  have hv : Integrable V := (integrable_comp_mul_left_iff W hPi.ne').2
    (hC.integrable_of_hasCompactSupport hK)
  have hv₂ : MemLp V 2 volume := by
    have ih : Integrable (fun p => ‖W p‖^2) := by
      simp_rw [pow_two]
      exact (hC.norm.mul hC.norm).integrable_of_hasCompactSupport hK.norm.mul_left
    exact (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).2
      ((integrable_comp_mul_left_iff (fun p => ‖W p‖^2) hPi.ne').2 ih)
  have hU (r : ℝ) : 𝓕⁻ V r = (Real.pi⁻¹ : ℝ) • freePacket w r := by
    rw [freePacket_radial hwI, Real.fourierInv_eq']
    change (∫ k : ℝ, Complex.exp (↑(2 * Real.pi * ⟪k,r⟫_ℝ) * Complex.I) • V k) = _
    let F (p : ℝ) := cis (2*p*r) * W p
    have h (k : ℝ) : Complex.exp (↑(2 * Real.pi * ⟪k,r⟫_ℝ) * Complex.I) • V k =
        F (Real.pi * k) := by
      simp only [F, V, cis, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [mul_comm Complex.I, show 2 * Real.pi * (r * k) = 2 * (Real.pi * k) * r by ring]
    simp_rw [h]
    rw [Measure.integral_comp_mul_left _ Real.pi, abs_of_pos (inv_pos.mpr hPi)]
  have hF : MemLp (𝓕⁻ V) 2 volume :=
    (memLp_congr_ae (signedLine_fourierInv_ae hv hv₂)).mpr
      (Lp.memLp (𝓕⁻ (hv₂.toLp V) : LineL2))
  have hEq : (Real.pi • (𝓕⁻ V)) = freePacket w := by
    funext r
    rw [Pi.smul_apply, hU, smul_smul, mul_inv_cancel₀ hPi.ne', one_smul]
  rw [← hEq]
  exact hF.const_smul Real.pi

private theorem raiseAll_packetPlane_data (l : ℕ) :
    Continuous (fun p : Space3 × ℝ => raiseAll l (packetPlane p.1) p.2) ∧
      ∃ M : ℝ, ∀ k r, ‖raiseAll l (packetPlane k) r‖ ≤ M := by
  induction l with
  | zero =>
    exact ⟨packetPlane_continuous, 1, fun k r => (norm_cis (2*‖k‖*r)).le⟩
  | succ l ih =>
    obtain ⟨hC,M,hM⟩ := ih
    let k := l+1
    let G (s : ℝ) (p : Space3 × ℝ) := raiseKernel k (raiseAll l (packetPlane p.1)) s p.2
    let B (s : ℝ) := Real.exp (-s-s/(k : ℝ)) * M
    have hB : Integrable B positiveTime := (raiseWeight_integrable k (Nat.succ_pos l)).mul_const M
    have hBound (s : ℝ) (p : Space3 × ℝ) : ‖G s p‖ ≤ B s := by
      simp only [G, B, raiseKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hM _ _) (Real.exp_pos _).le
    have hG : Continuous (fun q : ℝ × (Space3 × ℝ) => G q.1 q.2) := by
      unfold G raiseKernel
      have hWeight : Continuous (fun q : ℝ × (Space3 × ℝ) => Real.exp (-q.1-q.1/(k : ℝ))) := by
        fun_prop
      have hScaled : Continuous (fun q : ℝ × (Space3 × ℝ) => Real.exp (-(q.1/(k : ℝ)))*q.2.2) := by
        fun_prop
      exact (Complex.continuous_ofReal.comp hWeight).mul
        (hC.comp ((continuous_fst.comp continuous_snd).prodMk hScaled))
    have hInt : Continuous (fun p : Space3 × ℝ => ∫ s, G s p ∂positiveTime) := by
      apply continuous_of_dominated (bound := B)
      · exact fun p => (hG.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      · exact fun p => ae_of_all _ fun s => hBound s p
      · exact hB
      · exact ae_of_all _ fun s => hG.comp (continuous_const.prodMk continuous_id)
    refine ⟨hC.sub (continuous_const.mul hInt), M + 2 * (∫ s, B s ∂positiveTime), fun p r => ?_⟩
    have hI := norm_integral_le_of_norm_le (f := fun s => G s (p,r)) hB
      (ae_of_all _ fun s => hBound s (p,r))
    calc
      ‖raiseAll (l+1) (packetPlane p) r‖ ≤
          ‖raiseAll l (packetPlane p) r‖ + ‖(2 : ℂ) * (∫ s, G s (p,r) ∂positiveTime)‖ :=
        norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_ofNat]
        exact add_le_add (hM _ _) (mul_le_mul_of_nonneg_left hI (by norm_num))

set_option maxHeartbeats 400000 in
private theorem raiseAll_freePacket (l : ℕ) {w : Space3 → ℂ} (hw : Integrable w) (r : ℝ) :
    raiseAll l (freePacket w) r =
      ∫ k : Space3, w k * raisedExp l (tensorFrequency k) r := by
  have hPlane (k : Space3) : packetPlane k = fun t : ℝ => Complex.exp (tensorFrequency k * (t : ℂ)) :=
    funext (packetPlane_eq_exp k)
  simp_rw [raisedExp, ← hPlane]
  induction l generalizing r with
  | zero => rfl
  | succ l ih =>
    obtain ⟨hC,M,hM⟩ := raiseAll_packetPlane_data l
    let n := l+1
    let X (s : ℝ) (k : Space3) := w k * raiseKernel n (raiseAll l (packetPlane k)) s r
    have hX : Integrable (Function.uncurry X) (positiveTime.prod volume) := by
      let B (s : ℝ) := Real.exp (-s-s/(n : ℝ)) * M
      have hb : Integrable B positiveTime := (raiseWeight_integrable n (Nat.succ_pos l)).mul_const M
      apply (hb.mul_prod hw.norm).mono'
      · have hv : Continuous (fun p : ℝ × Space3 =>
            raiseKernel n (raiseAll l (packetPlane p.2)) p.1 r) := by
          unfold raiseKernel
          have hWeight : Continuous (fun p : ℝ × Space3 => Real.exp (-p.1-p.1/(n : ℝ))) := by
            fun_prop
          have hScaled : Continuous (fun p : ℝ × Space3 => Real.exp (-(p.1/(n : ℝ)))*r) := by
            fun_prop
          have hEmbed : Continuous (fun p : ℝ × Space3 => (p.2, Real.exp (-(p.1/(n : ℝ)))*r)) :=
            continuous_snd.prodMk hScaled
          have hRaise : Continuous (fun p : ℝ × Space3 =>
              raiseAll l (packetPlane p.2) (Real.exp (-(p.1/(n : ℝ)))*r)) := by
            simpa only [Function.comp_def] using hC.comp hEmbed
          simpa only [Function.comp_def, Pi.mul_def] using
            (Complex.continuous_ofReal.comp hWeight).mul hRaise
        have hW : AEStronglyMeasurable (fun p : ℝ × Space3 => w p.2)
            (positiveTime.prod volume) :=
          hw.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact hW.mul hv.aestronglyMeasurable
      · refine ae_of_all _ fun p => ?_
        change ‖X p.1 p.2‖ ≤ B p.1 * ‖w p.2‖
        simp only [X, B, raiseKernel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        rw [mul_comm (Real.exp _ * M)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _ _) (Real.exp_pos _).le)
          (norm_nonneg _)
    have hLine : Integrable (fun k : Space3 => w k * raiseAll l (packetPlane k) r) := by
      have hEmbed : Continuous (fun k : Space3 => (k,r)) := continuous_id.prodMk continuous_const
      have hLineC : Continuous (fun k : Space3 => raiseAll l (packetPlane k) r) := by
        simpa only [Function.comp_def] using hC.comp hEmbed
      refine (hw.norm.mul_const M).mono'
        (hw.aestronglyMeasurable.mul hLineC.aestronglyMeasurable) (ae_of_all _ fun k => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM _ _) (norm_nonneg _)
    have hRes : (∫ s, raiseKernel n (raiseAll l (freePacket w)) s r ∂positiveTime) =
        ∫ k : Space3, w k * raiseResolvent n (raiseAll l (packetPlane k)) r := by
      calc
        _ = ∫ s, (∫ k : Space3, X s k) ∂positiveTime := by
          apply integral_congr_ae
          exact ae_of_all _ fun s => by
            simp only [X, raiseKernel, ih, ← integral_const_mul]
            congr 1
            funext k
            ring
        _ = _ := by
          rw [integral_integral_swap hX]
          simp only [X, raiseResolvent, integral_const_mul]
    have hZ : Integrable (fun k : Space3 => w k * raiseResolvent n (raiseAll l (packetPlane k)) r) := by
      simpa only [X, Function.uncurry, raiseResolvent, integral_const_mul] using hX.integral_prod_right
    change raiseAll l (freePacket w) r -
        2*(∫ s, raiseKernel n (raiseAll l (freePacket w)) s r ∂positiveTime) =
      ∫ k : Space3, w k *
        (raiseAll l (packetPlane k) r - 2*raiseResolvent n (raiseAll l (packetPlane k)) r)
    rw [ih, hRes]
    have hSplit (k : Space3) :
        w k * (raiseAll l (packetPlane k) r - 2*raiseResolvent n (raiseAll l (packetPlane k)) r) =
          w k * raiseAll l (packetPlane k) r -
            2*(w k * raiseResolvent n (raiseAll l (packetPlane k)) r) := by ring
    simp_rw [hSplit]
    rw [integral_sub hLine (hZ.const_mul 2), integral_const_mul]

end QG.Scalar.Measurements.Area.Cone
