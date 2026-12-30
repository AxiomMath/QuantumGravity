import QG.Scalar.BlackHoles.Barriers.RadialWaves.TaperThreshold
import QG.Scalar.BlackHoles.Barriers.RadialWaves.StaticProfileSpectrum

/-! The infrared and ultraviolet bounds of the actual free ports. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Barriers

/-- The reflected free port is bounded by a constant times the inverse
frequency above one. The constant depends only on the Lebesgue L¹
norm of the tapered potential. -/
theorem taper_reflection_high_le (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 1 ≤ k) :
    let L := ∫ x, |taperedV d.ζ i x|
    ‖conj (d.B i k)/conj (d.A i k)‖ ≤ (L*Real.exp L)/k := by
  let V := taperedV d.ζ i
  let L := ∫ x, |V x|
  let M (x : ℝ) := |V x| / k
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hV := taperedV_continuous d i (d.valid i hi)
  have hI := taperedV_integrable d i (d.valid i hi)
  have hM := frozenKernel_on hk₀ hV (hV.abs.div_const k) (hI.abs.div_const k)
    (fun x => (div_mul_cancel₀ _ hk₀.ne').symm.le)
  have hL : 0 ≤ L := integral_nonneg (fun x => abs_nonneg (V x))
  have hEq : (∫ x, M x) = L/k := integral_div _ _
  have hC : Real.exp (∫ x, M x) ≤ Real.exp L := by
    rw [hEq,Real.exp_le_exp]
    exact div_le_self hL hk
  have hnorm : ‖d.B i k‖ ≤ (L*Real.exp L)/k := calc
    _ = ‖(frozenExit V k - incidentPair).2‖ := by
      rw [taper_exit d hi hk₀]
      simp [incidentPair]
    _ ≤ ‖frozenExit V k - incidentPair‖ := norm_snd_le _
    _ ≤ (L*Real.exp L)/k := by
      have hzero : (0 : ℂ) ∈ (univ : Set ℂ) := mem_univ _
      unfold frozenExit exitWave
      rw [add_sub_cancel_left]
      calc
        _ ≤ ∫ x, M x * Real.exp L :=
          norm_integral_le_of_norm_le (hM.int.mul_const _) (.of_forall fun x =>
            (hM.bound 0 hzero x _).trans (mul_le_mul_of_nonneg_left
              ((series_norm hM norm_incidentPair hzero x).trans hC) (hM.nonneg x)))
        _ = _ := by rw [integral_mul_const,hEq]; ring
  rw [norm_div,Complex.norm_conj,Complex.norm_conj]
  exact (div_le_self (norm_nonneg _) (taper_A_lower d hi hk₀)).trans hnorm

/-- At each fixed free exterior point, the modes of both incoming ports
are bounded near zero by a constant times `k / sqrt(4πk)`.
For the port from infinity the bound uses the reconstructed incoming
Jost wave, retaining the cancellation of its two asymptotic terms. -/
theorem profileWave_free_threshold_bound (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {p : Plane} (hp : 3*d.D/4 ≤ p.2) :
    ∃ C > (0:ℝ), ∃ ε ∈ Ioc (0:ℝ) 1, ∀ k ∈ Ioc 0 ε, ∀ hole : Bool,
      ‖profileWave d i k hole p‖ ≤ C*k/Real.sqrt (4*Real.pi*k) := by
  let V := taperedV d.ζ i
  let x := tortoise p.2
  let R := ‖thresholdWave V 0 x‖+1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hdata := thresholdWave_data_continuousAt_zero (taperedV_continuous d i (d.valid i hi))
    (taper_thresholdEnvelope_integrable d hi) x
  have hW : ContinuousAt (fun k => thresholdWave V k x) 0 := continuous_fst.continuousAt.comp hdata
  have hN : {k | ‖thresholdWave V k x‖ < R} ∈ 𝓝 (0:ℝ) :=
    hW.norm.tendsto.eventually (gt_mem_nhds (by unfold R; linarith))
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.mp hN
  obtain ⟨C,hC,ε,hε,hbound⟩ := taper_transmission_threshold d hi
  let e := min (δ/2) ε
  refine ⟨C*R,mul_pos hC (zero_lt_one.trans_le hR),e,⟨lt_min (half_pos hδ) hε.1,
    (min_le_right _ _).trans hε.2⟩,?_⟩
  intro k hk hole
  have hk₀ : 0 < k := hk.1
  have hkε : k ∈ Ioc 0 ε := ⟨hk₀,hk.2.trans (min_le_right _ _)⟩
  have hkball : k ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hk₀]
    exact (hk.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hsmall := hbound k hkε
  have hden : 0 ≤ Real.sqrt (4*Real.pi*k) := Real.sqrt_nonneg _
  cases hole
  · have hw := (taper_thresholdWave_eq d hi hk₀ (hkε.2.trans hε.2) x).1
    have hR' : ‖d.χ i k x‖ ≤ R := hw.symm ▸ (hδN hkball).le
    simp only [profileWave,Bool.false_eq_true,ite_false,norm_div,norm_mul,norm_cis,one_mul,
      Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hden]
    refine div_le_div_of_nonneg_right ?_ hden
    rw [div_eq_mul_inv,← norm_inv]
    calc
      _ ≤ R*(C*k) := mul_le_mul hR' hsmall (norm_nonneg _) (zero_le_one.trans hR)
      _ = _ := by ring
  · rw [profileWave_free_hole d hi hk₀ hp,norm_div,norm_mul,norm_cis,
      Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hden,← div_div,one_div,← norm_inv]
    exact div_le_div_of_nonneg_right (hsmall.trans (by
      calc
        _ ≤ (C*k)*R := le_mul_of_one_le_right (mul_nonneg hC.le hk₀.le) hR
        _ = _ := by ring)) hden

end QG.Scalar.Barriers
