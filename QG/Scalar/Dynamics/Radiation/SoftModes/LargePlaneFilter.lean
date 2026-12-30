import QG.Scalar.Fields.Returns.Laws.RareIntegral
import QG.Scalar.Fields.Newton.Spin.NewtonSpinProduct
import QG.Scalar.Fields.Operators.Frequency
import QG.Boson.PlaneSquare.Geometry
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing

/-! A local plane estimate for removing bounded filters from quadratic terms. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

set_option autoImplicit false

def pulsePlaneWeight (R : ℝ) (z : Space3 × Space3) : ℝ :=
  (closedBall (0 : Space3 × Space3) R).indicator
    (fun w => ∑ i, (Real.sqrt ‖planeTriple w i‖)⁻¹) z

def pulsePlaneProbe (g : Amp) (z : Space3 × Space3) : ℝ :=
  ∑ i, (‖g (planeTriple z i)‖ + ‖g (-planeTriple z i)‖)

def pulseCapNorm (R : ℝ) (g : Amp) : ℝ := normAmp ((closedBall (0 : Space3) R).indicator g)

theorem pulseCapNorm_le {R B : ℝ} {g : Amp} (hg : Amplitude g) {w : Space3 → ℝ}
    (hw : Amplitude (weightedAmp g w)) (hB : 0 ≤ B)
    (hBound : ∀ k ∈ closedBall (0 : Space3) R, |w k| ≤ B) :
    pulseCapNorm R (weightedAmp g w) ≤ B * normAmp g := by
  let I := closedBall (0 : Space3) R
  have hBg := amplitude_smul (B : ℂ) hg
  calc
    _ ≤ normAmp ((B : ℂ) • g) := by
      apply normAmp_le_of_component_le (newton_indicator_amp measurableSet_closedBall hw) hBg
      intro k i
      change ‖I.indicator (weightedAmp g w) k i‖ ≤ ‖(B : ℂ) • g k i‖
      by_cases hk : k ∈ I
      · rw [indicator_of_mem hk]
        change ‖w k • g k i‖ ≤ _
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hBound k hk) (norm_nonneg _)
      · simpa only [indicator_of_notMem hk, Pi.zero_apply, norm_zero] using
          (norm_nonneg ((B : ℂ) • g k i))
    _ = _ := by
      rw [← ampLp_norm hBg, ampLp_smul _ hg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hB, ampLp_norm hg]

private theorem pulsePlane_leg_mem {R : ℝ} (hR : 0 ≤ R) {z : Space3 × Space3}
    (hz : z ∈ closedBall (0 : Space3 × Space3) R) (i : Fin 3) :
    planeTriple z i ∈ closedBall (0 : Space3) (2*R) := by
  have hz' := mem_closedBall_zero_iff.mp hz
  have h₁ := (norm_fst_le z).trans hz'
  have h₂ := (norm_snd_le z).trans hz'
  apply mem_closedBall_zero_iff.mpr
  fin_cases i
  · exact h₁.trans (by linarith)
  · exact h₂.trans (by linarith)
  · change ‖-z.1 - z.2‖ ≤ 2*R
    exact (norm_sub_le _ _).trans (by rw [norm_neg]; linarith)

private theorem pulsePlane_marginal {R : ℝ} (hR : 0 ≤ R) (i : Fin 3)
    {g : Space3 → ℝ} (hg : Integrable g) (hg₀ : ∀ k, 0 ≤ g k) :
    let f := (closedBall (0 : Space3 × Space3) R).indicator (fun z => g (planeTriple z i))
    Integrable f ∧ (∫ z, f z) ≤ volume.real (closedBall (0 : Space3) (2*R)) * (∫ k, g k) := by
  intro f
  let I := (closedBall (0 : Space3) (2*R)).indicator (fun _ => (1 : ℝ))
  obtain ⟨j,hj⟩ := exists_ne i
  let T (z : Space3 × Space3) := (planeTriple z i, planeTriple z j)
  have hT : MeasurePreserving T volume volume := plane_pair i j hj.symm
  have hI : Integrable I :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  let G (z : Space3 × Space3) := g z.1 * I z.2
  have hG : Integrable G := by
    rw [Measure.volume_eq_prod]
    exact hg.mul_prod hI
  have hGT := (hT.integrable_comp hG.aestronglyMeasurable).mpr hG
  have hLe (z : Space3 × Space3) : f z ≤ G (T z) := by
    by_cases hz : z ∈ closedBall (0 : Space3 × Space3) R
    · simp only [f, indicator_of_mem hz, T, G, I, indicator_of_mem (pulsePlane_leg_mem hR hz j),
        mul_one, le_rfl]
    · simp only [f, indicator_of_notMem hz, T, G]
      exact mul_nonneg (hg₀ _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hf₀ (z : Space3 × Space3) : 0 ≤ f z := indicator_nonneg (fun z _ => hg₀ _) _
  have hfm : AEStronglyMeasurable f volume :=
    (hg.aemeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving i)).aestronglyMeasurable.indicator
      measurableSet_closedBall
  have hf : Integrable f := hGT.mono' hfm (.of_forall fun z => by
    rw [Real.norm_of_nonneg (hf₀ z)]
    exact hLe z)
  refine ⟨hf, (integral_mono hf hGT hLe).trans_eq ?_⟩
  calc
    _ = ∫ z, G z :=
      (integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hG.aestronglyMeasurable)).symm.trans
        (by rw [hT.map_eq])
    _ = _ := by
      rw [Measure.volume_eq_prod]
      change (∫ z, g z.1 * I z.2 ∂(volume.prod volume)) = _
      rw [integral_prod_mul, mul_comm (∫ k, g k)]
      congr 1
      dsimp only [I]
      rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_one]

private theorem pulsePlaneWeight_nonneg (R : ℝ) (z : Space3 × Space3) :
    0 ≤ pulsePlaneWeight R z :=
  indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) _

private theorem pulsePlaneWeight_memLp {R : ℝ} (hR : 0 ≤ R) :
    MemLp (pulsePlaneWeight R) 2 volume := by
  let I := closedBall (0 : Space3 × Space3) R
  let f (i : Fin 3) := I.indicator (fun z => (Real.sqrt ‖planeTriple z i‖)⁻¹)
  let g := (ball (0 : Space3) (2*R+1)).indicator (fun k => ‖k‖⁻¹)
  have hg : Integrable g := by
    apply IntegrableOn.integrable_indicator _ measurableSet_ball
    apply integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [Space3]) (by norm_num [Space3]) _ (by fun_prop)
    exact .of_forall fun k => by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), Real.rpow_neg_one, one_mul]
  have hg₀ (k : Space3) : 0 ≤ g k := indicator_nonneg (fun k _ => inv_nonneg.mpr (norm_nonneg k)) _
  have hf (i : Fin 3) : MemLp (f i) 2 volume := by
    have hm : Measurable (f i) := by
      dsimp only [f]
      exact (Real.continuous_sqrt.measurable.comp
        (plane_leg_quasiMeasurePreserving i).measurable.norm).inv.indicator measurableSet_closedBall
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    apply (pulsePlane_marginal hR i hg hg₀).1.congr
    refine .of_forall fun z => ?_
    change I.indicator (fun z => g (planeTriple z i)) z = f i z ^ 2
    by_cases hz : z ∈ I
    · have hk : planeTriple z i ∈ ball (0 : Space3) (2*R+1) :=
        mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp (pulsePlane_leg_mem hR hz i))
          (by linarith))
      simp only [f, g, indicator_of_mem hz, indicator_of_mem hk, inv_pow, Real.sq_sqrt (norm_nonneg _)]
    · simp only [f, indicator_of_notMem hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  apply (memLp_finsetSum Finset.univ (fun i _ => hf i)).ae_eq
  refine .of_forall fun z => ?_
  change (∑ i, f i z) = I.indicator (fun w => ∑ i, (Real.sqrt ‖planeTriple w i‖)⁻¹) z
  by_cases hz : z ∈ I <;> simp [f, hz]

private theorem pulseFibre_sq_integral {g : Amp} (hg : Amplitude g) :
    Integrable (fun k => ‖g k‖ ^ 2) ∧ (∫ k, ‖g k‖ ^ 2) ≤ normAmp g ^ 2 := by
  have hm : AEMeasurable g volume := .of_eval fun i => (hg.1 i).aemeasurable
  have hSq : Integrable (ScalarModel.sq g) := integrable_finsetSum Finset.univ
    (fun i _ => (hg.1 i).integrable_norm_pow (by decide : 2 ≠ 0))
  have hLe (k : Space3) : ‖g k‖ ^ 2 ≤ ScalarModel.sq g k := by
    have h₀ : 0 ≤ ScalarModel.sq g k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn : ‖g k‖ ≤ Real.sqrt (ScalarModel.sq g k) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt h₀]
        exact Finset.single_le_sum (f := fun b => ‖g k b‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt h₀)
  have hi : Integrable (fun k => ‖g k‖ ^ 2) := hSq.mono' (hm.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun k => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hLe k)
  refine ⟨hi, (integral_mono hi hSq hLe).trans_eq ?_⟩
  have h : pairAmp g g = ((∫ k, ScalarModel.sq g k : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [ScalarModel.sq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [pair_norm_sq hg, ← Complex.ofReal_pow] at h
  exact (Complex.ofReal_injective h).symm

private def pulsePlaneProbeLeg (R : ℝ) (g : Amp) (i : Fin 3) (neg : Bool)
    (z : Space3 × Space3) : ℝ :=
  (closedBall (0 : Space3 × Space3) R).indicator
    (fun z => ‖g (if neg then -planeTriple z i else planeTriple z i)‖) z

private theorem pulsePlaneProbeLeg_nonneg (R : ℝ) (g : Amp) (i : Fin 3) (neg : Bool)
    (z : Space3 × Space3) : 0 ≤ pulsePlaneProbeLeg R g i neg z :=
  indicator_nonneg (fun _ _ => norm_nonneg _) _

private theorem pulsePlaneProbeLeg_bound {R : ℝ} (hR : 0 ≤ R) {g : Amp} (hg : Amplitude g)
    (i : Fin 3) (neg : Bool) :
    MemLp (pulsePlaneProbeLeg R g i neg) 2 volume ∧
      (∫ z, (pulsePlaneProbeLeg R g i neg z)^2) ≤
        volume.real (closedBall (0 : Space3) (2*R)) * pulseCapNorm (2*R) g ^ 2 := by
  let I := closedBall (0 : Space3) (2*R)
  let G := I.indicator g
  let T (k : Space3) := if neg then -k else k
  have hT : MeasurePreserving T volume volume := by
    cases neg
    · exact MeasurePreserving.id volume
    · exact Measure.measurePreserving_neg volume
  obtain ⟨hSq,hB⟩ := pulseFibre_sq_integral (newton_indicator_amp measurableSet_closedBall hg : Amplitude G)
  let k (x : Space3) := ‖G (T x)‖ ^ 2
  have hk : Integrable k := (hT.integrable_comp hSq.aestronglyMeasurable).mpr hSq
  have hkB : (∫ x, k x) ≤ pulseCapNorm (2*R) g ^ 2 := by
    calc
      _ = ∫ x, ‖G x‖ ^ 2 ∂Measure.map T volume :=
        (integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hSq.aestronglyMeasurable)).symm
      _ ≤ _ := by
        rw [hT.map_eq]
        exact hB
  obtain ⟨hJ,hJB⟩ := pulsePlane_marginal hR i hk (fun k => sq_nonneg _)
  have hEq (z : Space3 × Space3) : pulsePlaneProbeLeg R g i neg z ^ 2 =
      (closedBall (0 : Space3 × Space3) R).indicator (fun z => k (planeTriple z i)) z := by
    by_cases hz : z ∈ closedBall (0 : Space3 × Space3) R
    · have hx : T (planeTriple z i) ∈ I := by
        have h := pulsePlane_leg_mem hR hz i
        cases neg <;> simpa [T, I, mem_closedBall_zero_iff] using h
      rw [pulsePlaneProbeLeg, indicator_of_mem hz, indicator_of_mem hz]
      change ‖g (T (planeTriple z i))‖ ^ 2 = ‖G (T (planeTriple z i))‖ ^ 2
      dsimp only [G]
      rw [indicator_of_mem hx]
    · simp [pulsePlaneProbeLeg, hz]
  have hM : AEStronglyMeasurable (pulsePlaneProbeLeg R g i neg) volume := by
    have hm : AEMeasurable (fun x => ‖g x‖) volume :=
      (AEMeasurable.of_eval fun i => (hg.1 i).aemeasurable).norm
    exact ((hm.comp_quasiMeasurePreserving
      (hT.quasiMeasurePreserving.comp (plane_leg_quasiMeasurePreserving i))).aestronglyMeasurable).indicator
        measurableSet_closedBall
  refine ⟨(memLp_two_iff_integrable_sq hM).mpr (hJ.congr (.of_forall fun z => (hEq z).symm)), ?_⟩
  simp_rw [hEq]
  exact hJB.trans (mul_le_mul_of_nonneg_left hkB ENNReal.toReal_nonneg)

set_option maxHeartbeats 1000000 in
/-- On a bounded momentum plane, the bounded filters may be removed with one
error tending to zero uniformly for all probes at the local amplitude norm. -/
theorem pulsePlaneFilter {R : ℝ} (hR : 0 < R)
    (χ : ℝ → Space3 × Space3 → ℝ) (hχ : ∀ L, Measurable (χ L))
    (hBound : ∀ L z, ‖χ L z‖ ≤ 1)
    (hLim : ∀ L : ℕ → ℝ, Tendsto L atTop atTop →
      ∀ᵐ z ∂volume, Tendsto (fun n => χ (L n) z) atTop (𝓝 1)) :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ L, 0 ≤ ε L ∧ ∀ g, Amplitude g →
      let f (z : Space3 × Space3) := ‖χ L z - 1‖ * pulsePlaneWeight R z * pulsePlaneProbe g z
      Integrable f ∧ (∫ z, f z) ≤ ε L * pulseCapNorm (2*R) g := by
  let W := pulsePlaneWeight R
  let A (L : ℝ) (z : Space3 × Space3) := ‖χ L z - 1‖ * W z
  let s (L : ℝ) := Real.sqrt (∫ z, (A L z)^2)
  let C := Real.sqrt (volume.real (closedBall (0 : Space3) (2*R)))
  let ε (L : ℝ) := 6 * C * s L
  have hW : MemLp W 2 volume := pulsePlaneWeight_memLp hR.le
  have hW₀ (z : Space3 × Space3) : 0 ≤ W z := pulsePlaneWeight_nonneg R z
  have hA₀ (L : ℝ) (z : Space3 × Space3) : 0 ≤ A L z := mul_nonneg (norm_nonneg _) (hW₀ z)
  have hAM (L : ℝ) : AEStronglyMeasurable (A L) volume :=
    ((hχ L).sub measurable_const).norm.aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hA (L : ℝ) (z : Space3 × Space3) : A L z ≤ 2 * W z := by
    apply mul_le_mul_of_nonneg_right _ (hW₀ z)
    calc
      _ ≤ ‖χ L z‖ + ‖(1:ℝ)‖ := norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hBound L z]
  have hALp (L : ℝ) : MemLp (A L) 2 volume := (hW.const_mul 2).mono (hAM L)
    (.of_forall fun z => by
      change ‖A L z‖ ≤ ‖2 * W z‖
      rw [Real.norm_of_nonneg (hA₀ L z), Real.norm_of_nonneg (mul_nonneg zero_le_two (hW₀ z))]
      exact hA L z)
  have hs : Tendsto s atTop (𝓝 0) := by
    apply tendsto_iff_seq_tendsto.mpr
    intro L hL
    have hPt : ∀ᵐ z ∂volume, Tendsto (fun n => A (L n) z ^ 2) atTop (𝓝 0) := by
      filter_upwards [hLim L hL] with z hz
      have hN : Tendsto (fun n => ‖χ (L n) z - 1‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using
          (hz.sub (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from tendsto_const_nhds)).norm
      simpa only [A, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (hN.mul (show Tendsto (fun _ : ℕ => W z) atTop (𝓝 (W z)) from tendsto_const_nhds)).pow 2
    have hI : Integrable (fun z => 4 * (W z)^2) :=
      ((memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW).const_mul 4
    have hDom (n : ℕ) : ∀ᵐ z ∂volume, ‖A (L n) z ^ 2‖ ≤ 4 * (W z)^2 := .of_forall fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← show (2:ℝ)^2 = 4 by norm_num, ← mul_pow]
      exact pow_le_pow_left₀ (hA₀ _ _) (hA _ _) 2
    have hD := tendsto_integral_of_dominated_convergence _ (fun n => (hAM (L n)).pow 2) hI hDom hPt
    change Tendsto (fun n => s (L n)) atTop (𝓝 0)
    simpa only [Pi.pow_apply, integral_zero, Real.sqrt_zero, s] using hD.sqrt
  refine ⟨ε, by simpa only [ε, mul_zero] using hs.const_mul (6*C), fun L =>
    ⟨by dsimp only [ε,C,s]; positivity, fun g hg => ?_⟩⟩
  let F (i : Fin 3) (neg : Bool) (z : Space3 × Space3) := A L z * pulsePlaneProbeLeg R g i neg z
  have hTerm (i : Fin 3) (neg : Bool) : Integrable (F i neg) ∧
      (∫ z, F i neg z) ≤ s L * (C * pulseCapNorm (2*R) g) := by
    obtain ⟨hM,hB⟩ := pulsePlaneProbeLeg_bound hR.le hg i neg
    refine ⟨(hALp L).integrable_mul hM, ?_⟩
    have hC := integral_mul_le_sqrt_integral_sq_mul (hALp L) hM
      (hA₀ L) (pulsePlaneProbeLeg_nonneg R g i neg)
    apply hC.trans
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ Real.sqrt (volume.real (closedBall (0 : Space3) (2*R)) * pulseCapNorm (2*R) g ^ 2) :=
        Real.sqrt_le_sqrt hB
      _ = _ := by
        have hVol : 0 ≤ volume.real (closedBall (0 : Space3) (2*R)) := ENNReal.toReal_nonneg
        have hCap : 0 ≤ pulseCapNorm (2*R) g := Real.sqrt_nonneg _
        rw [Real.sqrt_mul hVol, Real.sqrt_sq hCap]
  have hF (z : Space3 × Space3) : A L z * pulsePlaneProbe g z =
      ∑ i, (F i false z + F i true z) := by
    by_cases hz : z ∈ closedBall (0 : Space3 × Space3) R
    · simp [pulsePlaneProbe, F, pulsePlaneProbeLeg, indicator_of_mem hz, Finset.mul_sum, mul_add]
    · simp [F, A, W, pulsePlaneWeight, pulsePlaneProbeLeg, hz]
  simp_rw [show (fun z => ‖χ L z - 1‖ * pulsePlaneWeight R z * pulsePlaneProbe g z) =
      (fun z => A L z * pulsePlaneProbe g z) from rfl, hF]
  refine ⟨integrable_finsetSum _ (fun i _ => (hTerm i false).1.add (hTerm i true).1), ?_⟩
  calc
    _ = ∑ i, ∫ z, (F i false z + F i true z) :=
      integral_finsetSum Finset.univ (f := fun i z => F i false z + F i true z)
        (fun i _ => (hTerm i false).1.add (hTerm i true).1)
    _ ≤ ∑ _ : Fin 3, (s L * (C * pulseCapNorm (2*R) g) + s L * (C * pulseCapNorm (2*R) g)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_add (hTerm i false).1 (hTerm i true).1]
      exact add_le_add (hTerm i false).2 (hTerm i true).2
    _ = _ := by
      simp only [ε, Fin.sum_univ_three]
      ring

end QG.Scalar.Dynamics.Radiation
