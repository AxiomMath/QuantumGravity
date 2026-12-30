import QG.Scalar.Scattering.Collision.Occupation.PairEnergyWave
import QG.Scalar.Scattering.Collision.Occupation.WeightedMarkPairing
import QG.Scalar.Scattering.PairComparison.PairLiftIntegrability

/-! Transferring the two-body lab-energy normalization to the two packet waves. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal

variable {c : Constants} {x : Realized c}

def pairEnergyNormalizedKernel (M : KernelRS 2 2) : KernelRS 2 2 :=
  fun p q i j => M p q i j / ((total p).1 : ℂ)

theorem measurable_pairEnergyNormalizedKernel {M : KernelRS 2 2}
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j)) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => pairEnergyNormalizedKernel M z.1 z.2 i j) := by
  unfold pairEnergyNormalizedKernel
  refine (hm i j).div (Complex.continuous_ofReal.measurable.comp ?_)
  unfold total nullVec
  fun_prop

private def pairCut (D : ℝ) : Set (Shell 2 × Shell 2) :=
  {z | (total z.1).1 ≤ D ∧ (total z.2).1 ≤ D}

private theorem measurableSet_pairCut (D : ℝ) : MeasurableSet (pairCut D) := by
  have ht : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  exact (measurableSet_le (ht.measurable.comp measurable_fst).fst measurable_const).inter
    (measurableSet_le (ht.measurable.comp measurable_snd).fst measurable_const)

private theorem total_energy_nonneg {r : ℕ} (k : Shell r) : 0 ≤ (total k).1 := by
  simp only [total, Prod.fst_sum, nullVec]
  positivity

private theorem pair_total_energy_pos {k : Shell 2} (hk : massShell k) : 0 < (total k).1 := by
  simp only [total, Fin.sum_univ_two, Prod.fst_add, nullVec]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr (hk.1 0)) (norm_nonneg _)

private theorem pair_energy_le_append (p : Shell 2) {n : ℕ} (k : Shell n) :
    (total p).1 ≤ (freeTotal c.hbar (Fin.append (c.hbar⁻¹ • p) k)).1 := by
  have happend : c.hbar • Fin.append (c.hbar⁻¹ • p) k = Fin.append p (c.hbar • k) := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp only [Pi.smul_apply, Fin.append_left, smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
    · simp only [Pi.smul_apply, Fin.append_right]
  rw [freeTotal_eq_total c, happend, total_append, Prod.fst_add]
  exact le_add_of_nonneg_right (total_energy_nonneg _)

def pairPacketEntry (M : KernelRS 2 2) {n : ℕ} (u v : x.H.E)
    (i j : Spins 2) (z : Modes n × (Shell 2 × Shell 2)) : ℂ :=
  conj (spectator x v z.1.1 z.1.2 z.2.2 j) * M z.2.1 z.2.2 i j *
    spectator x u z.1.1 z.1.2 z.2.1 i

/-- The fixed-energy normalized Cartesian Schur marginals bound each
two-body pairing by the corresponding energy-weighted wave norms. -/
theorem pair_energy_entry_bound (p : Packets x) (M : KernelRS 2 2)
    (hm : ∀ i j, Measurable (fun z : Shell 2 × Shell 2 => M z.1 z.2 i j))
    {n : ℕ} (u v : x.H.E) {D : ℝ} (hu : boundedEnergy x D u) (hv : boundedEnergy x D v)
    (i j : Spins 2) {C E : ℝ}
    (hL : (((p.measure 2 2).restrict (pairCut D)).withDensity
        (fun z => ‖pairEnergyNormalizedKernel M z.1 z.2 i j‖ₑ * ‖jac c z.1‖ₑ ^ 2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤ ENNReal.ofReal C • volume)
    (hR : (((p.measure 2 2).restrict (pairCut D)).withDensity
        (fun z => ‖pairEnergyNormalizedKernel M z.1 z.2 i j‖ₑ * ‖jac c z.2‖ₑ ^ 2)).map
        (fun z => c.hbar⁻¹ • z.2) ≤ ENNReal.ofReal E • volume) :
    let μ := (dm n).prod (p.measure 2 2)
    Integrable (pairPacketEntry M (n := n) u v i j) μ ∧
      ‖∫ z, pairPacketEntry M (n := n) u v i j z ∂μ‖ ≤
        Real.sqrt ((ENNReal.ofReal C).toReal * (∫ z, ‖pairEnergyWave c (x.F.wave (2+n) u) z‖^2
          ∂(dm n).prod (dm 2))) *
        Real.sqrt ((ENNReal.ofReal E).toReal * (∫ z, ‖pairEnergyWave c (x.F.wave (2+n) v) z‖^2
          ∂(dm n).prod (dm 2))) := by
  intro μ
  let ρ := p.measure 2 2
  have hρ := p.coarea 2 2 (by decide) (by decide)
  have : SigmaFinite ρ := conservation_sigmaFinite hρ
  let κ := dm n
  let U := pairCut D
  have hU := measurableSet_pairCut D
  let l (z : Shell 2 × Shell 2) := c.hbar⁻¹ • z.1
  let r (z : Shell 2 × Shell 2) := c.hbar⁻¹ • z.2
  let bL (z : Shell 2 × Shell 2) : Modes 2 := (l z, i)
  let bR (z : Shell 2 × Shell 2) : Modes 2 := (r z, j)
  obtain ⟨hLq, hRq⟩ := ae_shell_projections hρ (local_marginals hρ)
  have hlQ : Measure.QuasiMeasurePreserving l ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hLq
  have hrQ : Measure.QuasiMeasurePreserving r ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hRq
  have hbL : Measure.QuasiMeasurePreserving bL ρ (dm 2) := quasiMeasurePreserving_mk_const_count hlQ i
  have hbR : Measure.QuasiMeasurePreserving bR ρ (dm 2) := quasiMeasurePreserving_mk_const_count hrQ j
  let K (z : Shell 2 × Shell 2) := pairEnergyNormalizedKernel M z.1 z.2 i j
  have hK : Measurable K := measurable_pairEnergyNormalizedKernel hm i j
  let W (z : Shell 2 × Shell 2) := Real.sqrt ‖K z‖
  have hW : Measurable W := Real.continuous_sqrt.measurable.comp hK.norm
  let JL (z : Shell 2 × Shell 2) := |jac c z.1|
  let JR (z : Shell 2 × Shell 2) := |jac c z.2|
  have hJL : Measurable JL := by unfold JL jac; fun_prop
  have hJR : Measurable JR := by unfold JR jac; fun_prop
  let wL : Shell 2 × Shell 2 → ℝ := U.indicator (fun z => W z * JL z)
  let wR : Shell 2 × Shell 2 → ℝ := U.indicator (fun z => W z * JR z)
  have hwL : Measurable wL := (hW.mul hJL).indicator hU
  have hwR : Measurable wR := (hW.mul hJR).indicator hU
  have hweight (s : Shell 2 × Shell 2 → Shell 2) (z : Shell 2 × Shell 2) :
      ENNReal.ofReal ((U.indicator (fun z => W z * |jac c (s z)|) z)^2) =
        U.indicator (fun z => ‖K z‖ₑ * ‖jac c (s z)‖ₑ^2) z := by
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz, indicator_of_mem hz, mul_pow, show (W z)^2 = ‖K z‖ from
        Real.sq_sqrt (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
        ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    · simp [indicator_of_notMem hz]
  have hdL : (ρ.withDensity (fun z => ENNReal.ofReal (wL z ^ 2))).map bL ≤ ENNReal.ofReal C • dm 2 := by
    apply map_mk_const_le_prod_count hlQ.measurable
    rw [show (fun z => ENNReal.ofReal (wL z ^ 2)) =
      U.indicator (fun z => ‖K z‖ₑ * ‖jac c z.1‖ₑ ^ 2) from funext (hweight Prod.fst),
      withDensity_indicator hU]
    exact hL
  have hdR : (ρ.withDensity (fun z => ENNReal.ofReal (wR z ^ 2))).map bR ≤ ENNReal.ofReal E • dm 2 := by
    apply map_mk_const_le_prod_count hrQ.measurable
    rw [show (fun z => ENNReal.ofReal (wR z ^ 2)) =
      U.indicator (fun z => ‖K z‖ₑ * ‖jac c z.2‖ₑ ^ 2) from funext (hweight Prod.snd),
      withDensity_indicator hU]
    exact hR
  let F := pairEnergyWave c (x.F.wave (2+n) u)
  let G := pairEnergyWave c (x.F.wave (2+n) v)
  have hF : MemLp F 2 (κ.prod (dm 2)) := pairEnergyWave_memLp n u hu
  have hG : MemLp G 2 (κ.prod (dm 2)) := pairEnergyWave_memLp n v hv
  let fL : Modes n × (Shell 2 × Shell 2) → ℝ := fun z => wL z.2 * ‖F (z.1, bL z.2)‖
  let fR : Modes n × (Shell 2 × Shell 2) → ℝ := fun z => wR z.2 * ‖G (z.1, bR z.2)‖
  have hw₀ (s : Shell 2 × Shell 2 → Shell 2) (z : Shell 2 × Shell 2) :
      0 ≤ U.indicator (fun z => W z * |jac c (s z)|) z :=
    indicator_nonneg (fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) z
  obtain ⟨hfL, hfLsq⟩ := weighted_measure_wave_sq hbL hwL (hw₀ Prod.fst) ENNReal.ofReal_ne_top hdL hF
  obtain ⟨hfR, hfRsq⟩ := weighted_measure_wave_sq hbR hwR (hw₀ Prod.snd) ENNReal.ofReal_ne_top hdR hG
  let g₀ (z : Modes n × (Shell 2 × Shell 2)) : ℂ :=
    conj ((jac c z.2.2 : ℂ) * G (z.1, bR z.2)) * K z.2 * (jac c z.2.1 : ℂ) * F (z.1, bL z.2)
  let g := (Prod.snd ⁻¹' U).indicator g₀
  have hg : AEStronglyMeasurable g μ := by
    have hl := hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbL)
    have hr := hG.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbR)
    have hjl : Measurable (fun z : Modes n × (Shell 2 × Shell 2) => (jac c z.2.1 : ℂ)) := by unfold jac; fun_prop
    have hjr : Measurable (fun z : Modes n × (Shell 2 × Shell 2) => (jac c z.2.2 : ℂ)) := by unfold jac; fun_prop
    have hkc : AEStronglyMeasurable (fun z : Modes n × (Shell 2 × Shell 2) => K z.2) μ :=
      (hK.comp measurable_snd).aestronglyMeasurable
    have hg₀ : AEStronglyMeasurable g₀ μ :=
      (((hjr.aestronglyMeasurable.mul hr).star.mul hkc).mul hjl.aestronglyMeasurable).mul hl
    exact hg₀.indicator (measurable_snd hU)
  have hfg : pairPacketEntry M (n := n) u v i j =ᵐ[μ] g := by
    have hq := Measure.quasiMeasurePreserving_snd (μ := κ) (ν := ρ)
    have hJoin := ((join_preserving 2 n).comp (Measure.measurePreserving_swap (μ := κ) (ν := dm 2))).quasiMeasurePreserving.comp
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbL)
    have hzero := (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure (Shell (2+n)))) (ν := (Measure.count : Measure (Spins (2+n))))).ae
      ((boundedEnergy_iff D u).mp hu (2+n))
    filter_upwards [hq.ae hρ.1, hJoin.ae hzero] with z hz hz₀
    have hTot : (total z.2.1).1 = (total z.2.2).1 := congrArg Prod.fst hz.2.2
    by_cases hs : z.2 ∈ U
    · have hsL : c.hbar • l z.2 = z.2.1 := by
        unfold l
        rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
      have hsR : c.hbar • r z.2 = z.2.2 := by
        unfold r
        rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
      have hp := pair_total_energy_pos hz.1
      have he :
          ((Real.sqrt (total z.2.1).1 : ℝ) : ℂ) * K z.2 *
            ((Real.sqrt (total z.2.2).1 : ℝ) : ℂ) = M z.2.1 z.2.2 i j := by
        rw [← hTot, mul_right_comm, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt hp.le]
        change ((total z.2.1).1 : ℂ) * (M z.2.1 z.2.2 i j / ((total z.2.1).1 : ℂ)) = _
        field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
      rw [show g z = g₀ z from indicator_of_mem (show z ∈ Prod.snd ⁻¹' U from hs) _, pairPacketEntry, ← he]
      simp only [spectator, invariant, g₀, F, G, pairEnergyWave, bL, bR, hsL, hsR,
        Boson.Removal.join, l, r, map_mul, Complex.conj_ofReal]
      rw [← hTot]
      ring
    · have hh : D < (total z.2.1).1 := by
        apply lt_of_not_ge
        intro hp
        exact hs ⟨hp, hTot ▸ hp⟩
      have hh' : D < (freeTotal c.hbar (Fin.append (l z.2) z.1.1)).1 :=
        hh.trans_le (pair_energy_le_append z.2.1 z.1.1)
      have hzu : x.F.wave (2+n) u (Fin.append (l z.2) z.1.1) = 0 := hz₀ hh'
      rw [show g z = 0 from indicator_of_notMem (show z ∉ Prod.snd ⁻¹' U from hs) _]
      simp [pairPacketEntry, spectator, invariant, ← show l z.2 = c.hbar⁻¹ • z.2.1 from rfl, hzu]
  have hnorm (z) : ‖g z‖ = fL z * fR z := by
    by_cases hz : z.2 ∈ U
    · rw [show g z = g₀ z from indicator_of_mem (show z ∈ Prod.snd ⁻¹' U from hz) _]
      simp only [g₀, fL, fR, wL, wR, indicator_of_mem hz, JL, JR, norm_mul,
        Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      have hw : W z.2 * W z.2 = ‖K z.2‖ := by rw [← pow_two, show W z.2 ^ 2 = ‖K z.2‖
        from Real.sq_sqrt (norm_nonneg _)]
      rw [← hw]
      ring
    · rw [show g z = 0 from indicator_of_notMem (show z ∉ Prod.snd ⁻¹' U from hz) _]
      simp [fL, fR, wL, wR, indicator_of_notMem hz]
  have hiProd : Integrable (fun z => fL z * fR z) μ := (memLp_one_iff_integrable).mp (hfL.mul hfR)
  refine ⟨(hiProd.mono' hg (ae_of_all _ fun z => (hnorm z).le)).congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg]
  calc
    _ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, fL z * fR z ∂μ := integral_congr_ae (ae_of_all _ hnorm)
    _ ≤ Real.sqrt (∫ z, (fL z)^2 ∂μ) * Real.sqrt (∫ z, (fR z)^2 ∂μ) :=
      integral_mul_le_sqrt_integral_sq_mul hfL hfR
        (fun z => mul_nonneg (hw₀ Prod.fst z.2) (norm_nonneg _))
        (fun z => mul_nonneg (hw₀ Prod.snd z.2) (norm_nonneg _))
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hfLsq) (Real.sqrt_le_sqrt hfRsq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end QG.Scalar.Scattering
