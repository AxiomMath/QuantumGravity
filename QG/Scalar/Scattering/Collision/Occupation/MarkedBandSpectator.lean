import QG.Scalar.Scattering.Collision.Occupation.MarkedExactMarginal
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkFixedSpectator
import QG.Scalar.Scattering.Collision.Occupation.AddedMarkFixedSpectator
import QG.Scalar.Scattering.LowerClock.LiftIntegrability

/-! Transfer the small-energy incoming row into the physical packet pairings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson.Removal Canonical

variable {c : Constants} {x : Realized c}

theorem energyNormalized_entry_bound_band (A : CollisionData) {n : ℕ} (u v : x.H.E)
    {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v)
    (i : Spins 2) (j : Spins 3) (a : Fin 3) (I J : Axis)
    (hmark : ∀ p q, marked A c false p q i j = (originalMark A c p q a I J : ℂ))
    {C E : ℝ≥0∞} (hC : C ≠ ⊤) (hE : E ≠ ⊤)
    (hL : (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity
      (fun z => ENNReal.ofReal ((energyNormalizedOriginalMark A c z.1
        (z.2 ∘ markedOutputPermutation a) I J)^2) * ‖jac c z.1‖ₑ ^ 2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤ C • volume)
    (hR : (((conservingMeasure 2 3).restrict (pairTripleBranchAt a)).withDensity
      (fun z => ‖jac c z.2‖ₑ ^ 2)).map (fun z => c.hbar⁻¹ • z.2) ≤ E • volume) :
    let μ := (dm n).prod (conservingMeasure 2 3)
    let σ := markedOutputPermutation a
    Integrable (originalMarkPacketEntry A (n := n) u v i j) μ ∧
      ‖∫ z, originalMarkPacketEntry A (n := n) u v i j z ∂μ‖ ≤
        Real.sqrt (C.toReal * (∫ z, ‖hardEnergyWave c 0 1 (x.F.wave (2+n) u) z‖^2
          ∂(dm n).prod (dm 2))) *
        Real.sqrt (E.toReal * (∫ z, ‖hardEnergyWave c (σ 0) (σ 1) (x.F.wave (3+n) v) z‖^2
          ∂(dm n).prod (dm 3))) := by
  intro μ σ
  let ρ := conservingMeasure 2 3
  have : SigmaFinite ρ := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  let κ := dm n
  let l (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.1
  let r (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.2
  let bL (z : Shell 2 × Shell 3) : Modes 2 := (l z, i)
  let bR (z : Shell 2 × Shell 3) : Modes 3 := (r z, j)
  obtain ⟨hLq, hRq⟩ := ae_shell_projections (conservingMeasure_spec 2 3)
    (local_marginals (conservingMeasure_spec 2 3))
  have hlQ : Measure.QuasiMeasurePreserving l ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hLq
  have hrQ : Measure.QuasiMeasurePreserving r ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) (inv_ne_zero c.quantum.ne')).comp hRq
  have hbL : Measure.QuasiMeasurePreserving bL ρ (dm 2) := quasiMeasurePreserving_mk_const_count hlQ i
  have hbR : Measure.QuasiMeasurePreserving bR ρ (dm 3) := quasiMeasurePreserving_mk_const_count hrQ j
  let V := markedLabCut D
  have hV := measurableSet_markedLabCut D
  let U := pairTripleBranchAt a
  have hperm : Measurable (fun z : Shell 2 × Shell 3 => (z.1, z.2 ∘ σ)) := by
    refine measurable_fst.prodMk ?_
    rw [measurable_pi_iff]
    intro l
    exact (measurable_pi_apply (σ l)).comp measurable_snd
  have hU : MeasurableSet U := hperm isOpen_pairTripleBranch.measurableSet
  let K (z : Shell 2 × Shell 3) := energyNormalizedOriginalMark A c z.1 (z.2 ∘ σ) I J
  let JL : Shell 2 × Shell 3 → ℝ := V.indicator (fun z => K z * jac c z.1)
  let JR : Shell 2 × Shell 3 → ℝ := U.indicator (fun z => jac c z.2)
  have hJL : Measurable JL := (((measurable_energyNormalizedOriginalMark A c I J).comp hperm).mul
    (by unfold jac; fun_prop)).indicator hV
  have hJR : Measurable JR := (by unfold jac; fun_prop : Measurable
    (fun z : Shell 2 × Shell 3 => jac c z.2)).indicator hU
  let wL : Shell 2 × Shell 3 → ℝ := fun z => |JL z|
  let wR : Shell 2 × Shell 3 → ℝ := fun z => |JR z|
  have hwL : Measurable wL := hJL.abs
  have hwR : Measurable wR := hJR.abs
  have hWL (z : Shell 2 × Shell 3) :
      ENNReal.ofReal (wL z ^ 2) = V.indicator (fun z => ENNReal.ofReal ((K z)^2) * ‖jac c z.1‖ₑ^2) z := by
    by_cases hz : z ∈ V
    · unfold wL JL
      rw [indicator_of_mem hz, indicator_of_mem hz, sq_abs, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
        ← sq_abs (jac c z.1), ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    · simp [wL, JL, indicator_of_notMem hz]
  have hWR (z : Shell 2 × Shell 3) :
      ENNReal.ofReal (wR z ^ 2) = U.indicator (fun z => ‖jac c z.2‖ₑ ^ 2) z := by
    by_cases hz : z ∈ U
    · unfold wR JR
      rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.norm_eq_abs, ofReal_norm]
    · simp [wR, JR, indicator_of_notMem hz]
  have hdL : (ρ.withDensity (fun z => ENNReal.ofReal (wL z ^ 2))).map bL ≤ C • dm 2 := by
    apply map_mk_const_le_prod_count hlQ.measurable
    rw [show (fun z => ENNReal.ofReal (wL z ^ 2)) =
      V.indicator (fun z => ENNReal.ofReal ((K z)^2) * ‖jac c z.1‖ₑ^2) from funext hWL,
      withDensity_indicator hV]
    exact hL
  have hdR : (ρ.withDensity (fun z => ENNReal.ofReal (wR z ^ 2))).map bR ≤ E • dm 3 := by
    apply map_mk_const_le_prod_count hrQ.measurable
    rw [show (fun z => ENNReal.ofReal (wR z ^ 2)) =
      U.indicator (fun z => ‖jac c z.2‖ₑ ^ 2) from funext hWR, withDensity_indicator hU]
    exact hR
  let F := hardEnergyWave c 0 1 (x.F.wave (2+n) u)
  let G := hardEnergyWave c (σ 0) (σ 1) (x.F.wave (3+n) v)
  have hF : MemLp F 2 (κ.prod (dm 2)) := hardEnergyWave_memLp 0 1 u hD hu
  have hG : MemLp G 2 (κ.prod (dm 3)) := hardEnergyWave_memLp (σ 0) (σ 1) v hD hv
  let fL : Modes n × (Shell 2 × Shell 3) → ℝ := fun z => wL z.2 * ‖F (z.1, bL z.2)‖
  let fR : Modes n × (Shell 2 × Shell 3) → ℝ := fun z => wR z.2 * ‖G (z.1, bR z.2)‖
  obtain ⟨hfL, hfLsq⟩ := weighted_measure_wave_sq hbL hwL (fun _ => abs_nonneg _) hC hdL hF
  obtain ⟨hfR, hfRsq⟩ := weighted_measure_wave_sq hbR hwR (fun _ => abs_nonneg _) hE hdR hG
  let g (z : Modes n × (Shell 2 × Shell 3)) : ℂ :=
    conj ((JR z.2 : ℂ) * G (z.1, bR z.2)) * (JL z.2 : ℂ) * F (z.1, bL z.2)
  have hg : AEStronglyMeasurable g μ := by
    have hl := hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbL)
    have hr := hG.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbR)
    have hJLc : AEStronglyMeasurable (fun z : Modes n × (Shell 2 × Shell 3) => (JL z.2 : ℂ)) μ := (Complex.continuous_ofReal.measurable.comp (hJL.comp measurable_snd)).aestronglyMeasurable
    have hJRc : AEStronglyMeasurable (fun z : Modes n × (Shell 2 × Shell 3) => (JR z.2 : ℂ)) μ := (Complex.continuous_ofReal.measurable.comp (hJR.comp measurable_snd)).aestronglyMeasurable
    exact ((hJRc.mul hr).star.mul hJLc).mul hl
  have hfg : originalMarkPacketEntry A (n := n) u v i j =ᵐ[μ] g := by
    have hq := Measure.quasiMeasurePreserving_snd (μ := κ) (ν := ρ)
    have hk : Measure.QuasiMeasurePreserving (Prod.fst : Modes n → Shell n) κ volume :=
      Measure.quasiMeasurePreserving_fst
    have hzero := ae_all_iff.mpr fun b : Spins n => (QuasiMeasurePreserving.prodMap hk hLq).ae
      (wave_append_activeEnergy_support u (Fin.append i b) hu)
    filter_upwards [hq.ae (ae_originalMark_eq_zero_off_pairTripleBranchAt A c a I J),
      hq.ae (conservingMeasure_spec 2 3).1, hzero] with z hz hc hzu
    by_cases ht : z.2 ∈ V
    · by_cases hs : z.2 ∈ U
      · have htot : total z.2.1 = total (z.2.2 ∘ σ) := by
          simpa only [total_perm] using hc.2.2
        have he := originalMark_eq_energyNormalized_mul A c (future_total_of_massShell hc.1) htot I J
        have he' : originalMark A c z.2.1 z.2.2 a I J =
            K z.2 * (Real.sqrt (hardEnergyProduct z.2.1 0 1) *
              Real.sqrt (hardEnergyProduct z.2.2 (σ 0) (σ 1))) := by
          rw [← originalMark_cyclic_slot A c z.2.1 z.2.2 a I J, he]
          rfl
        have hsL : c.hbar • l z.2 = z.2.1 := by
          unfold l
          rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
        have hsR : c.hbar • r z.2 = z.2.2 := by
          unfold r
          rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
        simp only [originalMarkPacketEntry, hmark, he', spectator, invariant,
          g, JL, JR, indicator_of_mem hs, indicator_of_mem ht, F, G, hardEnergyWave, bL, bR, hsL, hsR,
          Boson.Removal.join, l, r, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
        ring
      · simp [originalMarkPacketEntry, hmark, hz hs, g, JR, indicator_of_notMem hs]
    · have hD' : D < (total z.2.1).1 := lt_of_not_ge ht
      have hzu' : x.F.wave (2+n) u (Fin.append (c.hbar⁻¹ • z.2.1) z.1.1)
          (Fin.append i z.1.2) = 0 := hzu z.1.2 hD'
      simp [originalMarkPacketEntry, hmark, spectator, invariant, hzu',
        g, JL, indicator_of_notMem ht]
  have hnorm (z) : ‖g z‖ = fL z * fR z := by
    simp only [g, fL, fR, wL, wR, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hiProd : Integrable (fun z => fL z * fR z) μ := by
    exact (memLp_one_iff_integrable).mp (hfL.mul hfR)
  refine ⟨(hiProd.mono' hg (ae_of_all _ fun z => (hnorm z).le)).congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg]
  calc
    _ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, fL z * fR z ∂μ := integral_congr_ae (ae_of_all _ hnorm)
    _ ≤ Real.sqrt (∫ z, (fL z)^2 ∂μ) * Real.sqrt (∫ z, (fR z)^2 ∂μ) :=
      integral_mul_le_sqrt_integral_sq_mul hfL hfR (fun _ => by unfold fL wL; positivity)
        (fun _ => by unfold fR wR; positivity)
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hfLsq) (Real.sqrt_le_sqrt hfRsq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem energyNormalized_addedMark_packet_slot_bound_band (A : CollisionData) (hA : A.Rs ≤ 1/2)
    {n : ℕ} (u v : x.H.E)
    {D : ℝ} (hD : 0 ≤ D) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v)
    (i : Spins 2) (j : Spins 3) (a : Fin 3)
    {C E : ℝ≥0∞} (hC : C ≠ ⊤) (hE : E ≠ ⊤)
    (hL : (((conservingMeasure 2 3).restrict (markedLabCut D)).withDensity
      (fun z => ENNReal.ofReal (‖energyNormalizedAddedMark A c z.1 z.2 a i j‖^2) *
        ‖jac c z.1‖ₑ ^ 2)).map
        (fun z => c.hbar⁻¹ • z.1) ≤ C • volume)
    (hR : (((conservingMeasure 2 3).restrict (pairTripleBranchAt a)).withDensity
      (fun z => ‖jac c z.2‖ₑ ^ 2)).map (fun z => c.hbar⁻¹ • z.2) ≤ E • volume) :
    let μ := (dm n).prod (conservingMeasure 2 3)
    let σ := markedOutputPermutation a
    Integrable (addedMarkPacketSlot A (n := n) u v a i j) μ ∧
      ‖∫ z, addedMarkPacketSlot A (n := n) u v a i j z ∂μ‖ ≤
        Real.sqrt (C.toReal * (∫ z, ‖hardEnergyWave c 0 1 (x.F.wave (2+n) u) z‖^2
          ∂(dm n).prod (dm 2))) *
        Real.sqrt (E.toReal * (∫ z, ‖hardEnergyWave c (σ 0) (σ 1) (x.F.wave (3+n) v) z‖^2
          ∂(dm n).prod (dm 3))) := by
  intro μ σ
  let ρ := conservingMeasure 2 3
  have : SigmaFinite ρ := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  let κ := dm n
  let l (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.1
  let r (z : Shell 2 × Shell 3) := c.hbar⁻¹ • z.2
  let bL (z : Shell 2 × Shell 3) : Modes 2 := (l z, i)
  let bR (z : Shell 2 × Shell 3) : Modes 3 := (r z, j)
  obtain ⟨hLq, hRq⟩ := ae_shell_projections (conservingMeasure_spec 2 3)
    (local_marginals (conservingMeasure_spec 2 3))
  have hlQ : Measure.QuasiMeasurePreserving l ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hLq
  have hrQ : Measure.QuasiMeasurePreserving r ρ volume :=
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3)) (inv_ne_zero c.quantum.ne')).comp hRq
  have hbL : Measure.QuasiMeasurePreserving bL ρ (dm 2) := quasiMeasurePreserving_mk_const_count hlQ i
  have hbR : Measure.QuasiMeasurePreserving bR ρ (dm 3) := quasiMeasurePreserving_mk_const_count hrQ j
  let V := markedLabCut D
  have hV := measurableSet_markedLabCut D
  let U := pairTripleBranchAt a
  have hperm : Measurable (fun z : Shell 2 × Shell 3 => (z.1, z.2 ∘ σ)) := by
    refine measurable_fst.prodMk ?_
    rw [measurable_pi_iff]
    intro l
    exact (measurable_pi_apply (σ l)).comp measurable_snd
  have hU : MeasurableSet U := hperm isOpen_pairTripleBranch.measurableSet
  let K (z : Shell 2 × Shell 3) := energyNormalizedAddedMark A c z.1 z.2 a i j
  let JL : Shell 2 × Shell 3 → ℂ := V.indicator (fun z => K z * (jac c z.1 : ℂ))
  let JR : Shell 2 × Shell 3 → ℝ := U.indicator (fun z => jac c z.2)
  have hJL : Measurable JL := ((measurable_energyNormalizedAddedMark A c a i j).mul
    (Complex.continuous_ofReal.measurable.comp (by unfold jac; fun_prop))).indicator hV
  have hJR : Measurable JR := (by unfold jac; fun_prop : Measurable
    (fun z : Shell 2 × Shell 3 => jac c z.2)).indicator hU
  let wL : Shell 2 × Shell 3 → ℝ := fun z => ‖JL z‖
  let wR : Shell 2 × Shell 3 → ℝ := fun z => |JR z|
  have hwL : Measurable wL := hJL.norm
  have hwR : Measurable wR := hJR.abs
  have hWL (z : Shell 2 × Shell 3) :
      ENNReal.ofReal (wL z ^ 2) = V.indicator (fun z => ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2) z := by
    by_cases hz : z ∈ V
    · unfold wL JL
      rw [indicator_of_mem hz, indicator_of_mem hz, norm_mul, Complex.norm_real, mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _)]
      simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · simp [wL, JL, indicator_of_notMem hz]
  have hWR (z : Shell 2 × Shell 3) :
      ENNReal.ofReal (wR z ^ 2) = U.indicator (fun z => ‖jac c z.2‖ₑ ^ 2) z := by
    by_cases hz : z ∈ U
    · unfold wR JR
      rw [indicator_of_mem hz, indicator_of_mem hz, ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.norm_eq_abs, ofReal_norm]
    · simp [wR, JR, indicator_of_notMem hz]
  have hdL : (ρ.withDensity (fun z => ENNReal.ofReal (wL z ^ 2))).map bL ≤ C • dm 2 := by
    apply map_mk_const_le_prod_count hlQ.measurable
    rw [show (fun z => ENNReal.ofReal (wL z ^ 2)) =
      V.indicator (fun z => ENNReal.ofReal (‖K z‖^2) * ‖jac c z.1‖ₑ^2) from funext hWL,
      withDensity_indicator hV]
    exact hL
  have hdR : (ρ.withDensity (fun z => ENNReal.ofReal (wR z ^ 2))).map bR ≤ E • dm 3 := by
    apply map_mk_const_le_prod_count hrQ.measurable
    rw [show (fun z => ENNReal.ofReal (wR z ^ 2)) =
      U.indicator (fun z => ‖jac c z.2‖ₑ ^ 2) from funext hWR, withDensity_indicator hU]
    exact hR
  let F := hardEnergyWave c 0 1 (x.F.wave (2+n) u)
  let G := hardEnergyWave c (σ 0) (σ 1) (x.F.wave (3+n) v)
  have hF : MemLp F 2 (κ.prod (dm 2)) := hardEnergyWave_memLp 0 1 u hD hu
  have hG : MemLp G 2 (κ.prod (dm 3)) := hardEnergyWave_memLp (σ 0) (σ 1) v hD hv
  let fL : Modes n × (Shell 2 × Shell 3) → ℝ := fun z => wL z.2 * ‖F (z.1, bL z.2)‖
  let fR : Modes n × (Shell 2 × Shell 3) → ℝ := fun z => wR z.2 * ‖G (z.1, bR z.2)‖
  obtain ⟨hfL, hfLsq⟩ := weighted_measure_wave_sq hbL hwL (fun _ => norm_nonneg _) hC hdL hF
  obtain ⟨hfR, hfRsq⟩ := weighted_measure_wave_sq hbR hwR (fun _ => abs_nonneg _) hE hdR hG
  let g (z : Modes n × (Shell 2 × Shell 3)) : ℂ :=
    conj ((JR z.2 : ℂ) * G (z.1, bR z.2)) * JL z.2 * F (z.1, bL z.2)
  have hg : AEStronglyMeasurable g μ := by
    have hl := hF.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbL)
    have hr := hG.aestronglyMeasurable.comp_quasiMeasurePreserving
      (QuasiMeasurePreserving.prodMap (MeasurePreserving.id κ).quasiMeasurePreserving hbR)
    have hJLc : AEStronglyMeasurable (fun z : Modes n × (Shell 2 × Shell 3) => JL z.2) μ :=
      (hJL.comp measurable_snd).aestronglyMeasurable
    have hJRc : AEStronglyMeasurable (fun z : Modes n × (Shell 2 × Shell 3) => (JR z.2 : ℂ)) μ := (Complex.continuous_ofReal.measurable.comp (hJR.comp measurable_snd)).aestronglyMeasurable
    exact ((hJRc.mul hr).star.mul hJLc).mul hl
  have hfg : addedMarkPacketSlot A (n := n) u v a i j =ᵐ[μ] g := by
    have hq := Measure.quasiMeasurePreserving_snd (μ := κ) (ν := ρ)
    have hk : Measure.QuasiMeasurePreserving (Prod.fst : Modes n → Shell n) κ volume :=
      Measure.quasiMeasurePreserving_fst
    have hzero := ae_all_iff.mpr fun b : Spins n => (QuasiMeasurePreserving.prodMap hk hLq).ae
      (wave_append_activeEnergy_support u (Fin.append i b) hu)
    filter_upwards [hq.ae (ae_addedMarkSlot_eq_zero_off_branch A c hA a i j),
      hq.ae (conservingMeasure_spec 2 3).1, hzero] with z hz hc hzu
    by_cases ht : z.2 ∈ V
    · by_cases hs : z.2 ∈ U
      · have he := addedMarkSlot_eq_energyNormalized_mul A c hA a i j
          (future_total_of_massShell hc.1) hc.2.2
        have he' : addedMarkSlot A c z.2.1 z.2.2 a i j =
            K z.2 * ((Real.sqrt (hardEnergyProduct z.2.1 0 1) *
              Real.sqrt (hardEnergyProduct z.2.2 (σ 0) (σ 1))) : ℂ) := by
          simpa only [addedMarkEnergyDenominator, Complex.ofReal_mul, K, σ] using he
        have hsL : c.hbar • l z.2 = z.2.1 := by
          unfold l
          rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
        have hsR : c.hbar • r z.2 = z.2.2 := by
          unfold r
          rw [smul_smul, mul_inv_cancel₀ c.quantum.ne', one_smul]
        simp only [addedMarkPacketSlot, he', spectator, invariant,
          g, JL, JR, indicator_of_mem hs, indicator_of_mem ht, F, G, hardEnergyWave, bL, bR, hsL, hsR,
          Boson.Removal.join, l, r, map_mul, Complex.conj_ofReal]
        ring
      · simp [addedMarkPacketSlot, hz hs, g, JR, indicator_of_notMem hs]
    · have hD' : D < (total z.2.1).1 := lt_of_not_ge ht
      have hzu' : x.F.wave (2+n) u (Fin.append (c.hbar⁻¹ • z.2.1) z.1.1)
          (Fin.append i z.1.2) = 0 := hzu z.1.2 hD'
      simp [addedMarkPacketSlot, spectator, invariant, hzu',
        g, JL, indicator_of_notMem ht]
  have hnorm (z) : ‖g z‖ = fL z * fR z := by
    simp only [g, fL, fR, wL, wR, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    ring
  have hiProd : Integrable (fun z => fL z * fR z) μ := by
    exact (memLp_one_iff_integrable).mp (hfL.mul hfR)
  refine ⟨(hiProd.mono' hg (ae_of_all _ fun z => (hnorm z).le)).congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg]
  calc
    _ ≤ ∫ z, ‖g z‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ z, fL z * fR z ∂μ := integral_congr_ae (ae_of_all _ hnorm)
    _ ≤ Real.sqrt (∫ z, (fL z)^2 ∂μ) * Real.sqrt (∫ z, (fR z)^2 ∂μ) :=
      integral_mul_le_sqrt_integral_sq_mul hfL hfR (fun _ => by unfold fL wL; positivity)
        (fun _ => by unfold fR wR; positivity)
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hfLsq) (Real.sqrt_le_sqrt hfRsq)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)


end QG.Scalar.Scattering
