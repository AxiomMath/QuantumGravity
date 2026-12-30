import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellFourier

/-! Exact zero-time matrix elements of the bounded Cartesian rows. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set Metric
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellFrame
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre
open private trialIncomingChart trialIncomingChart_preserving trialShellSnoc from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow

private theorem atSpatial_waveVectorChart (c : Constants) (m : ℕ) (P : Space3) (k : Shell m) :
    atSpatial c P k = trialWaveVectorChart m (c.hbar⁻¹ • P,k) := by
  rw [atSpatial_eq_snoc]
  rfl

private theorem trialWaveVector_toSpatial_measurePreserving (c : Constants) :
    MeasurePreserving (c.hbar • · : Space3 → Space3) volume (trialSpatialMeasure c) := by
  refine ⟨measurable_const_smul _, ?_⟩
  rw [map_addHaar_smul volume c.quantum.ne', trialSpatialMeasure, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.mpr (pow_pos c.quantum _))]

private theorem trialCartesian_test_integrable {m n : ℕ} {R : ℝ}
    (hR : 0 ≤ R) {K : Shell (m+1) × Shell ((n+1)+1) → ℂ}
    (hKc : Continuous K)
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {u : Shell ((n+1)+1) → ℂ} {v : Shell (m+1) → ℂ} (hu : Continuous u) (hv : Continuous v)
    (c : Constants) :
    Integrable (fun z : Space3 × (Shell m × Shell (n+1)) =>
      conj (v (atSpatial c z.1 z.2.1)) * K (atSpatial c z.1 z.2.1,atSpatial c z.1 z.2.2) *
        u (atSpatial c z.1 z.2.2))
      ((trialSpatialMeasure c).prod ((volume : Measure (Shell m)).prod (volume : Measure (Shell (n+1))))) := by
  have hchart (j : ℕ) : Continuous (fun z : Space3 × Shell j => atSpatial c z.1 z.2) := by
    simp only [atSpatial_eq_snoc]
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · fun_prop
    · fun_prop
  have hcOut : Continuous (fun z : Space3 × (Shell m × Shell (n+1)) =>
      atSpatial c z.1 z.2.1) := (hchart m).comp (continuous_fst.prodMk continuous_snd.fst)
  have hcIn : Continuous (fun z : Space3 × (Shell m × Shell (n+1)) =>
      atSpatial c z.1 z.2.2) := (hchart (n+1)).comp (continuous_fst.prodMk continuous_snd.snd)
  let G (z : Space3 × (Shell m × Shell (n+1))) :=
    conj (v (atSpatial c z.1 z.2.1)) * K (atSpatial c z.1 z.2.1,atSpatial c z.1 z.2.2) *
      u (atSpatial c z.1 z.2.2)
  have hGc : Continuous G := by
    unfold G
    exact ((Complex.continuous_conj.comp (hv.comp hcOut)).mul (hKc.comp (hcOut.prodMk hcIn))).mul
      (hu.comp hcIn)
  have hGs : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact ((isCompact_closedBall 0 (c.hbar * (m+1) * R)).prod
      ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)))
    intro z hz
    have hne : K (atSpatial c z.1 z.2.1,atSpatial c z.1 z.2.2) ≠ 0 :=
      fun hh => hz (by simp [G, hh])
    have h := hK hne
    have ht : c.hbar • (∑ i, atSpatial c z.1 z.2.1 i) = z.1 := by
      have he := total_atSpatial c z.1 z.2.1
      simpa only [total, Prod.snd_sum, nullVec, Pi.smul_apply, Finset.smul_sum] using he
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right, ← ht, norm_smul, Real.norm_of_nonneg c.quantum.le]
      have hs := (norm_sum_le (Finset.univ : Finset (Fin (m+1))) _).trans (Finset.sum_le_sum fun i _ => h.1 i)
      exact (mul_le_mul_of_nonneg_left hs c.quantum.le).trans_eq (by simp; ring)
    · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
      intro i
      simpa only [atSpatial_eq_snoc, Fin.snoc_castSucc] using h.1 i.castSucc
    · rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
      intro i
      simpa only [atSpatial_eq_snoc, Fin.snoc_castSucc] using h.2 i.castSucc
  have : IsFiniteMeasureOnCompacts (trialSpatialMeasure c) := by
    refine ⟨fun K hK => ?_⟩
    rw [trialSpatialMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top
  have : SFinite (volume : Measure (Shell m)) := inferInstanceAs (SFinite (volume : Measure (Fin m → Space3)))
  have : SFinite (volume : Measure (Shell (n+1))) := inferInstanceAs (SFinite (volume : Measure (Fin (n+1) → Space3)))
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell m)) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin m → Space3)))
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell (n+1))) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin (n+1) → Space3)))
  exact hGc.integrable_of_hasCompactSupport hGs

/-- A zero-time Cartesian row has the common-wave-vector pairing used
by the position average. All remaining legs use Lebesgue measure. -/
theorem spatialTrialCartesianRow_pairing (c : Constants) {m n : ℕ} {R C : ℝ}
    {K : Shell (m+1) × Shell ((n+1)+1) → ℂ} (hR : 0 ≤ R) (hKc : Continuous K)
    (hC : ∀ z, ‖K z‖ ≤ C)
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {u : Shell ((n+1)+1) → ℂ} {v : Shell (m+1) → ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume) :
    ⟪hv₂.toLp, spatialTrialCartesianRow c hR hKc.measurable hC hK 0 hu₂.toLp⟫_ℂ =
      ∫ z : Space3 × (Shell m × Shell (n+1)),
        conj (v (trialWaveVectorChart m (z.1,z.2.1))) *
          K (trialWaveVectorChart m (z.1,z.2.1),trialWaveVectorChart (n+1) (z.1,z.2.2)) *
          u (trialWaveVectorChart (n+1) (z.1,z.2.2)) := by
  let F (z : Space3 × (Shell m × Shell (n+1))) := conj (v (atSpatial c z.1 z.2.1)) *
    K (atSpatial c z.1 z.2.1,atSpatial c z.1 z.2.2) * u (atSpatial c z.1 z.2.2)
  let νm : Measure (Shell m) := volume
  let νn : Measure (Shell (n+1)) := volume
  let σ := trialSpatialMeasure c
  have hFi : Integrable F (σ.prod (νm.prod νn)) := trialCartesian_test_integrable hR hKc hK hu hv c
  have hvu := (trialSpatialChart_measurePreserving c m).quasiMeasurePreserving.ae hv₂.coeFn_toLp
  have hv' := (trialSpatialLp_ae_eq c m hv₂.toLp).trans hvu
  have hu' := (trialIncomingChart_preserving c n).quasiMeasurePreserving.ae hu₂.coeFn_toLp
  have he := spatialTrialCartesianRow_ae_eq c hR hKc.measurable hC hK 0 hu₂.toLp
  have : SFinite νn := inferInstanceAs (SFinite (volume : Measure (Fin (n+1) → Space3)))
  have : SFinite νm := inferInstanceAs (SFinite (volume : Measure (Fin m → Space3)))
  calc
    _ = ∫ y : Space3 × Shell m, ∫ z : Shell (n+1), F (y.1,y.2,z) ∂νn ∂σ.prod νm := by
      rw [← (trialSpatialLp c m).inner_map_map, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv', he, (quasiMeasurePreserving_fst (ν := νm)).ae (ae_ae_of_ae_prod hu')] with y h1 h2 h3
      rw [RCLike.inner_apply, h1, h2, ← integral_mul_const,
        ← (shell_snoc_volume_preserving n).integral_comp (trialShellSnoc n).measurableEmbedding]
      apply integral_congr_ae
      filter_upwards [h3] with z hz
      change (⇑(hu₂.toLp) : Shell ((n+1)+1) → ℂ) (atSpatial c y.1 (Fin.snoc z.1 z.2)) = u (atSpatial c y.1 (Fin.snoc z.1 z.2)) at hz
      simp [F, hz, forward, mul_left_comm, mul_comm, trialSpatialChart]
    _ = ∫ z, F z ∂σ.prod (νm.prod νn) := by
      let e : (Space3 × Shell m) × Shell (n+1) ≃ᵐ Space3 × (Shell m × Shell (n+1)) :=
        MeasurableEquiv.prodAssoc
      have hp := measurePreserving_prodAssoc σ νm νn
      rw [← hp.integral_comp e.measurableEmbedding F]
      exact (integral_prod (F ∘ e) (hp.integrable_comp_of_integrable hFi)).symm
    _ = _ := by
      let f (z : Space3 × (Shell m × Shell (n+1))) := (c.hbar • z.1,z.2)
      have hf := (trialWaveVector_toSpatial_measurePreserving c).prod (MeasurePreserving.id (νm.prod νn))
      have hme : MeasurableEmbedding f :=
        ((Homeomorph.smulOfNeZero c.hbar c.quantum.ne').measurableEmbedding.prodMap (MeasurableEquiv.refl _).measurableEmbedding)
      rw [← hf.integral_comp hme F]
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by simp [F, atSpatial_waveVectorChart, inv_smul_smul₀ c.quantum.ne']

end QG.Scalar.Scattering
