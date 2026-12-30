import QG.Scalar.Geometry.Radial.Evolution.RadialADMPhysicalFloor
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
import QG.Scalar.Geometry.Radial.Mesh.RadialStageProbeSelection
import QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
import QG.Scalar.Geometry.Radial.Mesh.RadialProbeFourierRepresentative

/-! The actual native reference has nonzero Fourier scalar mass
and separates from zero at every positive dilation. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson QG.Canonical.BH
open QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (Schedule active r units)

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

open private active_ratio real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_dilation_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
open private amplitude_translated scalar_translate_family_continuous
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem scalarSliceEnergy_eq_zero_of_scalar_ae_zero {y : Amp}
    (h : (fun k => y k sc) =ᵐ[volume] 0) : scalarSliceEnergy y = 0 := by
  have hneg := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae h
  have hpos : position y sc = 0 := by
    funext x
    unfold position inverseReal
    have he : (∫ k, cis ⟪k,x⟫_ℝ * ((y k sc + realMate y k sc) /
        (Real.sqrt 2 * ‖k‖ : ℝ))) = ∫ _ : Space3, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [h, hneg] with k hk hn
      change y k sc = 0 at hk
      change y (-k) sc = 0 at hn
      simp [realMate, hk, hn]
    rw [he]
    simp
  have hvel : velocity y sc = 0 := by
    funext x
    unfold velocity inverseReal
    have he : (∫ k, cis ⟪k,x⟫_ℝ * (-Complex.I * (y k sc - realMate y k sc) /
        Real.sqrt 2)) = ∫ _ : Space3, (0 : ℂ) := by
      apply integral_congr_ae
      filter_upwards [h, hneg] with k hk hn
      change y k sc = 0 at hk
      change y (-k) sc = 0 at hn
      simp [realMate, hk, hn]
    rw [he]
    simp
  simp [scalarSliceEnergy, hpos, hvel, partialD]

private theorem continuation_toAmp_scalar_not_ae_zero (A : Continuation g J) (t : ℝ) :
    ¬ (fun k => toAmp units (A.y t) k sc) =ᵐ[volume] 0 := by
  intro h
  have hAE := (continuation_scalar_reference_fourier A t).2.1
  have hY : (fun k => A.y t k sc) =ᵐ[volume] 0 := by
    filter_upwards [h, hAE] with k hk hEq
    change toAmp units (A.y t) k sc = 0 at hk
    rw [← congrFun hEq sc]
    change Real.sqrt (units.hbar * ‖k‖) • toAmp units (A.y t) k sc = 0
    rw [hk, smul_zero]
  obtain ⟨d, hd, m, hm, hM⟩ := continuation_scalarSliceEnergy_floor A isCompact_singleton
  have hpos := hM t (by simp : t ∈ ({t} : Set ℝ)) (A.y t) (A.lift t).2.1
    (by simpa only [sub_self, xNorm_zero] using hd)
  rw [scalarSliceEnergy_eq_zero_of_scalar_ae_zero hY] at hpos
  exact hm.not_ge hpos

/-- The exact reference has positive scalar Fourier L² mass at every
positive native dilation, at each fixed continuation date. -/
theorem continuation_dilated_scalar_lpNorm_pos (A : Continuation g J) (t : ℝ)
    {L : ℝ} (hL : 0 < L) :
    0 < lpNorm (fun k => (L • dilate L (toAmp units (A.y t))) k sc) 2 volume := by
  let f := toAmp units (A.y t)
  let z := L • dilate L f
  have hf : Amplitude f := (continuation_scalar_reference_fourier A t).1
  have hz : Amplitude z := real_amplitude_smul L (dilate_valid hL hf)
  refine lt_of_le_of_ne lpNorm_nonneg ?_
  intro he
  have hzero := (lpNorm_eq_zero (hz.1 sc) (by norm_num)).mp he.symm
  apply continuation_toAmp_scalar_not_ae_zero A t
  have hinv : L⁻¹ ≠ 0 := inv_ne_zero hL.ne'
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hinv).ae hzero]
    with k hk
  change z (L⁻¹ • k) sc = 0 at hk
  have hn : L * L ^ (3 / 2 : ℝ) ≠ 0 := mul_ne_zero hL.ne' (Real.rpow_pos_of_pos hL _).ne'
  have heq : (↑(L * L ^ (3 / 2 : ℝ)) : ℂ) * f k sc = 0 := by
    simpa only [z, dilate, Pi.smul_apply, Complex.real_smul, smul_smul,
      mul_inv_cancel₀ hL.ne', one_smul, Complex.ofReal_mul, mul_assoc] using hk
  exact (mul_eq_zero.mp heq).resolve_left (Complex.ofReal_ne_zero.mpr hn)

/-- Every positive dilation has a nonzero scalar value at a nonzero frequency. -/
theorem continuation_dilated_scalar_ne_zero (A : Continuation g J) (t : ℝ)
    {L : ℝ} (hL : 0 < L) :
    ∃ k : Space3, k ≠ 0 ∧ (L • dilate L (toAmp units (A.y t))) k sc ≠ 0 := by
  have hp := continuation_dilated_scalar_lpNorm_pos A t hL
  by_contra! h
  have hzero : (fun k => (L • dilate L (toAmp units (A.y t))) k sc) =ᵐ[volume] 0 := by
    filter_upwards [ae_momentum_ne_zero] with k hk
    exact h k hk
  have ha := real_amplitude_smul L (dilate_valid hL (continuation_scalar_reference_fourier A t).1)
  exact hp.ne' ((lpNorm_eq_zero (ha.1 sc) (by norm_num)).mpr hzero)

/-- A nonzero frequency with nonzero scalar amplitude exists in each
actual active native reference. -/
theorem continuation_active_native_scalar_ne_zero (A : Continuation g J) (t R : ℝ) (j : ℕ)
    (hActive : active R j) :
    ∃ k : Space3, k ≠ 0 ∧ native R j (A.y t) k sc ≠ 0 :=
  continuation_dilated_scalar_ne_zero A t
    (lt_of_lt_of_le (by norm_num) (active_ratio R j hActive).1)

private theorem reference_dilation_pos (L : Icc (1 / 4 : ℝ) 4) : 0 < (L : ℝ) :=
  lt_of_lt_of_le (by norm_num) L.property.1

private theorem reference_dilation_valid {w : Amp} (hw : Amplitude w) (L : Icc (1 / 4 : ℝ) 4) :
    Amplitude ((L : ℝ) • dilate L w) :=
  real_amplitude_smul _ (dilate_valid (reference_dilation_pos L) hw)

/-- One finite radial annular list and positive edge separate every native
dilation of the actual continuation at a fixed date, with a factor-four
margin throughout the ratio interval. -/
theorem continuation_select_native_probes (A : Continuation g J) (t : ℝ) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e > (0 : ℝ),
      (∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) ∧
      ∀ L ∈ Icc (1 / 4 : ℝ) 4, 4 * e ≤ probePower p (L • dilate L (toAmp units (A.y t))) := by
  obtain ⟨w, hw, _, hr, hs, he⟩ := continuation_scalar_fourier_representative A t
  let I := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  let z (L : I) : Amp := (L : ℝ) • dilate L (toAmp units (A.y t))
  have hz := reference_dilation_valid (continuation_scalar_reference_fourier A t).1
  have hfAE (L : I) : (fun k => f L k sc) =ᵐ[volume] (fun k => z L k sc) := by
    have hpre := (Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (reference_dilation_pos L).ne').ae he
    filter_upwards [hpre] with k hk
    change w ((L : ℝ) • k) sc = toAmp units (A.y t) ((L : ℝ) • k) sc at hk
    simp only [f, z, dilate, Pi.smul_apply, hk]
  have hfRad (L : I) : radialScalar (f L) := by
    intro k l hkl
    have h : w ((L : ℝ) • k) sc = w ((L : ℝ) • l) sc := hr _ _ (by rw [norm_smul, norm_smul, hkl])
    simp only [f, dilate, Pi.smul_apply, h]
  have hfSmooth (L : I) (k : Space3) (hk : k ≠ 0) (m : ℕ) :
      ContDiffAt ℝ m (fun l => f L l sc) k := by
    have h := (hs ((L : ℝ) • k) (smul_ne_zero (reference_dilation_pos L).ne' hk) m).comp k
      (contDiffAt_id.const_smul (L : ℝ))
    simpa only [f, dilate, Pi.smul_apply, Complex.real_smul, ← mul_assoc, smul_eq_mul,
      Function.comp_apply] using
      h.const_smul (((L : ℝ) : ℂ) * (↑((L : ℝ) ^ (3 / 2 : ℝ)) : ℂ))
  have hfValue (L : I) : ∃ k : Space3, k ≠ 0 ∧ f L k sc ≠ 0 := by
    by_contra! h
    have hzero : (fun k => z L k sc) =ᵐ[volume] 0 := by
      filter_upwards [hfAE L, ae_momentum_ne_zero] with k hk hk₀
      exact hk.symm.trans (h k hk₀)
    exact (continuation_dilated_scalar_lpNorm_pos A t (reference_dilation_pos L)).ne'
      ((lpNorm_eq_zero ((hz L).1 sc) (by norm_num)).mpr hzero)
  obtain ⟨n, p, e, he, hp, hPower⟩ := select_radial_annular_probes_of_smooth f
    (reference_dilation_valid hw) (native_dilation_continuous hw) hfRad hfSmooth hfValue
  refine ⟨n, p, e, he, hp, fun L hL => ?_⟩
  let u : I := ⟨L, hL⟩
  have hq : scalar (f u) =ᵐ[volume] scalar (z u) := by
    filter_upwards [hfAE u] with k hk
    funext i
    cases i <;> simp [scalar, hk]
  have hPowerEq : probePower p (f u) = probePower p (z u) := by
    unfold probePower
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [realFrame_pair_congr (EventuallyEq.rfl (f := p i)) hq]
  exact (hPower u).trans_eq hPowerEq

/-- The same list separates the actual references on all active dyads. -/
theorem continuation_select_active_native_probes (A : Continuation g J) (t : ℝ) :
    ∃ n : ℕ, ∃ p : Fin n → Amp, ∃ e > (0 : ℝ),
      (∀ i, Annular (p i) ∧ scalar (p i) = p i ∧ radialScalar (p i)) ∧
      ∀ R j, active R j → 4 * e ≤ probePower p (native R j (A.y t)) := by
  obtain ⟨n, p, e, he, hp, hPower⟩ := continuation_select_native_probes A t
  exact ⟨n, p, e, he, hp, fun R j hActive => hPower _ (active_ratio R j hActive)⟩

private theorem scalar_componentLp_continuous {ι : Type*} [TopologicalSpace ι]
    {F : ι → Amp} (hF : ∀ u, Amplitude (F u))
    (hc : Continuous (fun u => ampLp (scalar (F u)))) :
    Continuous (fun u => ((hF u).1 sc).toLp (fun k => F u k sc)) := by
  let L : RealFrameFibre →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Component => ℂ) sc
  let C : RealFrameAmbient →L[ℂ] Lp ℂ 2 (volume : Measure Space3) := L.compLpL 2 volume
  have he (u : ι) : C (ampLp (scalar (F u))) = ((hF u).1 sc).toLp (fun k => F u k sc) := by
    apply Lp.ext
    filter_upwards [L.coeFn_compLpL (ampLp (scalar (F u))),
      frameRep_ampLp (amplitude_scalar_part (hF u)), ((hF u).1 sc).coeFn_toLp] with k hC hScalar hLp
    exact hC.trans ((congrFun hScalar sc).trans hLp.symm)
  exact (C.continuous.comp hc).congr he

/-- A fixed stage with the probe-power margin on the reference dilation
interval has common support and normalization margins for inputs near the
reference family placed anywhere in a fixed bounded physical ball. -/
theorem continuation_stage_probe_margins (A : Continuation g J) (t : ℝ)
    {s : Schedule} {j : ℕ} (S : Stage s j) (H₀ : ℝ)
    (hpower : ∀ L ∈ Icc (1 / 4 : ℝ) 4,
      4 * S.edge ≤ probePower S.probe (L • dilate L (toAmp units (A.y t)))) :
    ∃ d > (0 : ℝ), ∃ lower > (0 : ℝ), ∃ H > (0 : ℝ), ∀ z : Amp, Amplitude z →
      (∃ L ∈ Icc (1 / 4 : ℝ) 4, ∃ a ∈ Metric.closedBall (0 : Space3) H₀,
        lpNorm (fun k => z k sc - DS.translate a (L • dilate L (toAmp units (A.y t))) k sc)
          2 volume < d) →
      (Function.support (weight S.probe S.cutoff z) ⊆ Metric.closedBall (0 : Space3) H) ∧
      Integrable (weight S.probe S.cutoff z) ∧
      Integrable (fun y => weight S.probe S.cutoff z y • y) ∧
      lower ≤ normalization S.probe S.cutoff z := by
  let I := Icc (1 / 4 : ℝ) 4
  let B := Metric.closedBall (0 : Space3) H₀
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let w := toAmp units (A.y t)
  let f (L : I) : Amp := (L : ℝ) • dilate L w
  let F (u : I × B) : Amp := DS.translate u.2 (f u.1)
  have hw := (continuation_scalar_reference_fourier A t).1
  have hf (L : I) : Amplitude (f L) := reference_dilation_valid hw L
  have hF (u : I × B) : Amplitude (F u) := amplitude_translated (hf u.1) u.2
  let inc (u : I × B) : I × Space3 := (u.1, u.2)
  have hinc : Continuous inc := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hbase : Continuous (fun L : I => ampLp (scalar (f L))) := native_dilation_continuous (w := w) hw
  have htrans : Continuous (fun u : I × Space3 => ampLp (scalar (DS.translate u.2 (f u.1)))) :=
    scalar_translate_family_continuous (f := f) hf hbase
  have hplaced : Continuous ((fun u : I × Space3 => ampLp (scalar (DS.translate u.2 (f u.1)))) ∘ inc) :=
    htrans.comp hinc
  have hcontAmp : Continuous (fun u : I × B => ampLp (scalar (F u))) :=
    hplaced.congr (fun _ => rfl)
  have hc := scalar_componentLp_continuous (F := F) hF hcontAmp
  have hhit (u : I × B) : ∃ y : Space3, 0 < weight S.probe S.cutoff (F u) y := by
    refine ⟨-(u.2 : Space3), ?_⟩
    have hlarge : 4 * S.edge ≤ probePower S.probe (f u.1) := hpower u.1 u.1.property
    have hplateau : 2 * S.edge ≤ probePower S.probe (f u.1) :=
      (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) S.edgePositive.le).trans hlarge
    change 0 < weight S.probe S.cutoff (DS.translate u.2 (f u.1)) (-(u.2 : Space3))
    rw [stage_weight_one_at_placed_translate S hplateau u.2]
    exact zero_lt_one
  obtain ⟨d, hd, lower, hl, H, hH, hMargins⟩ :=
    stage_probe_margins_of_compact_scalar_family S F hF hc hhit
  refine ⟨d, hd, lower, hl, H, hH, fun z hz ⟨L, hL, a, ha, hn⟩ => hMargins z hz ?_⟩
  let u : I × B := (⟨L, hL⟩, ⟨a, ha⟩)
  exact ⟨u, hn⟩

end QG.Scalar.Geometry
