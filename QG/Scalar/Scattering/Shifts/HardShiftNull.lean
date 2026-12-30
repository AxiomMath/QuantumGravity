import QG.Scalar.Scattering.Shifts.HardShiftGeometry
import Mathlib.MeasureTheory.Group.Prod

/-! Null-set transfer for the exact shift sampler. The two-body coarea
formula supplies the good spatial totals, and the nonzero jitter slope
preserves the full-measure energy-angle sections at each such total. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

local instance hardShiftPhaseTwoFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem pairSpectral_null {E : Set (Shell 2)} (hE : MeasurableSet E)
    (h : sectorMeasure 2 E = 0) : pairSpectral E = 0 := by
  let C := (2 * Real.pi)^4
  have hC : 0 ≤ C := by positivity
  have hw : Measurable (fun p : Shell 2 => ENNReal.ofReal (onShell p)) := by
    unfold onShell legMeasure
    fun_prop
  have hmono : ∫⁻ p in E, ENNReal.ofReal (onShell p) ∂volume.restrict pairTimelike ≤
      ∫⁻ p in E, ENNReal.ofReal (onShell p) :=
    lintegral_mono' (Measure.restrict_mono Subset.rfl Measure.restrict_le_self) le_rfl
  have hzero : (∫⁻ p in E, ENNReal.ofReal (onShell p) ∂volume.restrict pairTimelike) = 0 := by
    unfold sectorMeasure at h
    rw [withDensity_apply _ hE] at h
    exact le_antisymm (hmono.trans_eq h) bot_le
  rw [pairSpectral, withDensity_apply _ hE]
  simp_rw [show ∀ p : Shell 2, ENNReal.ofReal ((2 * Real.pi)^4 * onShell p) =
    ENNReal.ofReal C * ENNReal.ofReal (onShell p) from fun _ => ENNReal.ofReal_mul hC]
  rw [lintegral_const_mul _ hw, hzero, mul_zero]

private theorem pairSection_ae {E : Set (Shell 2)} (hE : MeasurableSet E)
    (h : sectorMeasure 2 E = 0) :
    ∀ᵐ v ∂(volume : Measure Space3),
      ∀ᵐ z ∂((volume : Measure ℝ).prod phaseTwo),
        ‖v‖ < z.1 → boostedRestPair (z.1, v) z.2 ∉ E := by
  have hp : ∀ᵐ p ∂pairSpectral, p ∉ E := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using pairSpectral_null hE h
  rw [pairSpectral_eq_map, ae_map_iff measurable_boostedRestPair.aemeasurable hE.compl] at hp
  have hh := ae_ae_of_ae_prod hp
  rw [ae_restrict_iff' isOpen_futureCone.measurableSet, Measure.volume_eq_prod] at hh
  have hs := ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hh)
  filter_upwards [hs] with v hv
  have hm : MeasurableSet {z : ℝ × Angle | ‖v‖ < z.1 →
      boostedRestPair (z.1, v) z.2 ∉ E} := by
    let embed : ℝ × Angle → Four × Angle := fun z => ((z.1, v), z.2)
    have hmap : Measurable embed := (measurable_fst.prodMk measurable_const).prodMk measurable_snd
    have hpair : Measurable ((fun z : Four × Angle => boostedRestPair z.1 z.2) ∘ embed) :=
      measurable_boostedRestPair.comp hmap
    have hlt : MeasurableSet {z : ℝ × Angle | ‖v‖ < z.1} :=
      measurableSet_lt measurable_const measurable_fst
    have heq : {z : ℝ × Angle | ‖v‖ < z.1 → boostedRestPair (z.1, v) z.2 ∉ E} =
        {z : ℝ × Angle | ‖v‖ < z.1}ᶜ ∪
          ((fun z : Four × Angle => boostedRestPair z.1 z.2) ∘ embed) ⁻¹' Eᶜ := by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, Function.comp_apply, embed]
      exact imp_iff_not_or
    rw [heq]
    exact hlt.compl.union (hE.compl.preimage hpair)
  apply (ae_prod_iff_ae_ae hm).mpr
  filter_upwards [hv] with e he
  by_cases hcone : ‖v‖ < e
  · exact (he hcone).mono fun n hn _ => hn
  · exact ae_of_all _ (fun _ h => False.elim (hcone h))

private theorem spatialTotalQuasi :
    QuasiMeasurePreserving (fun k : Shell 3 => (total k).2) volume volume := by
  let f : Shell 3 → Space3 × (Space3 × Space3) :=
    fun k => (k 0, (k 1, k 2))
  have hf : MeasurePreserving f volume (volume.prod (volume.prod volume)) := by
    exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow Space3)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) 0)
  have hadd : QuasiMeasurePreserving (fun q : Space3 × Space3 => q.1 + q.2)
      (volume.prod volume) volume := quasiMeasurePreserving_add volume volume
  have hid := (MeasurePreserving.id (volume : Measure Space3)).quasiMeasurePreserving
  have hsum := hadd.comp ((MeasureTheory.QuasiMeasurePreserving.prodMap hid hadd).comp hf.quasiMeasurePreserving)
  convert hsum using 1
  funext k
  simp [total, nullVec, Fin.sum_univ_three, f, add_assoc]

private theorem incoming_eq_boostedRestPair (c : Constants) (k : Shell 3)
    (i : Fin 2) (b : ℝ) (n : Angle) (h : future (shifted c k i b)) :
    incoming c k i b n = boostedRestPair (shifted c k i b) n := by
  have hn : ‖n.val‖ = 1 :=
    by simpa only [Metric.mem_sphere, dist_zero_right] using n.property
  have hm := h.2
  have hleg (j : Fin 2) :
      restLeg (shifted c k i b) n.val j =
        nullVec (opposite (invariantMass (shifted c k i b)) n.val j) := by
    apply Prod.ext
    · fin_cases j <;>
        simp [restLeg, opposite, nullVec, norm_smul, hn, Real.norm_eq_abs, abs_of_pos hm]
    · rfl
  funext j
  rw [incoming, boostedRestPair]
  exact congrArg (fun q => (boostTo (shifted c k i b) q).2) (hleg j)

theorem hardShift_incoming_total (c : Constants) (k : Shell 3) (i : Fin 2)
    (b : ℝ) (n : Angle) (h : future (shifted c k i b)) :
    total (incoming c k i b n) = shifted c k i b := by
  rw [incoming_eq_boostedRestPair c k i b n h]
  apply total_boostedRestPair
  have hpos := Real.sqrt_pos.mp h.2
  rw [minkowski, real_inner_self_eq_norm_sq] at hpos
  exact (sq_lt_sq₀ (norm_nonneg _) h.1.le).mp (by nlinarith only [hpos])

/-- Null-set transfer holds for every invariant two-body null set,
with no measurability restriction on the set. -/
theorem hardShiftMask_pullNull (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (E : Set (Shell 2)) (hE : sectorMeasure 2 E = 0) (i : Fin 2) :
    ∀ᵐ k ∂(volume : Measure (Shell 3)), massShell k → hardShiftMask c B (arguments k) ≠ 0 →
      ∀ᵐ z ∂sampleMeasure, activeSample k z → incoming c k i z.1 z.2 ∉ E := by
  obtain ⟨F, hEF, hF, hF₀⟩ := exists_measurable_superset_of_null hE
  filter_upwards [spatialTotalQuasi.ae (pairSection_ae hF hF₀)] with k hk hs hm
  have hgeometry := (hardShiftMask_geometry c hB hsmall k hs hm).2.2
  let base := energy k - radius k * emissionAngle k i
  let slope := radius k / logFactor c k
  have hlog : 0 < logFactor c k := by unfold logFactor; positivity
  have hrad : 0 < radius k := norm_pos_iff.mpr (hs.1 2)
  have hshift : QuasiMeasurePreserving (fun b : ℝ => base + slope * b) volume volume :=
    (quasiMeasurePreserving_add_left volume base).comp
      (quasiMeasurePreserving_smul volume (div_ne_zero hrad.ne' hlog.ne'))
  have hf := (MeasureTheory.QuasiMeasurePreserving.prodMap hshift
    (MeasurePreserving.id phaseTwo).quasiMeasurePreserving).ae hk
  filter_upwards [hf] with z hz hzActive
  have hfuture := hgeometry i z.1 hzActive.1
  have he : base + slope * z.1 = (shifted c k i z.1).1 := by
    change base + slope * z.1 = base + radius k * z.1 / logFactor c k
    dsimp only [slope]
    ring
  have hc : ‖(shifted c k i z.1).2‖ < (shifted c k i z.1).1 := by
    have hpos := Real.sqrt_pos.mp hfuture.2
    rw [minkowski, real_inner_self_eq_norm_sq] at hpos
    exact (sq_lt_sq₀ (norm_nonneg _) hfuture.1.le).mp (by nlinarith only [hpos])
  change ‖(total k).2‖ < (shifted c k i z.1).1 at hc
  change (‖(total k).2‖ < base + slope * z.1 →
    boostedRestPair (base + slope * z.1, (total k).2) z.2 ∉ F) at hz
  rw [he] at hz
  intro h
  apply hz hc
  rw [show ((shifted c k i z.1).1, (total k).2) = shifted c k i z.1 from rfl,
    ← incoming_eq_boostedRestPair c k i z.1 z.2 hfuture]
  exact hEF h

/-- The physical hard-shift data at any positive lower scale at most
half the mass unit. -/
def hardShiftData (c : Constants) {B : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass / 2) :
    Canonical.HardShift.Data c B where
  small := ⟨hB, by linarith only [hsmall, hB]⟩
  mask := hardShiftMask c B
  smooth := hardShiftMask_smooth c B
  bounds := hardShiftMask_bounds c B
  support := hardShiftMask_support c hB
  interior := hardShiftMask_interior c hB
  geometry := hardShiftMask_geometry c hB hsmall
  pullNull := hardShiftMask_pullNull c hB hsmall

end QG.Scalar.Scattering
