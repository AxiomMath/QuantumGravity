import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateExterior
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeProbeBudget
import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshReference

/-! Uniform aperture margins for fixed annular probes on the fitted
energy gate. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (Schedule r units)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet NativeAperture
open NativeCoefficientPlacedCover (native_scalar_L2_mismatch_eq)
open NativeAntiWickCoherent (label)
open NativeMeshInputSymbol (projectCoefficients)
open private continuation_scalar_ampLp_continuous
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeProbeBudget
open private scalar_L2_eq_dist normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private real_amplitude_smul from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_amplitude_scalar from QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
open private scalar_componentLp_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialStageActualProbe
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution
open private gateRatio_pos from QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh
open private activationExterior_probe_clearance from QG.Scalar.Fields.Energy.Traces.RegularEnergyActivationExterior
open private scalar_probe_pair_integral from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private regularEnergy_translate_sub from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsTranslation
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

set_option maxHeartbeats 1400000

private theorem gateReference_dilation_continuous {w : Amp} (hw : Amplitude w)
    {H : ℝ} (hH : 1 ≤ H) :
    Continuous (fun L : Icc H⁻¹ H => ampLp (scalar ((L : ℝ) • dilate L w))) := by
  let e (L : Icc H⁻¹ H) : Ioi (0 : ℝ) := ⟨L, gateRatio_pos hH L.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hD := (ampLp_dilate_continuous (amplitude_scalar_part hw)).comp he
  have hScale : Continuous (fun L : Icc H⁻¹ H => ((L : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  refine (hScale.smul hD).congr fun L => ?_
  rw [native_amplitude_scalar w (L : ℝ), ← Complex.coe_smul,
    ampLp_smul _ (dilate_valid (e L).property (amplitude_scalar_part hw))]
  rfl

private theorem gateReference_scalar_continuous
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} (A : Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H) :
    Continuous (fun p : I × Icc H⁻¹ H =>
      ampLp (scalar ((p.2 : ℝ) • dilate p.2 (toAmp units (A.y p.1))))) := by
  let B := Icc H⁻¹ H
  let w (t : I) := toAmp units (A.y t)
  let f (t : I) (L : B) : Amp := (L : ℝ) • dilate L (w t)
  let G (t : I) (L : B) := ampLp (scalar (f t L))
  change Continuous (fun p : I × B => G p.1 p.2)
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hw (t : I) : Amplitude (w t) := (A.lift t).2.2.1
  have hf (t : I) (L : B) : Amplitude (f t L) :=
    real_amplitude_smul _ (dilate_valid (gateRatio_pos hH L.property) (hw t))
  have hScale (t u : I) (L : B) : dist (G t L) (G u L) =
      (L : ℝ) * dist (ampLp (scalar (w t))) (ampLp (scalar (w u))) := by
    dsimp only [G]
    rw [scalar_L2_eq_dist (hf t L) (hf u L), scalar_L2_eq_dist (hw t) (hw u)]
    simpa only [f, w, native, r, pow_zero, div_one, toAmp_sub_eq, Pi.sub_apply] using
      native_scalar_L2_mismatch_eq (gateRatio_pos hH L.property) 0 (hw t) (hw u)
  have hDate : Tendsto (fun q : I × B => dist (ampLp (scalar (w q.1))) (ampLp (scalar (w p.1))))
      (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (((continuation_scalar_ampLp_continuous A hI).comp continuous_fst).continuousAt (x := p)).tendsto
  have hDilate : Tendsto (fun q : I × B => dist (G p.1 q.2) (G p.1 p.2)) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (((gateReference_dilation_continuous (hw p.1) hH).comp continuous_snd).continuousAt (x := p)).tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) (by
    simpa only [mul_zero, zero_add] using (hDate.const_mul H).add hDilate)
  have hBound : dist (G q.1 q.2) (G p.1 q.2) ≤
      H * dist (ampLp (scalar (w q.1))) (ampLp (scalar (w p.1))) := by
    rw [hScale]
    exact mul_le_mul_of_nonneg_right q.2.property.2 dist_nonneg
  exact (dist_triangle _ (G p.1 q.2) _).trans (add_le_add hBound le_rfl)

private theorem gateReference_separator
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} (A : Continuation g J)
    (t : ℝ) {L : ℝ} (hL : 0 < L) :
    ∃ q : Amp, Annular q ∧ scalar q = q ∧ radialScalar q ∧
      pairAmp q (scalar (L • dilate L (toAmp units (A.y t)))) ≠ 0 := by
  obtain ⟨w, hw, _, hr, hs, he⟩ := continuation_scalar_fourier_representative A t
  let f := L • dilate L w
  let v := L • dilate L (toAmp units (A.y t))
  have hf : Amplitude f := real_amplitude_smul _ (dilate_valid hL hw)
  have hv : Amplitude v := real_amplitude_smul _ (dilate_valid hL (A.lift t).2.2.1)
  have hAE : (fun k => f k sc) =ᵐ[volume] (fun k => v k sc) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae he]
      with k hk
    change w (L • k) sc = toAmp units (A.y t) (L • k) sc at hk
    simp only [f, v, dilate, Pi.smul_apply, hk]
  have hRad : radialScalar f := by
    intro k l hkl
    have h := hr (L • k) (L • l) (by rw [norm_smul, norm_smul, hkl])
    simp only [f, dilate, Pi.smul_apply, h]
  have hSmooth (k : Space3) (hk : k ≠ 0) (m : ℕ) :
      ContDiffAt ℝ m (fun l => f l sc) k := by
    have h := (hs (L • k) (smul_ne_zero hL.ne' hk) m).comp k (contDiffAt_id.const_smul L)
    simpa only [f, dilate, Pi.smul_apply, Complex.real_smul, ← mul_assoc, smul_eq_mul,
      Function.comp_apply] using h.const_smul ((L : ℂ) * (↑(L ^ (3 / 2 : ℝ)) : ℂ))
  have hVal : ∃ k : Space3, k ≠ 0 ∧ f k sc ≠ 0 := by
    by_contra! h
    have hZero : (fun k => v k sc) =ᵐ[volume] 0 := by
      filter_upwards [hAE, ae_momentum_ne_zero] with k hk hk₀
      exact hk.symm.trans (h k hk₀)
    exact (continuation_dilated_scalar_lpNorm_pos A t hL).ne'
      ((lpNorm_eq_zero (hv.1 sc) (by norm_num)).mpr hZero)
  obtain ⟨k, hk, hfk⟩ := hVal
  obtain ⟨q, hq, hqS, hqR, hqPair⟩ := exists_radial_annular_probe_of_nonzero hf hRad hSmooth hk hfk
  have hScalarAE : scalar f =ᵐ[volume] scalar v := by
    filter_upwards [hAE] with k hk
    funext i
    cases i <;> simp [scalar, hk]
  exact ⟨q, hq, hqS, hqR, (realFrame_pair_congr EventuallyEq.rfl hScalarAE) ▸ hqPair⟩

private def GateReferences {J : ℝ} (a : QG.Canonical.BH.Pair J) (d : ℕ) (H : ℝ) :=
  (regularEnergyActivationDates a d false × Icc H⁻¹ H) ⊕
    (regularEnergyActivationDates a d true × Icc H⁻¹ H)

private instance {J : ℝ} (a : QG.Canonical.BH.Pair J) (d : ℕ) (H : ℝ) :
    TopologicalSpace (GateReferences a d H) := inferInstanceAs
  (TopologicalSpace ((regularEnergyActivationDates a d false × Icc H⁻¹ H) ⊕
    (regularEnergyActivationDates a d true × Icc H⁻¹ H)))

private instance {J : ℝ} (a : QG.Canonical.BH.Pair J) (d : ℕ) (H : ℝ) :
    CompactSpace (GateReferences a d H) := by
  let : CompactSpace (regularEnergyActivationDates a d false) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (regularEnergyActivationDates a d true) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (Icc H⁻¹ H) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact inferInstanceAs (CompactSpace
    ((regularEnergyActivationDates a d false × Icc H⁻¹ H) ⊕
      (regularEnergyActivationDates a d true × Icc H⁻¹ H)))

def regularEnergyGateReferenceLabel {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (i : Bool) (t L : ℝ) : Amp :=
  L • dilate L (toAmp units ((a.ref i).evolution.y t))

private def gateReferenceFamily {J : ℝ} {a : QG.Canonical.BH.Pair J} {d : ℕ} {H : ℝ} :
    GateReferences a d H → Amp :=
  Sum.elim (fun p => regularEnergyGateReferenceLabel a false p.1 p.2)
    (fun p => regularEnergyGateReferenceLabel a true p.1 p.2)

private def gateReferenceIndex {J : ℝ} {a : QG.Canonical.BH.Pair J} {d : ℕ} {H : ℝ}
    (i : Bool) (t : ℝ) (ht : t ∈ regularEnergyActivationDates a d i)
    (L : ℝ) (hL : L ∈ Icc H⁻¹ H) : GateReferences a d H := by
  cases i
  · exact Sum.inl (⟨t, ht⟩, ⟨L, hL⟩)
  · exact Sum.inr (⟨t, ht⟩, ⟨L, hL⟩)

private theorem gateReferenceFamily_index {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {d : ℕ} {H : ℝ} (i : Bool) (t : ℝ) (ht : t ∈ regularEnergyActivationDates a d i)
    (L : ℝ) (hL : L ∈ Icc H⁻¹ H) :
    gateReferenceFamily (gateReferenceIndex i t ht L hL) = regularEnergyGateReferenceLabel a i t L := by
  cases i <;> rfl

private theorem gateReferenceFamily_amplitude {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {d : ℕ} {H : ℝ} (hH : 1 ≤ H) (p : GateReferences a d H) :
    Amplitude (gateReferenceFamily p) := by
  have h (i : Bool) (t : ℝ) (L : Icc H⁻¹ H) : Amplitude (regularEnergyGateReferenceLabel a i t L) :=
    real_amplitude_smul _ (dilate_valid (gateRatio_pos hH L.property) ((a.ref i).evolution.lift t).2.2.1)
  cases p with
  | inl u => exact h false u.1 u.2
  | inr u => exact h true u.1 u.2

private theorem gateReferenceFamily_continuous {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (d : ℕ) {H : ℝ} (hH : 1 ≤ H) :
    Continuous (fun p : GateReferences a d H => ampLp (scalar (gateReferenceFamily p))) :=
  continuous_sum_dom.mpr ⟨gateReference_scalar_continuous (a.ref false).evolution isCompact_Icc hH,
    gateReference_scalar_continuous (a.ref true).evolution isCompact_Icc hH⟩

private theorem gateReferenceFamily_separates {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {d : ℕ} {H : ℝ} (hH : 1 ≤ H) (p : GateReferences a d H) :
    ∃ q : Amp, Annular q ∧ scalar q = q ∧ radialScalar q ∧ pairAmp q (scalar (gateReferenceFamily p)) ≠ 0 := by
  cases p with
  | inl u => exact gateReference_separator (a.ref false).evolution u.1 (gateRatio_pos hH u.2.property)
  | inr u => exact gateReference_separator (a.ref true).evolution u.1 (gateRatio_pos hH u.2.property)

private theorem gateProbePower_continuous {ι : Type*} [TopologicalSpace ι]
    {f : ι → Amp} (hf : ∀ t, Amplitude (f t)) (hc : Continuous (fun t => ampLp (scalar (f t))))
    {n : ℕ} (p : Fin n → Amp) (hp : ∀ q, Annular (p q)) :
    Continuous (fun t => probePower p (f t)) := by
  unfold probePower
  refine continuous_finsetSum _ fun q _ => ?_
  simp only [← ampLp_inner (hp q).1 (amplitude_scalar_part (hf _))]
  exact (continuous_const.inner (𝕜 := ℂ) hc).norm.pow 2

/-- Retain every original probe. The same compact annular selection
adds probes only to cover the zero-power set of the original bank. -/
theorem regularEnergyGate_extend_probe_bank {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (d : ℕ) {H : ℝ} (hH : 1 ≤ H)
    {s : Schedule} {j : ℕ} (T : Stage s j) :
    ∃ n : ℕ, ∃ more : Fin n → Amp, ∃ e > (0 : ℝ),
      let p : Fin (T.count + n) → Amp := Fin.addCases T.probe more
      (∀ q, Annular (p q) ∧ scalar (p q) = p q ∧ radialScalar (p q)) ∧
      ((∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
        0 < probePower T.probe (regularEnergyGateReferenceLabel a i t L)) → n = 0) ∧
      ∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
        4 * e ≤ probePower p (regularEnergyGateReferenceLabel a i t L) := by
  classical
  let F : GateReferences a d H → Amp := gateReferenceFamily
  have hF := gateReferenceFamily_amplitude (a := a) (d := d) hH
  have hFc := gateReferenceFamily_continuous a d hH
  let Z := {u | probePower T.probe (F u) = 0}
  have hZ : IsClosed Z := isClosed_eq (gateProbePower_continuous hF hFc T.probe
    fun q => (T.probes q).1) continuous_const
  let : CompactSpace Z := isCompact_iff_compactSpace.mp (hZ.isCompact)
  have hMod (u : GateReferences a d H) :
      ∃ q : Amp, Annular q ∧ scalar q = q ∧ radialScalar q ∧ pairAmp q (scalar (F u)) ≠ 0 :=
    gateReferenceFamily_separates hH u
  have hExtra : ∃ n : ℕ, ∃ more : Fin n → Amp,
      (∀ q, Annular (more q) ∧ scalar (more q) = more q ∧ radialScalar (more q)) ∧
      (IsEmpty Z → n = 0) ∧ ∀ u : Z, 0 < probePower more (F u) := by
    by_cases h : Nonempty Z
    · obtain ⟨n, more, e, he, hMore, hPower⟩ := select_radial_annular_probes
        (fun u : Z => F u) (fun u => hF u) (hFc.comp continuous_subtype_val) (fun u => hMod u)
      exact ⟨n, more, hMore, fun hEmpty => (hEmpty.false h.some).elim,
        fun u => (mul_pos (by norm_num) he).trans_le (hPower u)⟩
    · exact ⟨0, Fin.elim0, (fun q => q.elim0), fun _ => rfl, fun u => (h ⟨u⟩).elim⟩
  obtain ⟨n, more, hMore, hN, hPower⟩ := hExtra
  let p : Fin (T.count + n) → Amp := Fin.addCases T.probe more
  have hp (q : Fin (T.count + n)) : Annular (p q) ∧ scalar (p q) = p q ∧ radialScalar (p q) := by
    apply Fin.addCases (m := T.count) (n := n) (motive := fun q =>
      Annular (p q) ∧ scalar (p q) = p q ∧ radialScalar (p q)) _ _ q
    · intro u
      simpa [p] using ⟨(T.probes u).1, (T.probes u).2, T.radial u⟩
    · intro u
      simpa [p] using hMore u
  have hPos (u : GateReferences a d H) : 0 < probePower p (F u) := by
    have heq : probePower p (F u) = probePower T.probe (F u) + probePower more (F u) := by
      simp [probePower, Fin.sum_univ_add, p]
    rw [heq]
    by_cases hz : u ∈ Z
    · rw [show probePower T.probe (F u) = 0 from hz, zero_add]
      exact hPower ⟨u, hz⟩
    · have hOld : 0 ≤ probePower T.probe (F u) := by unfold probePower; positivity
      have hNew : 0 ≤ probePower more (F u) := by unfold probePower; positivity
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne hOld (Ne.symm hz)) hNew
  have hNE : (univ : Set (GateReferences a d H)).Nonempty := by
    refine ⟨gateReferenceIndex false ((a.ref false).evolution.launch 8) ?_ 1 ?_, mem_univ _⟩
    · unfold regularEnergyActivationDates
      exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
    · exact ⟨inv_le_one_of_one_le₀ hH, hH⟩
  obtain ⟨u, _, hMin⟩ := isCompact_univ.exists_isMinOn hNE
    (gateProbePower_continuous hF hFc p (fun q => (hp q).1)).continuousOn
  refine ⟨n, more, probePower p (F u) / 4, div_pos (hPos u) (by norm_num), hp, ?_, ?_⟩
  · intro hOld
    apply hN
    refine ⟨fun z => ?_⟩
    obtain ⟨z, hz⟩ := z
    cases z with
    | inl v => exact (hOld false v.1 v.1.property v.2 v.2.property).ne' hz
    | inr v => exact (hOld true v.1 v.1.property v.2 v.2.property).ne' hz
  · intro i t ht L hL
    calc
      _ = probePower p (F u) := by ring
      _ ≤ probePower p (F (gateReferenceIndex i t ht L hL)) := hMin (mem_univ _)
      _ = _ := by rw [show F (gateReferenceIndex i t ht L hL) = _ from gateReferenceFamily_index i t ht L hL]

private theorem gateProbe_clearance {s : Schedule} {j : ℕ} (T : Stage s j) :
    ∃ b > (0 : ℝ), ∀ q k, ‖k‖ ≤ b → T.probe q k = 0 := by
  classical
  choose b hb hOff using fun q => activationExterior_probe_clearance (T.probes q).1
  by_cases h : (Finset.univ : Finset (Fin T.count)).Nonempty
  · let B := Finset.univ.inf' h b
    refine ⟨B, (Finset.lt_inf'_iff h).2 (fun q _ => hb q), fun q k hk => hOff q k ?_⟩
    have hB : B ≤ b q := Finset.inf'_le b (Finset.mem_univ q)
    linarith only [hk, hB, hb q]
  · exact ⟨1, one_pos, fun q _ _ => (h ⟨q, Finset.mem_univ q⟩).elim⟩

private theorem gateProbe_replace_low {s : Schedule} {j : ℕ} (T : Stage s j) :
    ∃ C > (0 : ℝ), ∀ {u v : Amp}, Amplitude v → X 0 (toEnergy units (u - v)) →
      ∃ z : Amp, Amplitude z ∧ weight T.probe T.cutoff z = weight T.probe T.cutoff u ∧
        lpNorm (fun k => z k sc - v k sc) 2 volume ≤ C * xNorm 0 (toEnergy units (u - v)) := by
  obtain ⟨b, hb, hOff⟩ := gateProbe_clearance T
  let U := {k : Space3 | b ≤ ‖k‖}
  let w := U.indicator (fun k => (Real.sqrt (units.hbar * ‖k‖))⁻¹)
  let C := (Real.sqrt (units.hbar * b))⁻¹
  have hC : 0 < C := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos units.quantum hb))
  have hw : Measurable w :=
    (by fun_prop : Measurable (fun k : Space3 => (Real.sqrt (units.hbar * ‖k‖))⁻¹)).indicator
      (measurableSet_le measurable_const measurable_norm)
  have hBound (k : Space3) : |w k| ≤ C := by
    by_cases hk : k ∈ U
    · rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _,
        abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos units.quantum hb))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le))
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      exact hC.le
  refine ⟨C, hC, fun {u v} hv hX => ?_⟩
  let e := toEnergy units (u - v)
  let d := weightedAmp e w
  let z := v + d
  obtain ⟨hd, hNorm⟩ := weighted_amplitude_of_X hX hw (by
    intro k
    simpa only [pow_zero, mul_one] using hBound k)
  change Amplitude d at hd
  refine ⟨z, amplitude_add hv hd, ?_, ?_⟩
  · funext y
    unfold weight probePower
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    simp only [scalar_probe_pair_integral]
    apply integral_congr_ae
    filter_upwards [toAmp_toEnergy units (u - v)] with k hInv
    by_cases hk : k ∈ U
    · have hAt : d k = (u - v) k := by
        change w k • e k = (u - v) k
        rw [show w k = (Real.sqrt (units.hbar * ‖k‖))⁻¹ from indicator_of_mem hk _]
        exact hInv
      have hEq : z k = u k := by simp [z, Pi.add_apply, hAt]
      rw [hEq]
    · simp [hOff q k (le_of_not_ge hk)]
  · have hEq : (fun k => z k sc - v k sc) = fun k => d k sc := by
      funext k
      simp [z]
    rw [hEq, ← normAmp_scalar_eq_lpNorm hd]
    exact (normAmp_scalar_part_le hd).trans hNorm

/-- An unchanged installed probe template gives a common, positive
Lebesgue aperture floor throughout the energy collar of the two date
families. The error is in the complete order-zero Fourier energy norm.
The support radius is recentered at the placement of the reference. -/
theorem regularEnergyGate_template_aperture_margin {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (d : ℕ) {H : ℝ} (hH : 1 ≤ H)
    {s : Schedule} {j : ℕ} (T : Stage s j)
    (hPower : ∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
      4 * T.edge ≤ probePower T.probe (regularEnergyGateReferenceLabel a i t L)) :
    ∃ ε > (0 : ℝ), ∃ lower > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
        ∀ (x : Space3) (z : Amp), Amplitude z →
        let w := DS.translate x (regularEnergyGateReferenceLabel a i t L)
        X 0 (toEnergy units (z - w)) → xNorm 0 (toEnergy units (z - w)) < ε →
        lower ≤ normalization T.probe T.cutoff z ∧
          Function.support (weight T.probe T.cutoff z) ⊆ closedBall (0 : Space3) (B + ‖x‖) := by
  let F : GateReferences a d H → Amp := gateReferenceFamily
  have hF := gateReferenceFamily_amplitude (a := a) (d := d) hH
  have hFc := gateReferenceFamily_continuous a d hH
  have hHitPoint (i : Bool) (t : ℝ) (ht : t ∈ regularEnergyActivationDates a d i)
      (L : ℝ) (hL : L ∈ Icc H⁻¹ H) :
      0 < weight T.probe T.cutoff (regularEnergyGateReferenceLabel a i t L) 0 := by
    rw [stage_weight_one_at_placed_origin T]
    · exact zero_lt_one
    · exact (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) T.edgePositive.le).trans
        (hPower i t ht L hL)
  have hHit (p : GateReferences a d H) : ∃ y : Space3, 0 < weight T.probe T.cutoff (F p) y := by
    refine ⟨0, ?_⟩
    cases p with
    | inl u => exact hHitPoint false u.1 u.1.property u.2 u.2.property
    | inr u => exact hHitPoint true u.1 u.1.property u.2 u.2.property
  obtain ⟨δ, hδ, lower, hLower, B, hB, hMargin⟩ := stage_probe_margins_of_compact_scalar_family T
    F hF (scalar_componentLp_continuous hF hFc) hHit
  obtain ⟨C, hC, hReplace⟩ := gateProbe_replace_low T
  refine ⟨δ / C, div_pos hδ hC, lower, hLower, B, hB, ?_⟩
  intro i t ht L hL x z hz w hX hNorm
  let p := gateReferenceIndex i t ht L hL
  let v := F p
  let u := DS.translate (-x) z
  have hv : Amplitude v := hF p
  have hw : w = DS.translate x v := by
    rw [show v = regularEnergyGateReferenceLabel a i t L from gateReferenceFamily_index i t ht L hL]
  have hUndo : DS.translate (-x) w = v := by
    rw [hw, QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, translate_zero_amp]
  have hBack : DS.translate x u = z := by
    change DS.translate x (DS.translate (-x) z) = z
    rw [QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel, translate_zero_amp]
  have hDiff : toEnergy units (u - v) = DS.translate (-x) (toEnergy units (z - w)) := by
    rw [← energy_translate]
    congr 1
    rw [regularEnergy_translate_sub, hUndo]
  obtain ⟨f, hf, hWeight, hNear⟩ := hReplace hv (hDiff.symm ▸ X_translate hX (-x))
  rw [hDiff, xNorm_translate] at hNear
  have hSmall : lpNorm (fun k => f k sc - v k sc) 2 volume < δ :=
    hNear.trans_lt (by simpa only [mul_comm C] using (lt_div_iff₀ hC).mp hNorm)
  obtain ⟨hSupp, _, _, hFloor⟩ := hMargin f hf ⟨p, hSmall⟩
  change Function.support (weight T.probe T.cutoff f) ⊆ _ at hSupp
  rw [hWeight] at hSupp
  rw [normalization, hWeight, ← normalization] at hFloor
  refine ⟨?_, ?_⟩
  · rw [← hBack, stage_normalization_translate]
    exact hFloor
  · intro y hy
    change weight T.probe T.cutoff z y ≠ 0 at hy
    rw [← hBack, stage_weight_translate] at hy
    have hy' := mem_closedBall_zero_iff.mp (hSupp hy)
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖y‖ = ‖y + x - x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖y + x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add hy' le_rfl


/-- Keep the original installed template whenever its edge already has
the factor-four margin. Otherwise rescale its cutoff by the selected
edge of the extended finite annular bank. -/
theorem regularEnergyGate_exists_probe_template {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (d : ℕ) {H : ℝ} (hH : 1 ≤ H)
    {s : Schedule} (T : Stage s 0) :
    ∃ V : Stage s 0,
      (∃ emb : Fin T.count ↪ Fin V.count, ∀ q, V.probe (emb q) = T.probe q) ∧
      ((∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
        4 * T.edge ≤ probePower T.probe (regularEnergyGateReferenceLabel a i t L)) → V = T) ∧
      ∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
        4 * V.edge ≤ probePower V.probe (regularEnergyGateReferenceLabel a i t L) := by
  classical
  by_cases h : ∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
      4 * T.edge ≤ probePower T.probe (regularEnergyGateReferenceLabel a i t L)
  · exact ⟨T, ⟨Function.Embedding.refl _, fun _ => rfl⟩, fun _ => rfl, h⟩
  · obtain ⟨n, more, e, he, hp, _, hPower⟩ := regularEnergyGate_extend_probe_bank a d hH T
    let V := stageWithNativeProbes T T (Fin.addCases T.probe more) he hp
    refine ⟨V, ⟨Fin.castAddEmb n, fun q => ?_⟩, fun hOld => (h hOld).elim, hPower⟩
    change Fin.addCases T.probe more (Fin.castAdd n q) = T.probe q
    simp

/-- The strict collar aperture is paid by a fixed bandwidth price chosen
after the finite probe template and energy constants. The only fitted
input is the bound for its actual projected Fourier energy difference.
The result is the normalization of the exact installed weight. -/
theorem regularEnergyGate_template_collar_aperture {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (d : ℕ) {H : ℝ} (hH : 1 ≤ H)
    {s₀ : Schedule} {j₀ : ℕ} (T : Stage s₀ j₀)
    (hPower : ∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ L ∈ Icc H⁻¹ H,
      4 * T.edge ≤ probePower T.probe (regularEnergyGateReferenceLabel a i t L))
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) :
    ∃ lower > (0 : ℝ), ∃ B > (0 : ℝ), ∃ W ≥ (0 : ℝ),
      lower⁻¹ ≤ W ∧ B ≤ W ∧ T.edge⁻¹ ≤ W ∧
      ∀ {s : Schedule} {j : ℕ} (S : Stage s j),
        (∀ z, weight S.probe S.cutoff z = weight T.probe T.cutoff z) →
        S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes → W ≤ 2 * s.band j →
        ∀ i t, t ∈ regularEnergyActivationDates a d i → ∀ R,
          R / r j ∈ Icc H⁻¹ H → ∀ (x : Space3) (u : Amp) (p : Coeff S) {σ : ℝ},
          s.band j ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) ≤ 1 →
          dist p (projectCoefficients S (label S.modes u)) ≤ 6 * σ →
          let w := DS.translate x (native R j ((a.ref i).evolution.y t))
          let f := toEnergy units (S.project u - S.project w)
          let e := toEnergy units (S.project w - w)
          X 0 f → xNorm 0 f ≤ M / s.band j →
          X 0 e → xNorm 0 e ≤ K / s.band j →
          lower ≤ aperture S p ∧ Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆
            closedBall (0 : Space3) (B + ‖x‖) := by
  obtain ⟨ε, hε, lower, hLower, B, hB, hMargin⟩ :=
    regularEnergyGate_template_aperture_margin a d hH T hPower
  let A := 2 * Real.sqrt units.hbar
  let Q := A + M + K
  let W := 2 * (Q / ε + 1) + lower⁻¹ + B + T.edge⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hQ : 0 ≤ Q := add_nonneg (add_nonneg hA hM) hK
  have hWL : 0 ≤ lower⁻¹ := inv_nonneg.mpr hLower.le
  have hWE : 0 ≤ T.edge⁻¹ := inv_nonneg.mpr T.edgePositive.le
  have hPart : 0 ≤ 2 * (Q / ε + 1) := by positivity
  refine ⟨lower, hLower, B, hB, W, by dsimp [W]; positivity,
    by dsimp [W]; linarith only [hPart, hB, hWE],
    by dsimp [W]; linarith only [hPart, hWL, hWE],
    by dsimp [W]; linarith only [hPart, hWL, hB], ?_⟩
  intro s j S hWeight hModes hW i t ht R hR x u p σ hWidth hp w f e hFX hFN hEX hEN
  let b := s.band j
  let q := projectCoefficients S (label S.modes u)
  let z := amplitude S p
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    dsimp only [b]
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hσ : 0 ≤ 6 * σ := dist_nonneg.trans hp
  have hSmall : (S.modes.d : ℝ) * dist p q ≤ 1 / b ^ (2 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hb₀ 2)).2
    calc
      _ ≤ ((S.modes.d : ℝ) * (6 * σ)) * b ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)) (by positivity)
      _ ≤ ((S.modes.d : ℝ) * (6 * σ)) * b ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (by positivity)
      _ = b ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) := by ring
      _ ≤ 1 := hWidth
  have hq : amplitude S q = S.project u := rfl
  obtain ⟨hPX, hPN⟩ := nativeStage_coefficient_energy_le (m := 0) S hModes p q
  rw [hq] at hPX hPN
  have hCoef : xNorm 0 (toEnergy units (z - S.project u)) ≤ A / b := by
    refine hPN.trans ?_
    simp only [pow_zero, one_mul, Nat.zero_add, pow_one]
    exact (mul_le_mul_of_nonneg_left hSmall (mul_nonneg hA hb₀.le)).trans_eq (by
      change (A * b) * (1 / b ^ (2 : ℕ)) = A / b
      field_simp)
  have hSplit : toEnergy units (z - w) = (toEnergy units (z - S.project u) + f) + e := by
    funext k c
    simp only [f, e, toEnergy, weightedAmp, Pi.add_apply, Pi.sub_apply, smul_sub]
    abel
  have hX : X 0 (toEnergy units (z - w)) := hSplit ▸ x_add (x_add hPX hFX) hEX
  have hNear : xNorm 0 (toEnergy units (z - w)) ≤ Q / b := by
    rw [hSplit]
    refine (xNorm_add_le (x_add hPX hFX) hEX).trans ?_
    exact (add_le_add ((xNorm_add_le hPX hFX).trans (add_le_add hCoef hFN)) hEN).trans_eq
      (by dsimp only [Q, b]; ring)
  have hPay : Q / ε < b := by
    change W ≤ 2 * b at hW
    dsimp only [W] at hW
    linarith only [hW, hWL, hB, hWE]
  have hStrict : Q / b < ε :=
    (div_lt_iff₀ hb₀).2 (((div_lt_iff₀ hε).1 hPay).trans_eq (mul_comm _ _))
  have hRow := hMargin i t ht (R / r j) hR x z (amplitude_valid S p) hX (hNear.trans_lt hStrict)
  change lower ≤ normalization S.probe S.cutoff z ∧ _
  rw [normalization, hWeight z]
  exact hRow


/-- Select the annular template and all aperture constants at each depth
before the schedule and fitted input. The reference projection error is
supplied by the uniform gate mesh estimate. -/
theorem exists_regularEnergyGate_depth_aperture {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (k : ℕ) (H : ℕ → ℝ) (hH : ∀ n, 1 ≤ H n)
    {s₀ : Schedule} (T : ℕ → Stage s₀ 0)
    (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) :
    ∃ (V : ℕ → Stage s₀ 0) (lower B W : ℕ → ℝ),
      (∀ n, 0 < lower n ∧ 0 < B n ∧ 0 ≤ W n ∧
        (lower n)⁻¹ ≤ W n ∧ B n ≤ W n ∧ (V n).edge⁻¹ ≤ W n) ∧
      (∀ n, ∃ emb : Fin (T n).count ↪ Fin (V n).count, ∀ q, (V n).probe (emb q) = (T n).probe q) ∧
      (∀ n i t, t ∈ regularEnergyActivationDates a (n + k) i → ∀ L ∈ Icc (H n)⁻¹ (H n),
        4 * (V n).edge ≤ probePower (V n).probe (regularEnergyGateReferenceLabel a i t L)) ∧
      ∀ s : Schedule, ∀ᶠ j in atTop, ∀ n (S : Stage s j),
        (∀ z, weight S.probe S.cutoff z = weight (V n).probe (V n).cutoff z) →
        S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes →
        S.project = nativeRadialPhysicalProject s j → W n ≤ 2 * s.band j →
        ∀ i t, t ∈ regularEnergyActivationDates a (n + k) i → ∀ R,
          R / r j ∈ Icc (H n)⁻¹ (H n) →
          ∀ x : Space3, ‖x‖ ≤ s.band j → ∀ (u : Amp) (p : Coeff S) {σ : ℝ},
          s.band j ^ (8 : ℕ) * (6 * σ) * (S.modes.d : ℝ) ≤ 1 →
          dist p (projectCoefficients S (label S.modes u)) ≤ 6 * σ →
          let w := DS.translate x (native R j ((a.ref i).evolution.y t))
          let f := toEnergy units (S.project u - S.project w)
          X 0 f → xNorm 0 f ≤ M n / s.band j →
          lower n ≤ aperture S p ∧ Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆
            closedBall (0 : Space3) (B n + ‖x‖) := by
  choose V hRetain _ hPower using fun n => regularEnergyGate_exists_probe_template a (n + k) (hH n) (T n)
  obtain ⟨K, hK, hMesh⟩ := exists_regularEnergyGate_reference_mesh a k H hH 0 1 (by decide)
  choose lower hLower B hB W hW hInv hRadius hEdge hCollar using fun n =>
    regularEnergyGate_template_collar_aperture a (n + k) (hH n) (V n) (hPower n) (hK n) (hM n)
  refine ⟨V, lower, B, W, fun n => ⟨hLower n, hB n, hW n, hInv n, hRadius n, hEdge n⟩,
    hRetain, hPower, fun s => (hMesh s).mono fun j hj => ?_⟩
  intro n S hWeight hModes hProject hPaid i t ht R hR x hx u p σ hWidth hp w f hX hNorm
  obtain ⟨hRefX, hRefN⟩ := hj n i t ht R hR x hx
  apply hCollar n S hWeight hModes hPaid i t ht R hR x u p hWidth hp hX hNorm
  · rw [hProject]
    exact hRefX
  · rw [hProject]
    simpa only [pow_one] using hRefN

end QG.Scalar.Fields
