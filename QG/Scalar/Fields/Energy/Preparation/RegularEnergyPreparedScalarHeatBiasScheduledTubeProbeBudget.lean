import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeAdmissionBudget
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeWidth
import QG.Scalar.Geometry.CalibrationNative.NativeCompactDateEntrance

/-! The fixed-probe budget on the whole native reference slab. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry NativeCoefficientPlacedCover
open QG.Scalar.Integration
open private referenceActivationCost_mono from QG.Scalar.Geometry.Radial.Mesh.RadialActivationCost
open private compactDate_physicalEnergy_continuous compactDate_weightedFourier_bound
  from QG.Scalar.Geometry.CalibrationNative.NativeCompactDateEntrance
open private physicalEnergy physicalEnergy_eq from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private radialDecayWeight radialDecayWeight_integrable
  from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution
open private lpNorm_two_sq_complex from QG.Scalar.Geometry.Radial.Mesh.RadialPlacedOverlap
open private scalar_L2_eq_dist from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private native_dilation_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialNativeMesh
open private reference_dilation_valid reference_dilation_pos scalar_componentLp_continuous
  from QG.Scalar.Geometry.Radial.Mesh.RadialStageActualProbe

set_option maxHeartbeats 1400000

private theorem continuation_scalar_ampLp_continuous
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} (A : QG.Canonical.BH.Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    Continuous (fun t : I => ampLp (scalar (toAmp units (A.y t)))) := by
  obtain ⟨C, hC, hBound⟩ := compactDate_weightedFourier_bound A hI 0
  let F (t : I) (k : Space3) := (Real.sqrt (units.hbar * ‖k‖))⁻¹ • physicalEnergy (A.y t) k
  have hEq (t : I) : F t =ᵐ[volume] fun k => toAmp units (A.y t) k sc := by
    filter_upwards [physicalEnergy_eq A t] with k hk
    simp only [F, toAmp, weightedAmp, Pi.smul_apply, hk]
  have hF (t : I) : MemLp (F t) 2 volume :=
    (((A.lift t).2.2.1).1 sc).ae_eq (hEq t).symm
  have hW (k : Space3) : 0 ≤ radialDecayWeight k := by unfold radialDecayWeight; positivity
  have hW1 (k : Space3) : radialDecayWeight k ≤ 1 := by
    unfold radialDecayWeight
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (bracket_ge_one k))
  let M (k : Space3) := (2 * C) ^ 2 / units.hbar *
    (shellMajorant 0 k ^ 2 + radialDecayWeight k)
  have hInt : Integrable M := by
    have hShell : Integrable (fun k => shellMajorant 0 k ^ 2) := by
      exact (shellMajorant_mem 0).integrable_sq
    exact (hShell.add radialDecayWeight_integrable).const_mul _
  have hBd (s t : I) : ∀ᵐ k ∂(volume : Measure Space3), ‖F s k - F t k‖ ^ 2 ≤ M k := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    have hn : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hq : 0 < units.hbar * ‖k‖ := mul_pos units.quantum hn
    have hP (u : I) : ‖physicalEnergy (A.y u) k‖ ≤ C * radialDecayWeight k := by
      simpa only [pow_zero, one_smul] using hBound u k
    have hNorm : ‖F s k - F t k‖ ≤ (Real.sqrt (units.hbar * ‖k‖))⁻¹ *
        (2 * C * radialDecayWeight k) := by
      simp only [F, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        ((add_le_add (hP s) (hP t)).trans_eq (by ring))) (by positivity)
    have hWeight : (radialDecayWeight k) ^ 2 / ‖k‖ ≤
        shellMajorant 0 k ^ 2 + radialDecayWeight k := by
      by_cases h : ‖k‖ ≤ 1
      · have h₂ : ‖k‖ ≤ 2 / (2 : ℝ) ^ (0 : ℕ) := h.trans (by norm_num)
        rw [shellMajorant, ite_eq_left h₂]
        have hSq : (radialDecayWeight k) ^ 2 ≤ 1 :=
          (pow_le_pow_left₀ (hW k) (hW1 k) 2).trans_eq (one_pow _)
        calc
          _ ≤ 1 / ‖k‖ := div_le_div_of_nonneg_right hSq hn.le
          _ ≤ (1 / ‖k‖) ^ 2 := le_self_pow₀ ((one_le_div hn).2 h) (by decide)
          _ ≤ _ := le_add_of_nonneg_right (hW k)
      · have hSq : (radialDecayWeight k) ^ 2 ≤ radialDecayWeight k := by
          simpa only [pow_two, mul_one] using
            mul_le_mul_of_nonneg_left (hW1 k) (hW k)
        exact (div_le_self (sq_nonneg _) (le_of_not_ge h)).trans
          (hSq.trans (le_add_of_nonneg_left (sq_nonneg _)))
    refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt hq.le]
    calc
      _ = (2 * C) ^ 2 / units.hbar * ((radialDecayWeight k) ^ 2 / ‖k‖) := by
        field_simp
      _ ≤ M k := mul_le_mul_of_nonneg_left hWeight (div_nonneg (sq_nonneg _) units.quantum.le)
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hLim : Tendsto (fun s : I => ∫ k, ‖F s k - F t k‖ ^ 2) (𝓝 t) (𝓝 0) := by
    rw [← integral_zero]
    refine tendsto_integral_filter_of_dominated_convergence M (.of_forall fun s =>
      ((hF s).aestronglyMeasurable.sub (hF t).aestronglyMeasurable).norm.pow 2)
      (.of_forall fun s => (hBd s t).mono fun k hk => ?_) hInt (.of_forall fun k => ?_)
    · simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hk
    · have hc : Continuous (fun t : I => F t k) :=
        (compactDate_physicalEnergy_continuous A hI k).const_smul
        ((Real.sqrt (units.hbar * ‖k‖))⁻¹)
      have h := (hc.continuousAt (x := t)).tendsto.sub (tendsto_const_nhds (x := F t k))
      simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h.norm.pow 2
  have hDist (s : I) :
      dist (ampLp (scalar (toAmp units (A.y s)))) (ampLp (scalar (toAmp units (A.y t)))) =
        Real.sqrt (∫ k, ‖F s k - F t k‖ ^ 2) := by
    rw [scalar_L2_eq_dist (A.lift s).2.2.1 (A.lift t).2.2.1]
    change _ = Real.sqrt (∫ k, ‖(F s - F t) k‖ ^ 2)
    rw [← lpNorm_two_sq_complex ((hF s).aestronglyMeasurable.sub (hF t).aestronglyMeasurable),
      Real.sqrt_sq lpNorm_nonneg]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae ((hEq s).sub (hEq t))).symm
  have h := (Real.continuous_sqrt.tendsto 0).comp hLim
  rw [Real.sqrt_zero] at h
  exact h.congr fun s => (hDist s).symm

private theorem continuation_native_scalar_ampLp_continuous
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} (A : QG.Canonical.BH.Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) :
    Continuous (fun p : I × Icc (1 / 4 : ℝ) 4 =>
      ampLp (scalar ((p.2 : ℝ) • dilate p.2 (toAmp units (A.y p.1))))) := by
  let B := Icc (1 / 4 : ℝ) 4
  let w (t : I) := toAmp units (A.y t)
  let f (t : I) (L : B) : Amp := (L : ℝ) • dilate L (w t)
  let G (t : I) (L : B) := ampLp (scalar (f t L))
  change Continuous (fun p : I × B => G p.1 p.2)
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hw (t : I) : Amplitude (w t) := (A.lift t).2.2.1
  have hf (t : I) (L : B) : Amplitude (f t L) := reference_dilation_valid (hw t) L
  have hScale (t u : I) (L : B) : dist (G t L) (G u L) =
      (L : ℝ) * dist (ampLp (scalar (w t))) (ampLp (scalar (w u))) := by
    dsimp only [G]
    rw [scalar_L2_eq_dist (hf t L) (hf u L), scalar_L2_eq_dist (hw t) (hw u)]
    simpa only [f, w, native, r, pow_zero, div_one, toAmp_sub_eq, Pi.sub_apply] using
      native_scalar_L2_mismatch_eq (reference_dilation_pos L) 0 (hw t) (hw u)
  have hDate : Tendsto (fun q : I × B => dist (ampLp (scalar (w q.1))) (ampLp (scalar (w p.1))))
      (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (((continuation_scalar_ampLp_continuous A hI).comp continuous_fst).continuousAt (x := p)).tendsto
  have hDilate : Tendsto (fun q : I × B => dist (G p.1 q.2) (G p.1 p.2)) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (((native_dilation_continuous (hw p.1)).comp continuous_snd).continuousAt (x := p)).tendsto
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) (by
    simpa only [mul_zero, zero_add] using (hDate.const_mul 4).add hDilate)
  have hBound : dist (G q.1 q.2) (G p.1 q.2) ≤
      4 * dist (ampLp (scalar (w q.1))) (ampLp (scalar (w p.1))) := by
    rw [hScale]
    exact mul_le_mul_of_nonneg_right q.2.property.2 dist_nonneg
  exact (dist_triangle _ (G p.1 q.2) _).trans (add_le_add hBound le_rfl)

/-- At a specified depth a single finite annular bank separates both
native branches, with one positive edge over the whole date and dilation
slab. -/
theorem regularHeatScheduledTube_select_probes_at_depth {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (m : ℕ) :
    ∃ n : ℕ, ∃ probe : Fin n → Amp, ∃ e > (0 : ℝ),
      (∀ q, Annular (probe q) ∧ scalar (probe q) = probe q ∧ radialScalar (probe q)) ∧
      ∀ i : Bool, ∀ t ∈ regularHeatScheduledTubeSlab a m i, ∀ L ∈ Icc (1 / 4 : ℝ) 4,
        4 * e ≤ probePower probe (L • dilate L (toAmp units ((a.ref i).evolution.y t))) := by
  let B := Icc (1 / 4 : ℝ) 4
  let I (i : Bool) := regularHeatScheduledTubeSlab a m i
  let f (i : Bool) (p : I i × B) : Amp :=
    (p.2 : ℝ) • dilate p.2 (toAmp units ((a.ref i).evolution.y p.1))
  have hI (i : Bool) : IsCompact (I i) := isCompact_Icc
  let : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace (I false) := isCompact_iff_compactSpace.mp (hI false)
  let : CompactSpace (I true) := isCompact_iff_compactSpace.mp (hI true)
  let F := Sum.elim (f false) (f true)
  have hf (i : Bool) (p : I i × B) : Amplitude (f i p) :=
    reference_dilation_valid ((a.ref i).evolution.lift p.1).2.2.1 p.2
  have hSep (i : Bool) (p : I i × B) :
      ∃ q : Amp, Annular q ∧ scalar q = q ∧ radialScalar q ∧ pairAmp q (scalar (f i p)) ≠ 0 := by
    obtain ⟨n, q, e, he, hq, hPower⟩ :=
      continuation_select_native_probes (a.ref i).evolution p.1
    have hPos : 0 < probePower q (f i p) :=
      (mul_pos (by norm_num : (0 : ℝ) < 4) he).trans_le (hPower p.2 p.2.property)
    by_contra h
    have hZero (j : Fin n) : pairAmp (q j) (scalar (f i p)) = 0 := by
      by_contra hj
      exact h ⟨q j, (hq j).1, (hq j).2.1, (hq j).2.2, hj⟩
    simp [probePower, hZero] at hPos
  obtain ⟨n, p, e, he, hp, hPower⟩ := select_radial_annular_probes F
    (fun u => by cases u with | inl u => exact hf false u | inr u => exact hf true u)
    (continuous_sum_dom.mpr ⟨continuation_native_scalar_ampLp_continuous (a.ref false).evolution (hI false),
      continuation_native_scalar_ampLp_continuous (a.ref true).evolution (hI true)⟩)
    (fun u => by cases u with | inl u => exact hSep false u | inr u => exact hSep true u)
  refine ⟨n, p, e, he, hp, fun i t ht L hL => ?_⟩
  cases i
  · exact hPower (Sum.inl (⟨t, ht⟩, ⟨L, hL⟩))
  · exact hPower (Sum.inr (⟨t, ht⟩, ⟨L, hL⟩))

private theorem weight_eq_of_scalar_ae {n : ℕ} (probe : Fin n → Amp) (c : ℝ → ℝ)
    {u v : Amp} (h : (fun k => u k sc) =ᵐ[volume] (fun k => v k sc)) :
    weight probe c u = weight probe c v := by
  funext y
  have hS : scalar (DS.translate y u) =ᵐ[volume] scalar (DS.translate y v) := by
    filter_upwards [h] with k hk
    funext i
    cases i <;> simp [scalar, DS.translate, hk]
  unfold FractionSymbol.weight probePower
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    rw [realFrame_pair_congr (EventuallyEq.rfl (f := probe i)) hS])

/-- A scalar Lebesgue L² perturbation of the reference has a supported
probe weight, integrable weight and first moment, positive aperture
floor, and a Lipschitz bound on its recentered probe centre. -/
def regularHeatScheduledTubeProbeRow {n : ℕ} (probe : Fin n → Amp) (c : ℝ → ℝ)
    (u v : Amp) (H l K : ℝ) : Prop :=
  Function.support (weight probe c u) ⊆ closedBall (0 : Space3) H ∧
    Integrable (weight probe c u) ∧ Integrable (fun y => weight probe c u y • y) ∧
    l ≤ normalization probe c u ∧
    ‖centre probe c u‖ ≤ K * lpNorm (fun k => u k sc - v k sc) 2 volume

private theorem continuation_slab_probe_budget
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} (A : QG.Canonical.BH.Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {s : Schedule} {j : ℕ} (T : Stage s j)
    (hHit : ∀ t ∈ I, ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∃ y : Space3,
      0 < weight T.probe T.cutoff (L • dilate L (toAmp units (A.y t))) y) :
    ∃ d > (0 : ℝ), ∃ H > (0 : ℝ), ∃ l > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ t ∈ I, ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∀ u : Amp, Amplitude u →
        let v := L • dilate L (toAmp units (A.y t))
        lpNorm (fun k => u k sc - v k sc) 2 volume < d →
          regularHeatScheduledTubeProbeRow T.probe T.cutoff u v H l K := by
  let B := Icc (1 / 4 : ℝ) 4
  let : CompactSpace I := isCompact_iff_compactSpace.mp hI
  let : CompactSpace B := isCompact_iff_compactSpace.mp isCompact_Icc
  choose w hw hScalar hRad _ hAE using continuation_scalar_fourier_representative A
  let f (p : I × B) : Amp := (p.2 : ℝ) • dilate p.2 (w p.1)
  let v (p : I × B) : Amp := (p.2 : ℝ) • dilate p.2 (toAmp units (A.y p.1))
  have hf (p : I × B) : Amplitude (f p) := reference_dilation_valid (hw p.1) p.2
  have hv (p : I × B) : Amplitude (v p) := reference_dilation_valid (A.lift p.1).2.2.1 p.2
  have hRadial (p : I × B) : radialScalar (f p) := by
    intro k k' hkk'
    have h := hRad p.1 ((p.2 : ℝ) • k) ((p.2 : ℝ) • k') (by rw [norm_smul, norm_smul, hkk'])
    simp only [f, dilate, Pi.smul_apply, h]
  have hFV (p : I × B) : (fun k => f p k sc) =ᵐ[volume] (fun k => v p k sc) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
      (reference_dilation_pos p.2).ne').ae (hAE p.1)] with k hk
    change w p.1 ((p.2 : ℝ) • k) sc = toAmp units (A.y p.1) ((p.2 : ℝ) • k) sc at hk
    simp only [f, v, dilate, Pi.smul_apply, hk]
  have hContinuous : Continuous (fun p => ampLp (scalar (f p))) := by
    apply (continuation_native_scalar_ampLp_continuous A hI).congr
    intro p
    apply ampLp_congr (amplitude_scalar_part (hv p)) (amplitude_scalar_part (hf p))
    filter_upwards [(hFV p).symm] with k hk
    funext i
    cases i <;> simp [scalar, hk]
  have hH (p : I × B) : ∃ y : Space3, 0 < weight T.probe T.cutoff (f p) y := by
    rw [weight_eq_of_scalar_ae T.probe T.cutoff (hFV p)]
    exact hHit p.1 p.1.property p.2 p.2.property
  obtain ⟨d, hd, l, hl, H, hH₀, K, hK, hRow⟩ := regularHeatScheduledTube_compact_probe_margins T f hf
    hRadial (scalar_componentLp_continuous hf hContinuous) hH
  refine ⟨d, hd, H, hH₀, l, hl, K, hK, fun t ht L hL u hu => ?_⟩
  let p : I × B := (⟨t, ht⟩, ⟨L, hL⟩)
  have hDist : lpNorm (fun k => u k sc - f p k sc) 2 volume =
      lpNorm (fun k => u k sc - v p k sc) 2 volume :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae ((EventuallyEq.rfl (f := fun k => u k sc)).sub (hFV p)))
  change lpNorm (fun k => u k sc - v p k sc) 2 volume < d →
    regularHeatScheduledTubeProbeRow T.probe T.cutoff u (v p) H l K
  intro hNear
  simpa only [regularHeatScheduledTubeProbeRow, hDist] using hRow p u hu (hDist.trans_lt hNear)

/-- Fix the installed probe bank and cutoff before selecting the depth
cost. On each enlarged compact slab both branches and all native
dilations share one recentered probe budget. -/
theorem regularHeatScheduledTube_exists_depth_probe_budget {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} {j : ℕ} (T : Stage s j) (m : ℕ)
    (hHit : ∀ i : Bool, ∀ t ∈ regularHeatScheduledTubeSlab a m i,
      ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∃ y : Space3,
        0 < weight T.probe T.cutoff
          (L • dilate L (toAmp units ((a.ref i).evolution.y t))) y) :
    ∃ d > (0 : ℝ), ∃ H > (0 : ℝ), ∃ l > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ i : Bool, ∀ t ∈ regularHeatScheduledTubeSlab a m i, ∀ L ∈ Icc (1 / 4 : ℝ) 4,
        ∀ u : Amp, Amplitude u →
        let v := L • dilate L (toAmp units ((a.ref i).evolution.y t))
        lpNorm (fun k => u k sc - v k sc) 2 volume < d →
          regularHeatScheduledTubeProbeRow T.probe T.cutoff u v H l K := by
  choose d hd H hH l hl K hK hRow using fun i : Bool =>
    continuation_slab_probe_budget (a.ref i).evolution
      (show IsCompact (regularHeatScheduledTubeSlab a m i) from isCompact_Icc) T (hHit i)
  let h := max (H false) (H true)
  let b := min (l false) (l true)
  let k := max (K false) (K true)
  refine ⟨min (d false) (d true), lt_min (hd false) (hd true),
    h, (hH false).trans_le (le_max_left _ _), b, lt_min (hl false) (hl true),
    k, (hK false).trans (le_max_left _ _), fun i t ht L hL u hu hNear => ?_⟩
  have hi : min (d false) (d true) ≤ d i ∧ H i ≤ h ∧ b ≤ l i ∧ K i ≤ k := by
    cases i
    · exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _, min_le_right _ _, le_max_right _ _⟩
  obtain ⟨hS, hI, hM, hN, hC⟩ := hRow i t ht L hL u hu (hNear.trans_le hi.1)
  exact ⟨hS.trans (closedBall_subset_closedBall hi.2.1), hI, hM, hi.2.2.1.trans hN,
    hC.trans (mul_le_mul_of_nonneg_right hi.2.2.2 lpNorm_nonneg)⟩

open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private radialDyad_tendsto StageSchedule.dyadicDepth_eventually from QG.Scalar.Integration.Operations.DyadicClockMesh
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

/-- Pay the reciprocals of the scalar perturbation radius and aperture
floor, and the support and centre constants at the common clock depth.
The stage bank and cutoff act through a weight that agrees with the fixed
template. The aperture hit is required on the entire enlarged depth slab. -/
theorem regularHeatScheduledTube_exists_paid_probe_rows {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (base : Schedule) (A : ScheduleInputs) (T : Stage base 0)
    (hHit : ∀ m (i : Bool), ∀ t ∈ regularHeatScheduledTubeSlab a m i,
      ∀ L ∈ Icc (1 / 4 : ℝ) 4, ∃ y : Space3,
        0 < weight T.probe T.cutoff
          (L • dilate L (toAmp units ((a.ref i).evolution.y t))) y) :
    ∃ (d H l K W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
      (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (C : StageSchedule ((A.withFixedCost W hW).withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, C.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      (∀ n, 0 < d n ∧ 0 < H n ∧ 0 < l n ∧ 0 ≤ K n ∧
        (d n)⁻¹ ≤ W n ∧ K n ≤ W n ∧ H n ≤ W n ∧ (l n)⁻¹ ≤ W n) ∧
      let s := C.installedDyadicClockSchedule base (C.dyadicDepth_spacing p hStart hGap).1
      (∀ᶠ j in atTop,
        ReferenceActivationCost a s 10 j (r j ^ ScheduleInputs.exponent (s.m j)) ∧
        W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j)) ∧
      ∀ (S : ∀ j, Stage s j) (mReg : ℕ → ℕ),
        (∀ j u, weight (S j).probe (S j).cutoff u = weight T.probe T.cutoff u) →
        (∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
          (2 : ℝ) ^ (j / mReg j) ≤ s.band j) →
        ∀ᶠ j in atTop,
          (d (s.m j))⁻¹ ≤ 2 * s.band j ∧ K (s.m j) ≤ 2 * s.band j ∧
          ∀ R, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
            ∀ u : Amp, Amplitude u →
            let v := native R j (referencePath a i t)
            lpNorm (fun k => u k sc - v k sc) 2 volume < d (s.m j) →
              regularHeatScheduledTubeProbeRow (S j).probe (S j).cutoff u v
                (H (s.m j)) (l (s.m j)) (K (s.m j)) := by
  choose d hd H hH l hl K hK hRow using fun m =>
    regularHeatScheduledTube_exists_depth_probe_budget a T m (hHit m)
  let W (m : ℕ) := (d m)⁻¹ + K m + H m + (l m)⁻¹
  have hW (m : ℕ) : 0 ≤ W m := by
    dsimp only [W]
    exact add_nonneg (add_nonneg (add_nonneg (inv_nonneg.mpr (hd m).le) (hK m))
      (hH m).le) (inv_nonneg.mpr (hl m).le)
  have hCost (m : ℕ) :
      (d m)⁻¹ ≤ W m ∧ K m ≤ W m ∧ H m ≤ W m ∧ (l m)⁻¹ ≤ W m := by
    have hdn := inv_nonneg.mpr (hd m).le
    have hln := inv_nonneg.mpr (hl m).le
    dsimp only [W]
    exact ⟨by linarith [hK m, hH m], by linarith [hH m],
      by linarith [hK m], by linarith [hK m, hH m]⟩
  obtain ⟨B, hB, C, p, hStart, hGap, hPaid⟩ :=
    exists_paidReferenceActivationSchedule a base (A.withFixedCost W hW)
  let steps := C.dyadicDepth_spacing p hStart hGap
  let s := C.installedDyadicClockSchedule base steps.1
  have hm : s.m = C.dyadicDepth := rfl
  have hPay : ∀ᶠ j in atTop, W (s.m j) ≤ r j ^ ScheduleInputs.exponent (s.m j) := by
    filter_upwards [StageSchedule.dyadicDepth_eventually C, radialDyad_tendsto.eventually C.indexEventually]
      with j hj hStage
    have hw : W (s.m j) ≤ ((A.withFixedCost W hW).withFixedCost B hB).cost (s.m j) (r j) :=
      (le_max_right _ _).trans ((le_abs_self _).trans (le_max_left _ _))
    refine hw.trans ((le_abs_self _).trans ?_)
    rw [hm, hj]
    exact hStage.2.2.2.1 _ (Nat.le_succ _)
  refine ⟨d, H, l, K, W, hW, B, hB, C, p, hStart, hGap,
    fun n => ⟨hd n, hH n, hl n, hK n, hCost n⟩, hPaid.and hPay, ?_⟩
  intro S mReg hFixed hReg
  filter_upwards [hPay, hReg] with j hPay hReg
  have hCap := hPay.trans (activation_clockCap_le_band s j _ hReg.1 hReg.2.1 hReg.2.2)
  refine ⟨(hCost _).1.trans hCap, (hCost _).2.1.trans hCap, ?_⟩
  intro R hR i t ht u hu v hNear
  have hHeight : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
    apply max_le_max le_rfl
    exact_mod_cast (depth_four_le steps.1 steps.2 j)
  let τ := (a.ref i).evolution.launch 8 + t
  have hτ : τ ∈ regularHeatScheduledTubeSlab a (s.m j) i :=
    ⟨le_add_of_nonneg_right ht.1, add_le_add_right
      (ht.2.trans ((activation_relative_le_fourth s hR).trans
        (mul_le_mul_of_nonneg_left hHeight (by norm_num)))) _⟩
  have h := hRow (s.m j) i τ hτ (R / r j) (active_ratio R j hR) u hu hNear
  simpa only [regularHeatScheduledTubeProbeRow, normalization, FractionSymbol.centre, hFixed j u, v, native, τ, referencePath] using h

/-- Consume the paid recentered budget on the inverse-eighth placement
collar and obtain the original activation admission rows. -/
theorem regularHeatScheduledTube_paid_activation_admission_of_probe_budget {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} (S : ∀ j, Stage s j)
    (mReg : ℕ → ℕ) (ε : ℕ → Bool → ℝ) (hε : ∀ n i, 0 < ε n i)
    (X ρ d H l K : ℕ → ℝ)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    (hReg : ∀ᶠ j in atTop, 0 < mReg j ∧ mReg j ≤ (s.m j + 16)^2 ∧
      (2 : ℝ) ^ (j / mReg j) ≤ s.band j)
    (hWidth : ∀ᶠ j in atTop, ∀ i, ((ε (s.m j) i)⁻¹) ^ (2 : ℕ) ≤
      r j ^ ScheduleInputs.exponent (s.m j))
    (hConstants : ∀ j, 0 < d j ∧ 0 < H j ∧ 0 < l j)
    (hPlacement : ∀ᶠ j in atTop, 0 ≤ X j ∧ 0 < ρ j ∧ ρ j ≤ 1 / s.band j ^ (8 : ℕ))
    (hBudget : ∀ᶠ j in atTop,
      (d j)⁻¹ ≤ 2 * s.band j ∧ K j ≤ 2 * s.band j ∧
      ∀ R, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
        ∀ u : Amp, Amplitude u →
        let v := native R j (referencePath a i t)
        lpNorm (fun k => u k sc - v k sc) 2 volume < d j →
          regularHeatScheduledTubeProbeRow (S j).probe (S j).cutoff u v (H j) (l j) (K j)) :
    ∃ R₀ > (0 : ℝ), ∀ᶠ j in atTop,
      0 < H j + X j ∧ 0 < l j ∧
      (∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j, ∀ z : Amp, Amplitude z →
        ∀ x ∈ closedBall (0 : Space3) (X j),
        lpNorm (fun k => z k sc -
          DS.translate x (regularHeatScheduledTubeReference a γ) k sc) 2 volume < ρ j →
        xNorm 6 (dilatedEnergy (γ.val.1 / r j)⁻¹ (toEnergy units ((S j).radialData z)) -
          referencePath a γ.val.2.1 γ.val.2.2) < ε (s.m j) γ.val.2.1) ∧
      (∀ z ∈ regularHeatScheduledTubePlacedAmplitudes a s j R₀ (X j) (ρ j),
        let T := S j
        Function.support (weight T.probe T.cutoff z) ⊆ closedBall (0 : Space3) (H j + X j) ∧
        Integrable (weight T.probe T.cutoff z) ∧
        Integrable (fun y => weight T.probe T.cutoff z y • y) ∧
        l j ≤ normalization T.probe T.cutoff z) := by
  have hCap := hReg.mono fun j h => activation_clockCap_le_band s j _ h.1 h.2.1 h.2.2
  apply regularHeatScheduledTube_paid_activation_admission_rows a S ε hε X ρ d H l K
    ((hPaid.and hCap).mono fun _ h => referenceActivationCost_mono h.1 h.2)
    ((hWidth.and hCap).mono fun _ h i => (h.1 i).trans h.2)
  · filter_upwards [(s.slow s.band (by simp)).1.eventually_ge_atTop 2, hPlacement, hBudget]
      with j hBand hPlacement hBudget
    exact ⟨hBand, hPlacement.1, (hConstants j).1, (hConstants j).2.1, (hConstants j).2.2,
      hPlacement.2.1, hPlacement.2.2, hBudget.1, hBudget.2.1⟩
  · exact hBudget.mono fun j hj => hj.2.2

end QG.Scalar.Fields
