import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledAperturePrice
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledMultiplier
import QG.Scalar.Geometry.CalibrationNative.NativePairCoherent

/-! Coefficient derivative prices for the exact installed aperture. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeStageDifferentiation NativePairCoherent
open NativeCoefficientPlacedCover
open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private scheduled_partialFirst_profile
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledAperturePrice
open private scheduled_amplitude_norm_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry
open private scheduled_probe_map scheduled_probe_map_pointwise scheduled_probe_map_apply
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledMultiplier
open private amplitude_translated normAmp_translate_exact
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

set_option maxHeartbeats 800000

universe u

/-- Integrating over a fixed compact set pays only coefficient derivatives
of the integrand, at each fixed spatial position. -/
theorem regularHeatScheduled_compactIntegral_coeff_deriv_le
    {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set Space3} (hK : IsCompact K) {F : E × Space3 → V} {m : ℕ}
    (hF : ContDiff ℝ m F) (p : E) {D : ℝ}
    (hD : ∀ y ∈ K, ‖iteratedFDeriv ℝ m (fun q => F (q, y)) p‖ ≤ D) :
    ‖iteratedFDeriv ℝ m (compactIntegral K F) p‖ ≤ D * volume.real K := by
  induction m generalizing V with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hD
    exact regularHeatScheduled_compactIntegral_deriv_le hK hF p
      (fun y hy => by simpa only [norm_iteratedFDeriv_zero] using hD y hy)
  | succ m ih =>
    have hOne : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos m)
    have hInt : fderiv ℝ (compactIntegral K F) = compactIntegral K (partialFirst F) :=
      funext fun q => (compactIntegral_hasFDerivAt hOne hK q).fderiv
    have hSlice (y : Space3) : fderiv ℝ (fun q => F (q, y)) = fun q => partialFirst F (q, y) :=
      funext fun q => ((hOne.differentiable one_ne_zero (q, y)).hasFDerivAt.comp q
        (hasFDerivAt_prodMk_left q y)).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hInt]
    apply ih (scheduled_partialFirst_profile hF (p, 0)).1
    intro y hy
    rw [← hSlice, norm_iteratedFDeriv_fderiv]
    exact hD y hy

/-- For fixed probe count and cutoff, all positive-order derivatives have
a global price on the probe values. Beyond the plateau they vanish. -/
theorem regularHeatScheduled_aperture_cutoff_profile {n : ℕ} {cut : ℝ → ℝ}
    {e : ℝ} (he : 0 < e) (hCut : step cut e (2 * e)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ (0 : ℝ), ∀ u : Fin n → ℂ,
      ‖iteratedFDeriv ℝ m (fun v : Fin n → ℂ => cut (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C := by
  let P (u : Fin n → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2
  let G := cut ∘ P
  have hP : ContDiff ℝ m P :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ
  have hG := (hCut.2.1 m).comp hP
  let K := closedBall (0 : Fin n → ℂ) (Real.sqrt (2 * e))
  obtain ⟨C, hC⟩ := ((show IsCompact K from isCompact_closedBall _ _).image
    (hG.continuous_iteratedFDeriv le_rfl).norm).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun u => ?_⟩
  change ‖iteratedFDeriv ℝ m G u‖ ≤ max 0 C
  by_cases h : P u ≤ 2 * e
  · have hu : u ∈ K := by
      apply mem_closedBall_zero_iff.mpr
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
      apply (le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Real.sqrt_nonneg _))
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * e)]
      exact (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)).trans h
    exact (hC (mem_image_of_mem _ hu)).trans (le_max_right _ _)
  · have hEq : G =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
      filter_upwards [hP.continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds (lt_of_not_ge h))] with v hv
      exact hCut.2.2.2.2 _ (le_of_lt hv)
    rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    exact le_max_left _ _

/-- The probe pairings at a fixed translation are real-linear in the original
complex sup-norm coefficients. The norm of the map is at most the mesh rank
times the sum of the fixed probe norms, uniformly in the translation. -/
theorem regularHeatScheduled_aperture_weight_coeff_deriv_le
    {s : Schedule} {j : ℕ} (S : Stage s j) (m : ℕ) (p : Coeff S) (y : Space3)
    {C : ℝ} (hC : 0 ≤ C)
    (hCut : ∀ u : Fin S.count → ℂ,
      ‖iteratedFDeriv ℝ m (fun v : Fin S.count → ℂ => S.cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun q => weightIntegrand S (q, y)) p‖ ≤
      C * ((∑ i, normAmp (S.probe i)) * (S.modes.d : ℝ)) ^ m := by
  let probe (i : Fin S.count) := DS.translate (-y) (S.probe i)
  let L := scheduled_probe_map S probe
  let K : ℝ := ∑ i, normAmp (S.probe i)
  let G (u : Fin S.count → ℂ) := S.cutoff (∑ i, ‖u i‖ ^ 2)
  have hp (i : Fin S.count) : Amplitude (probe i) := amplitude_translated (S.probes i).1.1 (-y)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => by
    rw [← ampLp_norm (S.probes i).1.1]
    exact norm_nonneg _
  have hL : ‖L‖ ≤ K * (S.modes.d : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (Nat.cast_nonneg _))
    intro q
    have h := scheduled_probe_map_pointwise S hp q
    simp only [probe, normAmp_translate_exact] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (scheduled_amplitude_norm_le S q) hK).trans_eq
      (mul_assoc ..).symm)
  have hG : ContDiff ℝ m G :=
    (S.cutoffStep.2.1 m).comp (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ)
  have hEq : (fun q => weightIntegrand S (q, y)) = G ∘ L := by
    funext q
    unfold weightIntegrand QG.Canonical.BH.FractionSymbol.weight probePower
    change S.cutoff (∑ i, ‖pairAmp (S.probe i) (scalar (DS.translate y (amplitude S q)))‖ ^ 2) =
      S.cutoff (∑ i, ‖L q i‖ ^ 2)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show L q i = pairAmp (probe i) (amplitude S q) from scheduled_probe_map_apply S hp q i,
      show pairAmp (probe i) (amplitude S q) =
        pairAmp (S.probe i) (DS.translate y (amplitude S q)) from pairAmp_translate_probe _ _ _,
      pair_scalar (S.probes i).2]
  rw [hEq, L.iteratedFDeriv_comp_right hG p le_rfl]
  have hBound := (iteratedFDeriv ℝ m G (L p)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hBound
  exact hBound.trans (mul_le_mul (hCut _) (pow_le_pow_left₀ (norm_nonneg _) hL m)
    (pow_nonneg (norm_nonneg _) _) hC)

/-- On an admitted open chart the original Lebesgue aperture has the
fixed-probe coefficient price times the volume of its paid support ball. -/
theorem regularHeatScheduled_aperture_paid_coeff_deriv_le
    {s : Schedule} {j : ℕ} (S : Stage s j) {U : Set (Coeff S)} (hU : IsOpen U)
    {H : ℝ} (hSupport : ∀ q ∈ U,
      Function.support (weight S.probe S.cutoff (amplitude S q)) ⊆ closedBall (0 : Space3) H)
    (m : ℕ) {p : Coeff S} (hp : p ∈ U) {C : ℝ} (hC : 0 ≤ C)
    (hCut : ∀ u : Fin S.count → ℂ,
      ‖iteratedFDeriv ℝ m (fun v : Fin S.count → ℂ => S.cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (aperture S) p‖ ≤
      (C * ((∑ i, normAmp (S.probe i)) * (S.modes.d : ℝ)) ^ m) *
        volume.real (closedBall (0 : Space3) H) := by
  have hEq : aperture S =ᶠ[𝓝 p] compactIntegral (closedBall 0 H) (weightIntegrand S) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => not_not.mp fun h => hy (hSupport q hq h))
  rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds]
  exact regularHeatScheduled_compactIntegral_coeff_deriv_le (isCompact_closedBall _ _)
    (weight_contDiff S m) p (fun y _ => regularHeatScheduled_aperture_weight_coeff_deriv_le S m p y hC hCut)

/-- A common probe count and cutoff give one coefficient-space cutoff
constant through order four for all supplied stages. -/
theorem regularHeatScheduled_aperture_same_cutoff_profile
    {s : Schedule} (S : ∀ j, Stage s j) {n : ℕ} {cut : ℝ → ℝ}
    {e : ℝ} (he : 0 < e) (hCut : step cut e (2 * e))
    (hCount : ∀ j, (S j).count = n) (hSame : ∀ j, (S j).cutoff = cut) :
    ∃ C ≥ (0 : ℝ), ∀ j m, 1 ≤ m → m ≤ 4 → ∀ u : Fin (S j).count → ℂ,
      ‖iteratedFDeriv ℝ m (fun v : Fin (S j).count → ℂ => (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C := by
  classical
  have h (m : Fin 4) := regularHeatScheduled_aperture_cutoff_profile (n := n) he hCut
    (m.val + 1) (by omega)
  choose C hC hBound using h
  refine ⟨∑ m, C m, Finset.sum_nonneg (fun m _ => hC m), ?_⟩
  intro j m hm hm₄
  let k : Fin 4 := ⟨m - 1, by omega⟩
  have hk : k.val + 1 = m := by dsimp [k]; omega
  have hFixed := hBound k
  rw [hk, ← hCount j, ← hSame j] at hFixed
  exact fun u => (hFixed u).trans
    (Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ k))

/-- The recentered probe margin on the reference neighborhood transfers
to every coefficient of the placed chart. The aperture floor is
translation invariant, and the support radius pays the placement radius. -/
theorem regularHeatScheduled_aperture_placed_margins
    {s : Schedule} {j : ℕ} (S : Stage s j) {w : Amp} (hw : Amplitude w)
    {X ρ H lower : ℝ}
    (hMargin : ∀ z : Amp, Amplitude z →
      lpNorm (fun k => z k sc - w k sc) 2 volume < ρ →
      Function.support (weight S.probe S.cutoff z) ⊆ closedBall (0 : Space3) H ∧
      lower ≤ normalization S.probe S.cutoff z) :
    ∀ p ∈ placedCoefficients S w X ρ,
      lower ≤ aperture S p ∧
      Function.support (weight S.probe S.cutoff (amplitude S p)) ⊆ closedBall (0 : Space3) (H + X) := by
  rintro p ⟨x, hx, hNear⟩
  let z := amplitude S p
  let u := DS.translate (-x) z
  have hUndo : DS.translate (-x) (DS.translate x w) = w := by
    rw [QG.Canonical.BH.FractionSymbol.translate_add, neg_add_cancel, translate_zero_amp]
  have hBack : DS.translate x u = z := by
    change DS.translate x (DS.translate (-x) z) = z
    rw [QG.Canonical.BH.FractionSymbol.translate_add, add_neg_cancel, translate_zero_amp]
  have hMoved := scalar_L2_distance_translate (amplitude_valid S p) (amplitude_translated hw x) (-x)
  rw [hUndo] at hMoved
  have hU : lpNorm (fun k => u k sc - w k sc) 2 volume < ρ := hMoved.trans_lt hNear
  obtain ⟨hSupp, hLower⟩ := hMargin u (amplitude_translated (amplitude_valid S p) (-x)) hU
  refine ⟨?_, ?_⟩
  · change lower ≤ normalization S.probe S.cutoff z
    rw [← hBack, stage_normalization_translate]
    exact hLower
  · intro y hy
    change weight S.probe S.cutoff z y ≠ 0 at hy
    rw [← hBack, stage_weight_translate] at hy
    have hy' := mem_closedBall_zero_iff.mp (hSupp hy)
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖y‖ = ‖y + x - x‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖y + x‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ H + X := add_le_add hy' (mem_closedBall_zero_iff.mp hx)

end QG.Scalar.Fields
