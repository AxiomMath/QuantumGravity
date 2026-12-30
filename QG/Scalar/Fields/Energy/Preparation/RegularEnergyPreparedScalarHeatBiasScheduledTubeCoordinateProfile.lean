import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateValue
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCentreBounds
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeBandTail
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRank

/-! Fourier coordinate jets on the original placed coefficient charts. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Nat Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeCoefficientPlacedCover NativeMeshSmooth
open QG.Scalar.Integration (ScheduleInputs)

open private amplitude_translated normAmp_scalar_part_le normAmp_translate_exact
  scalar_L2_eq_dist from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private mesh_orthonormal from QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice
open private scheduledTube_native_norm_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeBandTail
open private scheduledTube_momentFactor
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinatePrice
open private scheduledTube_inverse_eighth_subpower
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinateValue
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_add
  tubeRatio_subpower_max tubeRatio_subpower_pow tubeRatio_subpower_sum tubeRatio_quotient_subpower
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

variable {s : Schedule} {j : ℕ}

set_option maxHeartbeats 1600000

private theorem scheduledTube_placed_scalar_norm_le (S : Stage s j) {w : Amp}
    (hw : Amplitude w) {X ρ : ℝ} {p : Coeff S} (hp : p ∈ placedCoefficients S w X ρ) :
    lpNorm (fun k => amplitude S p k sc) 2 volume ≤ normAmp (scalar w) + ρ := by
  obtain ⟨x, _, hx⟩ := hp
  let z := amplitude S p
  let v := DS.translate x w
  have hz : Amplitude z := amplitude_valid S p
  have hv : Amplitude v := amplitude_translated hw x
  change lpNorm (fun k => z k sc - v k sc) 2 volume < ρ at hx
  calc
    _ = ‖ampLp (scalar z)‖ := by
      rw [ampLp_norm (amplitude_scalar_part hz), normAmp_scalar_eq_lpNorm hz]
    _ ≤ ‖ampLp (scalar v)‖ + dist (ampLp (scalar z)) (ampLp (scalar v)) := by
      simpa only [dist_zero_right, add_comm] using dist_triangle (ampLp (scalar z)) (ampLp (scalar v)) 0
    _ ≤ normAmp (scalar w) + ρ := by
      rw [scalar_L2_eq_dist hz hv, ampLp_norm (amplitude_scalar_part hv)]
      have hNorm : normAmp (scalar v) = normAmp (scalar w) := by
        rw [show v = DS.translate x w from rfl, scalar_translate, normAmp_translate_exact]
      exact add_le_add hNorm.le hx.le

private theorem scheduledTube_scalar_mode_sum_le (S : Stage s j) :
    (∑ i, lpNorm (fun k => S.modes.b i k sc) 2 volume) ≤ (S.modes.d : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin S.modes.d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← normAmp_scalar_eq_lpNorm (S.modes.valid i)]
      refine (normAmp_scalar_part_le (S.modes.valid i)).trans_eq ?_
      rw [← ampLp_norm (S.modes.valid i)]
      exact (mesh_orthonormal S.modes).norm_eq_one i
    _ = _ := by simp

private theorem scheduledTube_ball_volume_subpower (H : ℕ → ℝ)
    (hH₀ : ∀ᶠ j in atTop, 0 ≤ H j) (hH : subpower atTop r H 0) :
    subpower atTop r (fun j => volume.real (closedBall (0 : Space3) (H j))) 0 := by
  apply tubeRatio_subpower_of_paid_le
    (tubeRatio_subpower_mul (tubeRatio_subpower_const (4 * Real.pi / 3))
      (tubeRatio_subpower_pow hH 3))
  filter_upwards [hH₀] with j hj
  refine ⟨measureReal_nonneg, le_of_eq ?_⟩
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hj, ENNReal.toReal_ofReal (by positivity)]
  ring

private theorem scheduledTube_unit_dilation (y : Amp) : dilatedEnergy 1 y = y := by
  funext k i
  simp [dilatedEnergy]

/-- At fixed trace order, the original tapered and recentered coordinates
have a common subpower jet profile on all admitted inverse-eighth placed
charts. The radius of the translated weight support and the reciprocal
aperture floor have their own budget rows. The cutoff derivative price
and norm sum belong to that stage's paid bank. -/
theorem regularHeatScheduledTube_paid_coordinate_profile {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (S : ∀ j, Stage s j) (n : ℕ)
    (C : ℕ → ℝ) (hC : subpower atTop r C 0)
    (hCut : ∀ᶠ j in atTop, 1 ≤ C j ∧
      ∀ k, 1 ≤ k → k ≤ n → ∀ u : Fin (S j).count → ℂ,
        ‖iteratedFDeriv ℝ k (fun v : Fin (S j).count → ℂ =>
          (S j).cutoff (∑ i, ‖v i‖ ^ 2)) u‖ ≤ C j)
    (hProbe : subpower atTop r (fun j => ∑ i, normAmp ((S j).probe i)) 0)
    (hModes : ∀ᶠ j in atTop, (S j).modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    {R₀ : ℝ} (X ρ H l : ℕ → ℝ)
    (hρ : ∀ᶠ j in atTop, ρ j ≤ (s.band j ^ (8 : ℕ))⁻¹)
    (hMargins : ∀ᶠ j in atTop, 0 ≤ H j + X j ∧ 0 < l j)
    (hRadius : subpower atTop r (fun j => H j + X j) 0)
    (hFloor : subpower atTop r (fun j => (l j)⁻¹) 0)
    (hAdmit : ∀ᶠ j in atTop, ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
      ∀ p ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference a γ) (X j) (ρ j),
        l j ≤ aperture (S j) p ∧
        Function.support (weight (S j).probe (S j).cutoff (amplitude (S j) p)) ⊆
          closedBall (0 : Space3) (H j + X j)) :
    ∃ F B : ℕ → ℝ, (∀ j, 1 ≤ F j ∧ 1 ≤ B j) ∧ subpower atTop r F 0 ∧ subpower atTop r B 0 ∧
      ∀ᶠ j in atTop, ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        let I := placedCoefficients (S j) (regularHeatScheduledTubeReference a γ) (X j) (ρ j)
        (∀ m, ContDiffOn ℝ ∞ (fun p => coordinates m (toEnergy units (datum (S j) p))) I) ∧
        ∀ d ≤ n, ∀ p ∈ I,
          ‖iteratedFDeriv ℝ d (fun q => coordinates (n + 5) (toEnergy units (datum (S j) q))) p‖ ≤
            F j * B j ^ d := by
  classical
  obtain ⟨F₀, _, hF₀, hValue⟩ := regularHeatScheduledTube_paid_orderZero_forcing_price a S n hPaid X ρ hρ
  obtain ⟨K, _, hNative⟩ := scheduledTube_native_norm_le a
  have hRank : subpower atTop r (fun j => ((S j).modes.d : ℝ)) 0 := by
    apply tubeRatio_subpower_of_paid_le (regularHeatScheduledTube_rank_subpower s)
    filter_upwards [hModes] with j hj
    exact ⟨Nat.cast_nonneg _, by rw [hj]⟩
  let V j := volume.real (closedBall (0 : Space3) (H j + X j))
  let W j := C j * ((∑ i, normAmp ((S j).probe i)) * ((S j).modes.d : ℝ))
  let Q j k := regularHeatScheduledQuotientPrice (l j) (max 1 (V j) * W j)
    (fun i => (H j + X j) * V j * W j ^ i) k
  let A j := 1 + ∑ k ∈ Finset.range (n + 1), |Q j k|
  let D j := r j ^ ScheduleInputs.exponent (s.m j)
  let U j := K * D j + (s.band j ^ (8 : ℕ))⁻¹ + ((S j).modes.d : ℝ)
  let P j := ((n ! : ℝ) * (3 : ℝ) ^ n * scheduledTube_momentFactor s j (n + 5) n) * U j
  have hD j : 0 ≤ D j := Real.rpow_nonneg (by unfold r; positivity) _
  have hA j : 1 ≤ A j := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hV := scheduledTube_ball_volume_subpower (fun j => H j + X j)
    (hMargins.mono fun _ h => h.1) hRadius
  have hW := tubeRatio_subpower_mul hC (tubeRatio_subpower_mul hProbe hRank)
  have hQ (k : ℕ) : subpower atTop r (fun j => Q j k) 0 :=
    tubeRatio_quotient_subpower hFloor
      (tubeRatio_subpower_mul (tubeRatio_subpower_max (tubeRatio_subpower_const 1) hV) hW) k
      (fun i _ => tubeRatio_subpower_mul (tubeRatio_subpower_mul hRadius hV) (tubeRatio_subpower_pow hW i))
  have hA' : subpower atTop r A 0 := by
    apply tubeRatio_subpower_add (tubeRatio_subpower_const 1)
    apply tubeRatio_subpower_sum
    intro k _ ε hε
    simpa only [abs_abs] using hQ k ε hε
  have hD' : subpower atTop r D 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s D (.of_forall fun j => ⟨hD j, le_rfl⟩)
  have hU : subpower atTop r U 0 :=
    tubeRatio_subpower_add (tubeRatio_subpower_add
      (tubeRatio_subpower_mul (tubeRatio_subpower_const K) hD')
      (scheduledTube_inverse_eighth_subpower s)) hRank
  have hb' : subpower atTop r s.band 0 := (s.slow s.band (by simp)).2.1
  have hP' : subpower atTop r P 0 :=
    tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_const ((n ! : ℝ) * (3 : ℝ) ^ n))
      (tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_mul
        (tubeRatio_subpower_const (1024 * Real.sqrt units.hbar))
        (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 8) hb') (n + 5)))
        (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 4) hb') n)) hb')) hU
  let F j := max 1 (F₀ j)
  let B j := max 1 (P j) * (2 * A j)
  have hBcommon j : 1 ≤ B j :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (by linarith [hA j])
  refine ⟨F, B, fun j => ⟨le_max_left _ _, hBcommon j⟩,
    tubeRatio_subpower_max (tubeRatio_subpower_const 1) hF₀,
    tubeRatio_subpower_mul (tubeRatio_subpower_max (tubeRatio_subpower_const 1) hP')
      (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hA'), ?_⟩
  filter_upwards [hValue, hρ, hPaid, hMargins, hAdmit, hCut,
    (s.slow s.band (by simp)).1.eventually_ge_atTop (1 : ℝ)]
    with j hValue hWidth hClock hMargins hAdmit hCut hb γ
  let T := S j
  let w := regularHeatScheduledTubeReference a γ
  let I := placedCoefficients T w (X j) (ρ j)
  have hw : Amplitude w := (continuation_active_native_fourier (a.ref γ.val.2.1).evolution
    ((a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2) γ.val.1 j γ.property.2.1).1
  have hI := isOpen_placedCoefficients T hw (X j) (ρ j)
  obtain ⟨hc, hcJet⟩ := regularHeatScheduledTube_centre_cutoff_price T hCut.1 hCut.2 hI hMargins.1 hMargins.2
    (fun p hp => (hAdmit γ p hp).2) (fun p hp => (hAdmit γ p hp).1)
  refine ⟨fun m => contDiffOn_infty.mpr fun k p hp => ?_, fun d hd p hp => ?_⟩
  · simpa only [scheduledTube_unit_dilation] using
      (mesh_coordinates_contDiffAt T p (hMargins.2.trans_le (hAdmit γ p hp).1)
        (D := 1) zero_lt_one m k).contDiffWithinAt
  · obtain rfl | hd₀ := eq_or_ne d 0
    · simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using
        (hValue γ p hp).trans (le_max_right 1 (F₀ j))
    have hBase k (hk₀ : 1 ≤ k) (hk : k ≤ n) :
        ‖iteratedFDeriv ℝ k (fun q => centre T.probe T.cutoff (amplitude T q)) p‖ ≤ A j ^ k := by
      have hSum := Finset.single_le_sum (f := fun k => |Q j k|)
        (fun i _ => abs_nonneg (Q j i)) (Finset.mem_range.mpr (show k < n + 1 by omega))
      exact (hcJet k hk p hp).trans ((le_abs_self (Q j k)).trans
        (hSum.trans ((le_add_of_nonneg_left zero_le_one).trans
          (le_self_pow₀ (hA j) (by omega)))))
    have hJet := regularHeatScheduledTube_weightedCoordinateJet T
      (D := 1) (by constructor <;> norm_num) hb hI n (n + 5) hp (hA j)
      (by simpa only [one_smul] using hc)
      (fun k hk₀ hk => by simpa only [one_smul] using hBase k hk₀ hk) d hd
    simp only [scheduledTube_unit_dilation] at hJet
    have hUj :
        lpNorm (fun k => amplitude T p k sc) 2 volume +
          (∑ i, lpNorm (fun k => T.modes.b i k sc) 2 volume) ≤ U j := by
      have hN : normAmp (scalar w) ≤ K * D j :=
        hNative (hD j) hClock γ.property.2.1 γ.val.2.1 γ.val.2.2 γ.property.2.2
      exact add_le_add ((scheduledTube_placed_scalar_norm_le T hw hp).trans
        (add_le_add hN hWidth)) (scheduledTube_scalar_mode_sum_le T)
    calc
      _ ≤ P j * (2 * A j) ^ d := hJet.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUj
          (by dsimp [scheduledTube_momentFactor]; positivity)) (by positivity [hA j]))
      _ ≤ max 1 (P j) ^ d * (2 * A j) ^ d :=
        mul_le_mul_of_nonneg_right ((le_max_right 1 _).trans
          (le_self_pow₀ (le_max_left 1 (P j)) hd₀)) (by positivity [hA j])
      _ = B j ^ d := (mul_pow ..).symm
      _ ≤ F j * B j ^ d :=
        le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (hBcommon j)) _) (le_max_left _ _)

end QG.Scalar.Fields
