import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinatePrice
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeActivation
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
import QG.Scalar.Geometry.Dirichlet.PositionOrbit

/-! Order-zero forcing on the original placed scalar coefficient chart. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Integration (ScheduleInputs)
open QG.Scalar.Geometry NativeAperture NativeRadialRatio NativeCoefficientPlacedCover
open private meshWeight meshKernel sphericalOperator from QG.Scalar.Geometry.Radial.Mesh.RadialMeshSmoothCoordinates
open private moment_zero from QG.Scalar.Geometry.Dirichlet.Fourier
open private taper_interval from QG.Scalar.Geometry.Radial.Evolution.RadialQuantifiedWidth
open private amplitude_translated normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private scalarPhaseInsert scalarPhaseInsert_norm scheduledTube_spherical_norm
  mesh_coordinates_eq_kernel baseMeshSpectrum meshKernel_split
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeCoordinatePrice
open private tubeRatio_subpower_const tubeRatio_subpower_mul tubeRatio_subpower_add tubeRatio_subpower_pow
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth

variable {s : Schedule} {j : ℕ}

set_option maxHeartbeats 1800000

private theorem scheduledTube_bracket_taper_price (S : Stage s j) (hb : 1 ≤ s.band j)
    (m : ℕ) (k : Space3) : ‖bracket k ^ m * S.taper ‖k‖‖ ≤ (2 * s.band j) ^ m := by
  obtain ⟨hT₀, hT₁⟩ := taper_interval S ‖k‖
  have hBr₀ : 0 ≤ bracket k := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hBr₀ _) hT₀)]
  by_cases hk : ‖k‖ ≤ s.band j
  · have hBr : bracket k ≤ 2 * s.band j := by
      apply (Real.sqrt_le_iff).2
      refine ⟨by positivity, ?_⟩
      nlinarith only [pow_le_pow_left₀ (norm_nonneg k) hk 2,
        pow_le_pow_left₀ (by norm_num) hb 2]
    exact (mul_le_of_le_one_right (pow_nonneg hBr₀ m) hT₁).trans (pow_le_pow_left₀ hBr₀ hBr _)
  · rw [show S.taper ‖k‖ = 0 by linarith [S.taperStep.2.2.2.2 _ (le_of_not_ge hk)], mul_zero]
    positivity

private theorem scheduledTube_unit_weight_mem_price (S : Stage s j) (hb : 1 ≤ s.band j)
    (m : ℕ) {f : Space3 → ℂ} (hf : MemLp f 2 volume) :
    MemLp (fun k => meshWeight S 1 m k • f k) 2 volume ∧
      lpNorm (fun k => meshWeight S 1 m k • f k) 2 volume ≤
        (1024 * Real.sqrt units.hbar) * (8 * s.band j) ^ m * s.band j * lpNorm f 2 volume := by
  have hD : (1 : ℝ) ∈ Icc (1 / 4 : ℝ) 4 := ⟨by norm_num, by norm_num⟩
  simpa only [moment_zero, pow_zero, mul_one, one_smul] using
    regularHeatScheduledTube_weightedCoordinateMoment S hD hb m 0 hf

private theorem scheduledTube_tapered_reference_value (S : Stage s j) (hb : 1 ≤ s.band j)
    (m q : ℕ) {w : Amp} (hw : X m (toEnergy units (scalar w))) :
    lpNorm (fun k => meshWeight S 1 (m + q) k • w k sc) 2 volume ≤
      (2 * s.band j) ^ q * xNorm m (toEnergy units (scalar w)) := by
  let g (k : Space3) := xWeight m (toEnergy units (scalar w)) k sc
  let C := (2 * s.band j) ^ q
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : MemLp g 2 volume := hw.1 sc
  have hPrice : lpNorm g 2 volume ≤ xNorm m (toEnergy units (scalar w)) := by
    change lpNorm (fun k => xWeight m (toEnergy units (scalar w)) k sc) 2 volume ≤ _
    rw [← normAmp_scalar_eq_lpNorm hw]
    exact normAmp_scalar_part_le hw
  refine (lpNorm_mono_real (hg.norm.const_mul C) (fun k => ?_)).trans ?_
  · have he : meshWeight S 1 (m + q) k • w k sc = (bracket k ^ q * S.taper ‖k‖) • g k := by
      simp only [meshWeight, one_smul, one_pow, one_mul, g, xWeight, weightedAmp, toEnergy,
        scalar, sc, Sum.elim_inr, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_pow, pow_add]
      ring
    rw [he, norm_smul]
    exact mul_le_mul_of_nonneg_right (scheduledTube_bracket_taper_price S hb q k) (norm_nonneg _)
  · change lpNorm (C • (fun k => ‖g k‖)) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC, lpNorm_norm hg.aestronglyMeasurable]
    exact mul_le_mul_of_nonneg_left hPrice hC

/-- For a single chart value the actual recentring phase is unitary.
Only the scalar placement error incurs the full bandwidth loss. The
reference loses bandwidth powers only above its supplied energy order. -/
theorem regularHeatScheduledTube_coordinate_value_of_scalar_distance (S : Stage s j)
    (hb : 1 ≤ s.band j) (m q : ℕ) (c : Coeff S) {w : Amp} (hw : Amplitude w)
    (hW : X m (toEnergy units (scalar w))) :
    ‖coordinates (m + q) (toEnergy units (datum S c))‖ ≤
      (2 * s.band j) ^ q * xNorm m (toEnergy units (scalar w)) +
        ((1024 * Real.sqrt units.hbar) * (8 * s.band j) ^ (m + q) * s.band j) *
          lpNorm (fun k => amplitude S c k sc - w k sc) 2 volume := by
  let d := m + q
  let v := baseMeshSpectrum S 1 d c
  let u (k : Space3) := meshWeight S 1 d k • w k sc
  let e (k : Space3) := meshWeight S 1 d k • (amplitude S c k sc - w k sc)
  have hc := (amplitude_valid S c).1 sc
  have hv : MemLp v 2 volume := by
    change MemLp (fun k => meshWeight S 1 d k • amplitude S c ((1 : ℝ) • k) sc) 2 volume
    simpa only [one_smul] using (scheduledTube_unit_weight_mem_price S hb d hc).1
  have hu : MemLp u 2 volume := (scheduledTube_unit_weight_mem_price S hb d (hw.1 sc)).1
  have heNorm := (scheduledTube_unit_weight_mem_price S hb d (hc.sub (hw.1 sc))).2
  have hSplit : v = u + e := by
    funext k
    change meshWeight S 1 d k • amplitude S c (1 • k) sc =
      meshWeight S 1 d k • w k sc + meshWeight S 1 d k • (amplitude S c k sc - w k sc)
    rw [one_smul, ← smul_add, add_comm (w k sc), sub_add_cancel]
  have hD : ∀ y : Amp, dilatedEnergy 1 y = y := by intro y; ext x i; simp [dilatedEnergy]
  have hKernel : meshKernel S 1 d c =
      fourierKernel v ((1 : ℝ) • centre S.probe S.cutoff (amplitude S c)) := by
    simpa only [sub_self, zero_smul, Finset.sum_const_zero, add_zero] using
      meshKernel_split S one_pos d c c hv
  have hCoordinate := congrFun (mesh_coordinates_eq_kernel S one_pos d) c
  rw [hD] at hCoordinate
  rw [hCoordinate]
  change ‖scalarPhaseInsert (sphericalOperator (meshKernel S 1 d c))‖ ≤ _
  calc
    _ ≤ ‖sphericalOperator (meshKernel S 1 d c)‖ := by
      simpa only [one_mul] using scalarPhaseInsert.le_of_opNorm_le scalarPhaseInsert_norm
        (sphericalOperator (meshKernel S 1 d c))
    _ ≤ ‖meshKernel S 1 d c‖ := by
      change ‖(sphericalOperator.restrictScalars ℝ) (meshKernel S 1 d c)‖ ≤ _
      simpa only [one_mul] using (sphericalOperator.restrictScalars ℝ).le_of_opNorm_le
        scheduledTube_spherical_norm (meshKernel S 1 d c)
    _ ≤ _ := by
      rw [hKernel, fourierKernel_norm hv, Lp.norm_toLp, toReal_eLpNorm, hSplit]
      exact (lpNorm_add_le hu (by norm_num)).trans
        (add_le_add (scheduledTube_tapered_reference_value S hb m q hW) heNorm)

private theorem scheduledTube_scalar_energy_translate (w : Amp) (x : Space3) :
    toEnergy units (scalar (DS.translate x w)) = DS.translate x (toEnergy units (scalar w)) := by
  rw [scalar_translate]
  funext k i
  simp only [toEnergy, weightedAmp, DS.translate, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    mul_left_comm]

/-- The original placement radius determines the order-zero bound on
the entire chart. The reference Fourier norm is at the literal
continuation date and the native scale is the original active ratio. -/
theorem regularHeatScheduledTube_placed_coordinate_value {J : ℝ} (a : QG.Canonical.BH.Pair J)
    (S : Stage s j) (hb : 1 ≤ s.band j) (m q : ℕ) {R₀ H ρ : ℝ}
    (γ : regularHeatScheduledTubeActivationIndex s R₀ j)
    {c : Coeff S} (hc : c ∈ placedCoefficients S (regularHeatScheduledTubeReference a γ) H ρ) :
    ‖coordinates (m + q) (toEnergy units (datum S c))‖ ≤
      (2 * s.band j) ^ q * (2 * 4 ^ m) *
        xNorm m ((a.ref γ.val.2.1).evolution.y ((a.ref γ.val.2.1).evolution.launch 8 + γ.val.2.2)) +
        ((1024 * Real.sqrt units.hbar) * (8 * s.band j) ^ (m + q) * s.band j) * ρ := by
  obtain ⟨x, _, hx⟩ := hc
  let A := (a.ref γ.val.2.1).evolution
  let t := A.launch 8 + γ.val.2.2
  let w := regularHeatScheduledTubeReference a γ
  have hb₀ : 0 < s.band j := zero_lt_one.trans_le hb
  have hFourier := continuation_active_native_fourier A t γ.val.1 j γ.property.2.1
  have hw : Amplitude w := hFourier.1
  have hSmooth : SmoothEnergy (toEnergy units (scalar w)) := hFourier.2.1
  have hX : X m (toEnergy units (scalar (DS.translate x w))) := by
    rw [scheduledTube_scalar_energy_translate]
    exact X_translate (hSmooth m) x
  have hVal := regularHeatScheduledTube_coordinate_value_of_scalar_distance S hb m q c
    (amplitude_translated hw x) hX
  rw [scheduledTube_scalar_energy_translate, xNorm_translate] at hVal
  refine hVal.trans ((add_le_add (mul_le_mul_of_nonneg_left (hFourier.2.2 m) (by positivity))
    (mul_le_mul_of_nonneg_left hx.le (by positivity))).trans_eq ?_)
  dsimp only [A, t]
  ring

private theorem scheduledTube_inverse_eighth_subpower (s : Schedule) :
    subpower atTop r (fun j => (s.band j ^ (8 : ℕ))⁻¹) 0 := by
  intro ε hε
  filter_upwards [(s.slow s.band (by simp)).1.eventually_ge_atTop (1 : ℝ)] with j hb
  rw [zero_add, abs_of_nonneg (by positivity)]
  exact (inv_le_one_of_one_le₀ (one_le_pow₀ hb)).trans
    (Real.one_le_rpow (one_le_pow₀ (by norm_num)) hε.le)

/-- Pay the order-zero forcing input on the existing inverse-eighth
collar with the original order-ten clock row. Higher fixed Fourier
orders use the actual taper bandwidth. The price is subpower at the
original dyads and is common to both continuation branches. -/
theorem regularHeatScheduledTube_paid_orderZero_forcing_price {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (S : ∀ j, Stage s j) (n : ℕ)
    (hPaid : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j
      (r j ^ ScheduleInputs.exponent (s.m j)))
    {R₀ : ℝ} (H ρ : ℕ → ℝ)
    (hρ : ∀ᶠ j in atTop, ρ j ≤ (s.band j ^ (8 : ℕ))⁻¹) :
    ∃ F : ℕ → ℝ, (∀ j, 0 ≤ F j) ∧ subpower atTop r F 0 ∧
      ∀ᶠ j in atTop, ∀ γ : regularHeatScheduledTubeActivationIndex s R₀ j,
        ∀ c ∈ placedCoefficients (S j) (regularHeatScheduledTubeReference a γ) (H j) (ρ j),
          ‖coordinates (n + 5) (toEnergy units (datum (S j) c))‖ ≤ F j := by
  let m := min (n + 5) 10
  let q := n + 5 - m
  have hm : m ≤ 10 := min_le_right _ _
  have hSum : m + q = n + 5 := Nat.add_sub_of_le (min_le_left _ _)
  let C (j : ℕ) := r j ^ ScheduleInputs.exponent (s.m j)
  let F (j : ℕ) := (2 * s.band j) ^ q * (2 * 4 ^ m) * C j +
    ((1024 * Real.sqrt units.hbar) * (8 * s.band j) ^ (m + q) * s.band j) * (s.band j ^ (8 : ℕ))⁻¹
  have hBand (j : ℕ) : 0 < s.band j := (s.slow s.band (by simp)).2.2 j
  have hC (j : ℕ) : 0 ≤ C j := Real.rpow_nonneg (by unfold r; positivity) _
  have hClock : subpower atTop r C 0 :=
    regularHeatScheduledTube_subpower_of_paid_depth s C (.of_forall fun j => ⟨hC j, le_rfl⟩)
  have hBandPrice : subpower atTop r s.band 0 := (s.slow s.band (by simp)).2.1
  have hF : subpower atTop r F 0 := by
    apply tubeRatio_subpower_add
    · exact tubeRatio_subpower_mul (tubeRatio_subpower_mul
        (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 2) hBandPrice) q)
        (tubeRatio_subpower_const _)) hClock
    · exact tubeRatio_subpower_mul (tubeRatio_subpower_mul (tubeRatio_subpower_mul
        (tubeRatio_subpower_const (1024 * Real.sqrt units.hbar))
        (tubeRatio_subpower_pow (tubeRatio_subpower_mul (tubeRatio_subpower_const 8) hBandPrice) (m + q)))
        hBandPrice) (scheduledTube_inverse_eighth_subpower s)
  refine ⟨F, fun j => ?_, hF, ?_⟩
  · have hb := hBand j
    have hc := hC j
    dsimp only [F]
    positivity
  · filter_upwards [hPaid, hρ, (s.slow s.band (by simp)).1.eventually_ge_atTop (1 : ℝ)]
      with j hPay hWidth hb γ c hc
    let A := (a.ref γ.val.2.1).evolution
    let t := A.launch 8 + γ.val.2.2
    have hb₀ := hBand j
    have hDate : γ.val.2.2 ∈ Icc 0 (200 * s.h (j + 4)) :=
      ⟨γ.property.2.2.1, γ.property.2.2.2.trans (activation_relative_le_fourth s γ.property.2.1)⟩
    have hRef : xNorm m (A.y t) ≤ C j :=
      (lower_X hm ((A.lift t).2.1 10)).2.trans (hPay γ.val.2.1 γ.val.2.2 hDate).2
    rw [← hSum]
    exact (regularHeatScheduledTube_placed_coordinate_value a (S j) hb m q γ hc).trans
      (add_le_add (mul_le_mul_of_nonneg_left hRef (by positivity))
        (mul_le_mul_of_nonneg_left hWidth (by positivity)))

end QG.Scalar.Fields
