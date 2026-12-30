import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsNativeMargin
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeInverseEighth

/-! Full Fourier-energy accuracy of the native mesh on the translated references. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson QG.Scalar.Geometry
open QG.Canonical.BH (native)
open QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private toEnergy_native_ae from QG.Scalar.Geometry.CalibrationNative.NativeFreeLowSlope
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private native_project_amplitude from QG.Scalar.Geometry.Radial.Mesh.RadialNativeScalarStrong
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private amplitude_congr xWeight_congr from QG.Scalar.Geometry.Spacetime.Restart
open private scheduled_amplitude_norm_le
  from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry
open private energy_translate from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeMeshEnergy
open private active_real_pos from QG.Scalar.Geometry.Radial.Mesh.RadialActivationDates
open private scalarOnly_native from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedBoundsNativeMargin

set_option maxHeartbeats 1200000

private theorem nativeOuterEnergyMultiplier (m : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    let K := {k : Space3 | ‖k‖ ≤ 2 * b}
    let w (k : Space3) := K.indicator (fun k => bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)) k
    let A := 3 ^ m * (2 * Real.sqrt units.hbar) * b ^ (m+1)
    Measurable w ∧ ∀ k, |w k| ≤ A * bracket k ^ 0 := by
  intro K w A
  have hK : MeasurableSet K := measurableSet_le measurable_norm measurable_const
  have hw : Measurable w := by
    dsimp only [w, bracket]
    exact (by fun_prop : Measurable (fun k : Space3 =>
      Real.sqrt (1 + ‖k‖ ^ 2) ^ m * Real.sqrt (units.hbar * ‖k‖))).indicator hK
  have hLo (k : Space3) : |w k| ≤ A * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ K
    · rw [show w k = bracket k ^ m * Real.sqrt (units.hbar * ‖k‖) from indicator_of_mem hk _,
        abs_of_nonneg (mul_nonneg (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) _) (Real.sqrt_nonneg _))]
      have hkn : ‖k‖ ≤ 2 * b := hk
      have hbb : b ≤ b ^ 2 := le_self_pow₀ hb (by decide)
      have hBracket : bracket k ≤ 3 * b :=
        (Real.sqrt_le_iff).2 ⟨by positivity, by
          nlinarith only [pow_le_pow_left₀ (norm_nonneg k) hkn 2, hbb, hb]⟩
      have hRoot : Real.sqrt ‖k‖ ≤ 2 * b :=
        (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith only [hkn, hbb, hb]⟩
      rw [Real.sqrt_mul units.quantum.le]
      refine (mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hBracket m)
        (mul_le_mul_of_nonneg_left hRoot (Real.sqrt_nonneg _)) (by positivity) (by positivity)).trans_eq ?_
      dsimp only [A]
      rw [mul_pow, pow_succ]
      ring
    · rw [show w k = 0 from indicator_of_notMem hk _, abs_zero]
      dsimp [A]
      positivity
  exact ⟨hw, hLo⟩

/-- The complete outer-band energy cost on a retained coefficient
increment. It is independent of every annular lower edge. -/
theorem nativeStage_coefficient_energy_le {s : Schedule} {j m : ℕ} (S : Stage s j)
    (hModes : S.modes = (nativeRadialMeshSpeciesCoordinates s j).modes)
    (p q : NativeAperture.Coeff S) :
    let z := NativeAperture.amplitude S p - NativeAperture.amplitude S q
    X m (toEnergy units z) ∧ xNorm m (toEnergy units z) ≤
      (3 ^ m * (2 * Real.sqrt units.hbar) * s.band j ^ (m+1)) *
        ((S.modes.d : ℝ) * dist p q) := by
  intro z
  let C := nativeRadialMeshSpeciesCoordinates s j
  have hb : 1 ≤ s.band j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hz : z = NativeAperture.amplitude S (p - q) := by
    simp only [z, NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hAmp : Amplitude z := hz.symm ▸ NativeAperture.amplitude_valid S (p - q)
  have h0 : X 0 z := by
    change Amplitude (xWeight 0 z)
    rw [show xWeight 0 z = z by funext k; simp [xWeight, weightedAmp]]
    exact hAmp
  let K := {k : Space3 | ‖k‖ ≤ 2 * s.band j}
  let w (k : Space3) := K.indicator (fun k => bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)) k
  have hSupport (k : Space3) (hk : k ∉ K) : z k = 0 := by
    rw [hz]
    simp only [NativeAperture.amplitude, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hBasis : ∀ (M : DS.Modes), M = C.modes → ∀ i : Fin M.d, M.b i k = 0 := by
      intro M hM
      subst M
      intro i
      exact Function.notMem_support.mp fun hi =>
        hk (nativeRadialMeshSpeciesCoordinates_band s j i (subset_closure hi))
    rw [hBasis S.modes hModes i, smul_zero]
  have hwEq : xWeight m (toEnergy units z) = weightedAmp z w := by
    funext k
    by_cases hk : k ∈ K
    · simp [xWeight, toEnergy, weightedAmp, w, hk, smul_smul]
    · simp [xWeight, toEnergy, weightedAmp, w, hk, hSupport k hk]
  obtain ⟨hw, hBound⟩ := nativeOuterEnergyMultiplier m hb
  obtain ⟨hX, hN⟩ := weighted_amplitude_of_X h0 hw hBound
  refine ⟨?_, ?_⟩
  · change Amplitude (xWeight m (toEnergy units z))
    rw [hwEq]
    exact hX
  · unfold xNorm
    rw [hwEq]
    refine hN.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Dirichlet.xNorm_zero_eq_normAmp, hz, dist_eq_norm]
    exact scheduled_amplitude_norm_le S (p - q)

/-- The low part of the full reference mesh error uses the ordinary
amplitude loss, while the high part uses the smooth input's energy
tail. The cutoff here is the actual outer support of the retained
mesh, including its Cartesian TT block. -/
theorem nativeRadialPhysicalProject_reference_energy_le (s : Schedule) (j m q : ℕ)
    {z : Amp} (hz : Amplitude z) (hZ : X (m+q) (toEnergy units z)) :
    let b := s.band j
    let error := nativeRadialPhysicalProject s j z - z
    X m (toEnergy units error) ∧ xNorm m (toEnergy units error) ≤
      (3 ^ m * (2 * Real.sqrt units.hbar) * b ^ (m+1)) * normAmp error +
        (2 * b)⁻¹ ^ q * xNorm (m+q) (toEnergy units z) := by
  intro b error
  let K := {k : Space3 | ‖k‖ ≤ 2 * b}
  let w (k : Space3) := K.indicator (fun k => bracket k ^ m * Real.sqrt (units.hbar * ‖k‖)) k
  let u (k : Space3) := Kᶜ.indicator (fun k => -(bracket k ^ m)) k
  let A := 3 ^ m * (2 * Real.sqrt units.hbar) * b ^ (m+1)
  let B := (2 * b)⁻¹ ^ q
  have hb : 1 ≤ b := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hbpos := zero_lt_one.trans_le hb
  have hK : MeasurableSet K := measurableSet_le measurable_norm measurable_const
  obtain ⟨hw, hLo⟩ := nativeOuterEnergyMultiplier m hb
  have hu : Measurable u := by
    dsimp only [u, bracket]
    exact (by fun_prop : Measurable (fun k : Space3 => -(Real.sqrt (1 + ‖k‖ ^ 2) ^ m))).indicator hK.compl
  have hHi (k : Space3) : |u k| ≤ B * bracket k ^ (m+q) := by
    by_cases hk : k ∈ K
    · rw [show u k = 0 from indicator_of_notMem (show k ∉ Kᶜ from not_not_intro hk) _, abs_zero]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (by positivity)) _)
        (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) _)
    · rw [show u k = -(bracket k ^ m) from indicator_of_mem hk _, abs_neg,
        abs_of_nonneg (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) _)]
      have hkn : 2 * b < ‖k‖ := lt_of_not_ge hk
      have hbr : ‖k‖ ≤ bracket k :=
        (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (by linarith)
      have hone : 1 ≤ (2 * b)⁻¹ * bracket k :=
        (inv_mul_cancel₀ (by positivity : (2 * b) ≠ 0)).ge.trans
          (mul_le_mul_of_nonneg_left (hkn.le.trans hbr) (by positivity))
      dsimp only [B]
      rw [pow_add, mul_left_comm, ← mul_pow]
      exact le_mul_of_one_le_right (pow_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _) _) (one_le_pow₀ hone)
  have hX : X 0 error := by
    have he : xWeight 0 error = error := by funext k; simp [xWeight, weightedAmp]
    change Amplitude (xWeight 0 error)
    rw [he]
    exact amplitude_sub (native_project_amplitude s j z) hz
  have hProj (k : Space3) (hk : k ∉ K) : nativeRadialPhysicalProject s j z k = 0 := by
    let C := nativeRadialMeshSpeciesCoordinates s j
    unfold nativeRadialPhysicalProject meshProject
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hb : C.modes.b i k = 0 := by
      apply Function.notMem_support.mp
      exact fun h => hk (nativeRadialMeshSpeciesCoordinates_band s j i (subset_closure h))
    change _ • C.modes.b i k = 0
    rw [hb, smul_zero]
  have he : xWeight m (toEnergy units error) =
      weightedAmp error w + weightedAmp (toEnergy units z) u := by
    funext k
    by_cases hk : k ∈ K
    · simp [xWeight, toEnergy, weightedAmp, w, u, hk, smul_smul]
    · simp [xWeight, toEnergy, weightedAmp, w, u, hk, hProj k hk, error, smul_smul, smul_neg,
        Pi.sub_apply]
  obtain ⟨hLow, hLowNorm⟩ := weighted_amplitude_of_X hX hw hLo
  obtain ⟨hHigh, hHighNorm⟩ := weighted_amplitude_of_X hZ hu hHi
  have h0 : xNorm 0 error = normAmp error := Dirichlet.xNorm_zero_eq_normAmp error
  refine ⟨?_, ?_⟩
  · change Amplitude (xWeight m (toEnergy units error))
    rw [he]
    exact amplitude_add hLow hHigh
  unfold xNorm
  rw [he]
  have hTriangle : normAmp (weightedAmp error w + weightedAmp (toEnergy units z) u) ≤
      normAmp (weightedAmp error w) + normAmp (weightedAmp (toEnergy units z) u) := by
    rw [← ampLp_norm (amplitude_add hLow hHigh), ampLp_add hLow hHigh]
    exact (norm_add_le (ampLp (weightedAmp error w)) (ampLp (weightedAmp (toEnergy units z) u))).trans_eq
      (congrArg₂ (· + ·) (ampLp_norm hLow) (ampLp_norm hHigh))
  exact hTriangle.trans (add_le_add (hLowNorm.trans_eq (congrArg (A * ·) h0)) hHighNorm)

/-- Universal order-six price for the translated reference projection. -/
def regularEnergyNativeReferenceRate : ℝ :=
  3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) / 4 + 4 ^ (10 : ℕ)

/-- The full order-six mesh error at either translated reference on the
original activation slab tends to zero at the inverse bandwidth rate.
It remains valid at the endpoints of both time intervals. -/
theorem regularEnergyNativeMesh_activation_reference_energy {J : ℝ}
    (a : QG.Canonical.BH.Pair J) {s : Schedule} (S : ∀ j, Stage s j)
    (hProj : ∀ᶠ j in atTop, (S j).project = nativeRadialPhysicalProject s j)
    (hCost : ∀ᶠ j in atTop, ReferenceActivationCost a s 10 j (2 * s.band j)) :
    ∀ᶠ R in atTop, ∀ j, active R j →
      ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
        ∀ x ∈ closedBall (0 : Space3) (s.band j),
          let z := DS.translate x (native R j (referencePath a i t))
          X 6 (toEnergy units (nativeRadialPhysicalProject s j z - z)) ∧
            xNorm 6 (toEnergy units (nativeRadialPhysicalProject s j z - z)) ≤ regularEnergyNativeReferenceRate / s.band j := by
  have hMesh := regularHeatScheduledTube_projection_eighth a S hCost
    (hProj.mono fun _ h z _ => congrArg scalar (congrFun h z))
  have hStage := eventually_active_stage_of_eventually ((hCost.and hProj).mono fun _ h _ _ => h)
  filter_upwards [hStage, hMesh] with R hR hMesh j hj i t ht x hx z
  let A := (a.ref i).evolution
  let T := A.launch 8 + t
  let L := R / r j
  have hL := active_ratio R j hj
  have hL₀ : 0 < L := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hL.1
  have hR₀ : 0 < R := active_real_pos hj
  have hz : Amplitude z := amplitude_translated (continuation_active_native_fourier A T R j hj).1 x
  have hs : ScalarOnly z := by
    filter_upwards [scalarOnly_native A T R j hj] with k hk
    intro i l
    change (DS.translate x (native R j (A.y T))) k (tt i l) = 0
    simp [DS.translate, hk i l]
  have hEng : toEnergy units z =ᵐ[volume] DS.translate x (dilatedEnergy L (A.y T)) := by
    rw [show z = DS.translate x (native R j (A.y T)) from rfl,
      energy_translate, dilatedEnergy_eq_weighted hL₀]
    exact (toEnergy_native_ae hR₀ j (A.y T)).mono (fun k hk => by simp only [DS.translate, L, hk])
  have hD := dilatedEnergy_X_active hL ((A.lift T).2.1 10)
  have hX : X 10 (toEnergy units z) :=
    (amplitude_congr (xWeight_congr hEng)).mpr (X_translate hD.1 x)
  have hNorm : xNorm 10 (toEnergy units z) ≤ 4 * 4 ^ (10 : ℕ) * s.band j := by
    rw [xNorm_eq_of_ae 10 hEng, xNorm_translate]
    have h := ((hR j hj).1 i t ⟨ht.1, ht.2.trans (activation_relative_le_fourth s hj)⟩).2
    exact hD.2.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring))
  have hError : normAmp (nativeRadialPhysicalProject s j z - z) ≤ (1 / s.band j ^ (8 : ℕ)) / 4 := by
    rw [regularEnergyPrepared_native_meshError_scalar s j hz hs, ← (hR j hj).2]
    exact hMesh j hj i t ht x hx
  have hb : 1 ≤ s.band j := by
    have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
    linarith [s.aperture j, Real.log_nonneg hr]
  have hb₀ := zero_lt_one.trans_le hb
  let b := s.band j
  obtain ⟨hErrX, hErrNorm⟩ := nativeRadialPhysicalProject_reference_energy_le s j 6 4 hz hX
  refine ⟨hErrX, ?_⟩
  calc
    _ ≤ (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) * b ^ (6+1 : ℕ)) *
        normAmp (nativeRadialPhysicalProject s j z - z) +
          (2 * b)⁻¹ ^ (4 : ℕ) * xNorm 10 (toEnergy units z) :=
      hErrNorm
    _ ≤ (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) * b ^ (6+1 : ℕ)) *
          ((1 / b ^ (8 : ℕ)) / 4) + (2 * b)⁻¹ ^ (4 : ℕ) * (4 * 4 ^ (10 : ℕ) * b) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hError (by change 0 ≤ _ * b ^ _; have : 0 < b := hb₀; positivity))
        (mul_le_mul_of_nonneg_left hNorm (by have : 0 < b := hb₀; positivity))
    _ = (3 ^ (6 : ℕ) * (2 * Real.sqrt units.hbar) / 4) / b + (4 ^ (10 : ℕ)) / (4 * b^3) := by
      have : b ≠ 0 := hb₀.ne'
      field_simp
      ring
    _ ≤ _ := by
      rw [regularEnergyNativeReferenceRate, add_div]
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (by positivity)
        (show 0 < b from hb₀)
        (by nlinarith only [show b ≤ b^3 from le_self_pow₀ hb (by decide),
          pow_nonneg hb₀.le 3])

end QG.Scalar.Fields
