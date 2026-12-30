import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarPhase
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Boson.AmpSpace

/-! Fourier energy coordinates for the installed mesh span. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet NativeAperture
open ScalarModel.BH (Schedule units)

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

private theorem nativeCollar_xWeight_zero (z : Amp) : xWeight 0 z = z := by
  funext k
  simp [xWeight, weightedAmp]

private theorem nativeCollar_amplitude_band (S : Stage s j) (p : Coeff S)
    (k : Space3) (hk : 2 * s.band j < ‖k‖) : amplitude S p k = 0 := by
  have hmode (i : Fin S.modes.d) : S.modes.b i k = 0 := by
    by_contra h
    exact hk.not_ge (S.modesBand i (subset_closure (show k ∈ Function.support (S.modes.b i) from h)))
  simp [NativeAperture.amplitude, Finset.sum_apply, Pi.smul_apply, hmode]

private theorem nativeCollar_weighted_amplitude (S : Stage s j) (p : Coeff S) :
    Amplitude (toEnergy units (amplitude S p)) := by
  let K : Set Space3 := {k | ‖k‖ ≤ 2 * s.band j}
  let W (k : Space3) := Real.sqrt (units.hbar * ‖k‖)
  have hW : Measurable W := by dsimp [W]; fun_prop
  have hBound (k : Space3) : |K.indicator W k| ≤ Real.sqrt (units.hbar * (2 * s.band j)) * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk units.quantum.le)
    · rw [indicator_of_notMem hk, abs_zero]
      exact Real.sqrt_nonneg _
  have hEq : toEnergy units (amplitude S p) = weightedAmp (amplitude S p) (K.indicator W) := by
    funext k
    by_cases hk : k ∈ K
    · simp [toEnergy, weightedAmp, W, indicator_of_mem hk]
    · simp [toEnergy, weightedAmp, W, indicator_of_notMem hk,
        nativeCollar_amplitude_band S p k (lt_of_not_ge hk)]
  rw [hEq]
  exact (weighted_amplitude_of_X
    (show X 0 (amplitude S p) by simpa only [X, nativeCollar_xWeight_zero] using amplitude_valid S p)
    (hW.indicator (measurableSet_le measurable_norm measurable_const)) hBound).1

/-- A fixed power of the upper band radius raises the energy norm to any
fixed Fourier order on the entire mesh span. -/
theorem nativeCollar_mesh_energy_le (S : Stage s j) (p : Coeff S) (m : ℕ) :
    X m (toEnergy units (amplitude S p)) ∧
      xNorm m (toEnergy units (amplitude S p)) ≤
        Real.sqrt (1 + (2 * s.band j) ^ 2) ^ m * xNorm 0 (toEnergy units (amplitude S p)) := by
  let K : Set Space3 := {k | ‖k‖ ≤ 2 * s.band j}
  let w (k : Space3) := bracket k ^ m
  have hw : Measurable w := by dsimp [w, bracket]; fun_prop
  have hBound (k : Space3) : |K.indicator w k| ≤
      Real.sqrt (1 + (2 * s.band j) ^ 2) ^ m * bracket k ^ 0 := by
    rw [pow_zero, mul_one]
    by_cases hk : k ∈ K
    · rw [indicator_of_mem hk]
      change |Real.sqrt (1 + ‖k‖ ^ 2) ^ m| ≤ _
      rw [abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (add_le_add_right
        (pow_le_pow_left₀ (norm_nonneg k) hk 2) 1)) m
    · rw [indicator_of_notMem hk, abs_zero]
      positivity
  have hEq : xWeight m (toEnergy units (amplitude S p)) =
      weightedAmp (toEnergy units (amplitude S p)) (K.indicator w) := by
    funext k
    by_cases hk : k ∈ K
    · simp [xWeight, w, weightedAmp, indicator_of_mem hk]
    · simp [xWeight, w, toEnergy, weightedAmp, indicator_of_notMem hk,
        nativeCollar_amplitude_band S p k (lt_of_not_ge hk)]
  obtain ⟨hX, hN⟩ := weighted_amplitude_of_X
    (show X 0 (toEnergy units (amplitude S p)) by
      simpa only [X, nativeCollar_xWeight_zero] using nativeCollar_weighted_amplitude S p)
    (hw.indicator (measurableSet_le measurable_norm measurable_const)) hBound
  exact ⟨by simpa only [X, hEq] using hX, by simpa only [xNorm, hEq] using hN⟩

/-- The actual Fourier weighted synthesis in complex Lebesgue L². -/
def nativeCollarEnergyMap (S : Stage s j) : Coeff S →ₗ[ℂ] RealFrameAmbient where
  toFun p := ampLp (toEnergy units (amplitude S p))
  map_add' p q := by
    have h : toEnergy units (amplitude S (p + q)) =
        toEnergy units (amplitude S p) + toEnergy units (amplitude S q) := by
      funext k
      simp only [NativeAperture.amplitude, toEnergy, weightedAmp, Pi.add_apply, add_smul,
        Finset.sum_add_distrib, smul_add]
    rw [h, ampLp_add (nativeCollar_weighted_amplitude S p) (nativeCollar_weighted_amplitude S q)]
  map_smul' z p := by
    have h : toEnergy units (amplitude S (z • p)) = z • toEnergy units (amplitude S p) := by
      funext k
      simp only [NativeAperture.amplitude, Pi.smul_apply, Finset.sum_apply, toEnergy, weightedAmp]
      simp only [Finset.smul_sum, smul_assoc, smul_comm (Real.sqrt _)]
    rw [h, ampLp_smul z (nativeCollar_weighted_amplitude S p), RingHom.id_apply]

theorem nativeCollarEnergyMap_norm (S : Stage s j) (p : Coeff S) :
    ‖nativeCollarEnergyMap S p‖ = xNorm 0 (toEnergy units (amplitude S p)) := by
  rw [show nativeCollarEnergyMap S p = ampLp (toEnergy units (amplitude S p)) from rfl,
    ampLp_norm (nativeCollar_weighted_amplitude S p), xNorm_zero_eq_normAmp]

private theorem nativeCollar_ortho_read (S : Stage s j) (p : Coeff S) (i : Fin S.modes.d) :
    pairAmp (S.modes.b i) (amplitude S p) = p i := by
  rw [NativeAperture.amplitude, DifferenceProof.pairSumRight _ (fun k _ => amplitude_smul _ (S.modes.valid k)) (S.modes.valid i)]
  classical
  simp only [pair_smul_right, S.modes.ortho, mul_ite, mul_one, mul_zero]
  simp

private theorem nativeCollarEnergyMap_injective (S : Stage s j) :
    Function.Injective (nativeCollarEnergyMap S) := by
  apply (LinearMap.ker_eq_bot).mp
  ext p
  rw [LinearMap.mem_ker, Submodule.mem_bot]
  refine ⟨fun hp => ?_, fun hp => hp ▸ map_zero _⟩
  have ha : toEnergy units (amplitude S p) =ᵐ[volume] (0 : Amp) :=
    (frameRep_ampLp (nativeCollar_weighted_amplitude S p)).symm.trans
      ((show ampLp (toEnergy units (amplitude S p)) = 0 from hp) ▸ realFrame_rep_zero)
  have hb : amplitude S p =ᵐ[volume] (0 : Amp) :=
    (toAmp_toEnergy units (amplitude S p)).symm.trans
      (ha.mono fun _ h => by simp [toAmp, weightedAmp, h])
  funext i
  rw [← nativeCollar_ortho_read S p i]
  exact (realFrame_pair_congr (EventuallyEq.rfl (f := S.modes.b i)) hb).trans (by simp [pairAmp])

/-- Euclidean realization of the weighted mesh. Its metric is exactly the
Lebesgue Fourier energy metric, and it includes the weighted projection range. -/
def nativeCollarEnergyCoordinates (S : Stage s j) :
    Coeff S ≃L[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ (LinearMap.range (nativeCollarEnergyMap S)))) :=
  ((LinearEquiv.ofInjective _ (nativeCollarEnergyMap_injective S)).trans
    (stdOrthonormalBasis ℂ (LinearMap.range (nativeCollarEnergyMap S))).repr.toLinearEquiv).toContinuousLinearEquiv

theorem nativeCollarEnergyCoordinates_norm (S : Stage s j) (p : Coeff S) :
    ‖nativeCollarEnergyCoordinates S p‖ = xNorm 0 (toEnergy units (amplitude S p)) :=
  ((stdOrthonormalBasis ℂ (LinearMap.range (nativeCollarEnergyMap S))).repr.norm_map
    (LinearEquiv.ofInjective _ (nativeCollarEnergyMap_injective S) p)).trans
      (nativeCollarEnergyMap_norm S p)

theorem nativeCollarEnergyCoordinates_rank (S : Stage s j) :
    Module.finrank ℂ (LinearMap.range (nativeCollarEnergyMap S)) = S.modes.d := by
  rw [← (LinearEquiv.ofInjective _ (nativeCollarEnergyMap_injective S)).finrank_eq]
  simp [NativeAperture.Coeff]

end QG.Scalar.Fields
