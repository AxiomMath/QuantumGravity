import QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementScalar
import QG.Scalar.Fields.Energy.Traces.RegularEnergyGateReferenceMesh
import QG.Scalar.Fields.Energy.Traces.RegularEnergyRegisteredTraceGerm

/-! The high-band complement in the installed full Fourier energy norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson QG.Canonical.BH
open QG.ScalarModel.BH (Schedule r units)
open QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4096

theorem physicalTrace_highBand_energy_le (b : ℝ) (m : ℕ)
    {y : Amp} (hy : X m y) :
    X m (registeredTrace_highBand b y) ∧
      xNorm m (registeredTrace_highBand b y) ≤ xNorm m y := by
  let K := {k : Space3 | ‖k‖ ≤ b ^ 2}
  let w := K.indicator (fun _ => (1 : ℝ))
  have hK : MeasurableSet K := measurableSet_le measurable_norm measurable_const
  have hw : Measurable w := measurable_const.indicator hK
  have hw' (k : Space3) : |w k| ≤ 1 * bracket k ^ (0 : ℕ) := by
    by_cases hk : k ∈ K <;> simp [w, hk]
  have hZero : xWeight 0 (xWeight m y) = xWeight m y := by
    funext k
    simp [xWeight, weightedAmp]
  have hX : X 0 (xWeight m y) := by
    change Amplitude (xWeight 0 (xWeight m y))
    rwa [hZero]
  have hEq : xWeight m (registeredTrace_highBand b y) = weightedAmp (xWeight m y) w := by
    funext k
    by_cases hk : k ∈ K
    · simp [xWeight, weightedAmp, registeredTrace_highBand, w, K, show ‖k‖ ≤ b ^ 2 from hk]
    · simp [xWeight, weightedAmp, registeredTrace_highBand, w, K, show ¬ ‖k‖ ≤ b ^ 2 from hk]
  obtain ⟨hAmp, hNorm⟩ := weighted_amplitude_of_X hX hw hw'
  refine ⟨?_, ?_⟩
  · change Amplitude (xWeight m (registeredTrace_highBand b y))
    rwa [hEq]
  · change normAmp (xWeight m (registeredTrace_highBand b y)) ≤ normAmp (xWeight m y)
    rw [hEq]
    simpa only [Dirichlet.xNorm_zero_eq_normAmp, one_mul] using hNorm

private theorem physicalTrace_complement_eq (s : Schedule) (j : ℕ) (z : Amp)
    (hb : 2 ≤ s.band j) :
    toEnergy units (registeredTrace_highBand (s.band j) z - nativeRadialPhysicalProject s j z) =
      registeredTrace_highBand (s.band j) (toEnergy units (z - nativeRadialPhysicalProject s j z)) := by
  let K := {k : Space3 | ‖k‖ ≤ s.band j ^ 2}
  have hb' : 2 * s.band j ≤ s.band j ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ s.band j by linarith) (sub_nonneg.mpr hb)]
  funext k
  by_cases hk : k ∈ K
  · simp [toEnergy, weightedAmp, registeredTrace_highBand, show ‖k‖ ≤ s.band j ^ 2 from hk]
  · have hp : nativeRadialPhysicalProject s j z k = 0 := by
      let C := nativeRadialMeshSpeciesCoordinates s j
      unfold nativeRadialPhysicalProject meshProject
      simp only [Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hMode : C.modes.b i k = 0 := by
        apply Function.notMem_support.mp
        intro hi
        exact hk ((nativeRadialMeshSpeciesCoordinates_band s j i (subset_closure hi)).trans hb')
      change _ • C.modes.b i k = 0
      rw [hMode, smul_zero]
    simp [toEnergy, weightedAmp, registeredTrace_highBand, hp,
      show ¬ ‖k‖ ≤ s.band j ^ 2 from hk]

/-- The literal (P^+-P) is the high-band restriction of the full mesh
residual. The estimate uses the actual mesh support and costs no derivative. -/
theorem physicalTrace_native_complement_le (s : Schedule) (j m : ℕ) (z : Amp)
    (hb : 2 ≤ s.band j)
    (hz : X m (toEnergy units (nativeRadialPhysicalProject s j z - z))) :
    let e := registeredTrace_highBand (s.band j) z - nativeRadialPhysicalProject s j z
    X m (toEnergy units e) ∧
      xNorm m (toEnergy units e) ≤ xNorm m (toEnergy units (nativeRadialPhysicalProject s j z - z)) := by
  intro e
  rw [physicalTrace_complement_eq s j z hb]
  have hNeg : toEnergy units (z - nativeRadialPhysicalProject s j z) =
      -toEnergy units (nativeRadialPhysicalProject s j z - z) := by
    funext k
    simp [toEnergy, weightedAmp, sub_eq_add_neg]
  have hW (y : Amp) : xWeight m (-y) = -xWeight m y := by
    funext k
    simp [xWeight, weightedAmp, smul_neg]
  have hX : X m (-toEnergy units (nativeRadialPhysicalProject s j z - z)) := by
    change Amplitude (xWeight m (-toEnergy units (nativeRadialPhysicalProject s j z - z)))
    rw [hW]
    exact amplitude_neg hz
  rw [hNeg]
  obtain ⟨hVal, hLe⟩ := physicalTrace_highBand_energy_le (s.band j) m hX
  have hN : xNorm m (-toEnergy units (nativeRadialPhysicalProject s j z - z)) =
      xNorm m (toEnergy units (nativeRadialPhysicalProject s j z - z)) := by
    unfold xNorm
    rw [hW, ← ampLp_norm (amplitude_neg hz), ampLp_neg hz, norm_neg, ampLp_norm hz]
  exact ⟨hVal, hLe.trans_eq hN⟩

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The established first installed moment pays the high-band complement
of the actual compact continuation, uniformly through the proved orders. -/
theorem physicalTrace_compact_native_complement (A : QG.Canonical.BH.Continuation g J)
    {I : Set ℝ} (hI : IsCompact I) {H : ℝ} (hH : 1 ≤ H)
    (m q : ℕ) (hp : m + 1 + q ≤ 27) :
    ∃ C ≥ (0 : ℝ), ∀ s : Schedule, ∀ᶠ j in atTop, ∀ t ∈ I, ∀ (R : ℝ),
      R / r j ∈ Icc H⁻¹ H → ∀ a : Space3, ‖a‖ ≤ s.band j →
        let z := DS.translate a (native R j (A.y t))
        let e := registeredTrace_highBand (s.band j) z - nativeRadialPhysicalProject s j z
        X m (toEnergy units e) ∧ xNorm m (toEnergy units e) ≤ C / s.band j ^ q := by
  obtain ⟨C, hC, hMesh⟩ := continuation_compact_gate_reference_mesh A hI hH m q hp
  refine ⟨C, hC, fun s => ?_⟩
  filter_upwards [hMesh s, (s.slow s.band (by simp)).1.eventually_ge_atTop (2 : ℝ)]
    with j hJ hBand t ht R hRatio a ha z e
  obtain ⟨hX, hE⟩ := hJ t ht R hRatio a ha
  obtain ⟨hV, hLe⟩ := physicalTrace_native_complement_le s j m z hBand hX
  exact ⟨hV, hLe.trans hE⟩

end QG.Scalar.Fields
