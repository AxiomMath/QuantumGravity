import QG.Scalar.Fields.Flight.Optics.FlightOddApprox
import QG.Scalar.Measurements.Stations.AngularModes.StationAxesTransfer
import QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation
import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Closure of odd-mode annihilation in the canonical half norm. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped BigOperators Classical ContDiff Topology

namespace QG.Scalar.Fields

set_option autoImplicit false

open QG.Scalar.Measurements.Stations
open QG.Scalar.Geometry (boundedReal_congr boundedReal_limit)
open QG.Scalar.Geometry.DifferenceProof (amplitudeSum mapRealSum mapValid pairSumRight)
open private faceSigma_test_energy from QG.Scalar.Measurements.NullFaces.Flux.FaceSigmaSeparation

/-- Single odd-mode annihilation extends to limits of finite odd-mode sums. -/
theorem flight_odd_closure {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {b C : ℝ} {D : Canonical.Null.Diamond e b z} {H : Harmonics}
    (V : Canonical.Null.Inverse H D true C)
    {T : Amp → Amp} (hT : BoundedReal T) {a : Amp} (ha : Amplitude a)
    (h : ∀ j : ModeIndex, j.type = .odd → ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g →
      tsupport g ⊆ Ioo 0 D.B → pairAmp a (T (V.f (fun m => if m = j then g else 0))) = 0)
    {F : Profile} (hF : completed D.B F)
    (ho : ∀ j, j.type ≠ .odd → F j = 0) :
    pairAmp a (T (V.f F)) = 0 := by
  have hSeq (n : ℕ) := flight_odd_approx D.regular.2.2.2.2.2.2.1 hF ho (1 / ((n : ℝ) + 1)) (by positivity)
  choose s g hMode hApproxSeq using hSeq
  let P (n : ℕ) (j : ModeIndex) : Profile := fun m => if m = j then g n j else 0
  let U (n : ℕ) : Profile := ∑ j ∈ s n, P n j
  have hP (n : ℕ) (j : ModeIndex) (hj : j ∈ s n) : completed D.B (P n j) :=
    (faceSigma_test_energy (positive := true) D.regular.2.2.2.2.2.2.1 j
      (hMode n j hj).2.1 (hMode n j hj).2.2).1
  have hFinite (n : ℕ) :
      completed D.B (U n) ∧ V.f (U n) =ᵐ[volume] ∑ j ∈ s n, V.f (P n j) := by
    have hSum := stationAxes_sum V (fun (j : ↥(s n)) _ => P n j)
      (fun j _ => hP n j j.property) (fun _ slot => if slot then 0 else 1)
    simpa only [Fintype.sum_bool, reduceCtorEq, ite_true, ite_false, zero_smul, one_smul,
      zero_add, Finset.sum_coe_sort (s n) (P n),
      Finset.sum_coe_sort (s n) (fun j => V.f (P n j)), U] using hSum
  have hFAmp := (V.norm F hF).1
  have hUAmp (n : ℕ) := (V.norm (U n) (hFinite n).1).1
  have hPairZero (n : ℕ) : pairAmp a (T (V.f (U n))) = 0 := by
    have hModeAmp (j : ModeIndex) (hj : j ∈ s n) := (V.norm (P n j) (hP n j hj)).1
    have hMap : T (∑ j ∈ s n, V.f (P n j)) =ᵐ[volume] ∑ j ∈ s n, T (V.f (P n j)) := by
      simpa only [one_smul] using mapRealSum hT (s n) (fun _ => 1) hModeAmp
    have hSum := (boundedReal_congr hT (hUAmp n) (amplitudeSum (s n) hModeAmp)
      (hFinite n).2).trans hMap
    rw [realFrame_pair_congr EventuallyEq.rfl hSum,
      pairSumRight (s n) (fun j hj => mapValid hT (hModeAmp j hj)) ha]
    exact Finset.sum_eq_zero fun j hj =>
      h j (hMode n j hj).1 (g n j) (hMode n j hj).2.1 (hMode n j hj).2.2
  have hLimit : Tendsto (fun n => ampLp (V.f (U n))) atTop (𝓝 (ampLp (V.f F))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hTol : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
    apply squeeze_zero (fun _ => dist_nonneg) _ hTol
    intro n
    have hSub := QG.Scalar.Laboratory.completed_sub_profiles hF (hFinite n).1
    have hSubAmp := V.norm (F - U n) hSub
    have hLinear : V.f (F - U n) =ᵐ[volume] V.f F - V.f (U n) := by
      simpa only [neg_one_smul, sub_eq_add_neg, add_comm] using
        V.realLinear (U n) F (hFinite n).1 hF (-1)
    rw [dist_comm, dist_eq_norm, ← ampLp_sub hFAmp (hUAmp n),
      ← ampLp_congr hSubAmp.1 (amplitude_sub hFAmp (hUAmp n)) hLinear, ampLp_norm hSubAmp.1]
    have hC : 0 ≤ C := zero_le_one.trans V.strict.1
    exact hSubAmp.2.2.trans (mul_le_mul_of_nonneg_left (hApproxSeq n).le hC)
  have hInput : L2Limit atTop (fun n => V.f (U n)) (V.f F) :=
    ⟨hFAmp, Eventually.of_forall hUAmp, (ampLp_tendsto hUAmp hFAmp).mp hLimit⟩
  have hOutput := boundedReal_limit hT hInput
  have hOutAmp (n : ℕ) := mapValid hT (hUAmp n)
  have hPairLimit := pair_tendsto (fun _ : ℕ => ha) hOutAmp ha hOutput.1 tendsto_const_nhds
    ((ampLp_tendsto hOutAmp hOutput.1).mpr hOutput.2.2)
  exact tendsto_nhds_unique hPairLimit (tendsto_const_nhds.congr fun n => (hPairZero n).symm)

end QG.Scalar.Fields
