import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighInverse
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeHighWeight
import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra

/-! The forward physical frame preserves every finite energy weight on annular inputs. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Scalar.Fields QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096

attribute [local instance] flightFrameTopology
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Time" => Param × ℝ
local notation "Mat" => Matrix Component Component ℂ

theorem stationWardFrameForward {n : ℕ} {I : Set (Time)}
    {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
    {P : Fin n → Time → Space3 → Space3 → Mat}
    (hI : IsOpen I) (hp : FlightFrameCoefficient I p)
    (hg : ∀ i, FlightFrameQuantizedMatrix I I (i.val+1) (P i) (g i))
    {θ : Param} (hθ : (θ,(0:ℝ)) ∈ I)
    {b R : ℝ} {T : Tangent}
    (frame : FlightFrameAt b R (pilotGrazingLogOp (p (θ,0)))
      ((pilotGrazingCorrections g θ).map fun f => f 0) T) :
    ∀ {f : Amp}, Annular f → SmoothEnergy (T.direct f) := by
  intro f hf m
  let t : Time := (θ, 0)
  let K : Set Time := {t}
  have hK : IsCompact K := isCompact_singleton
  have hKI : K ⊆ I := singleton_subset_iff.mpr hθ
  have ht : t ∈ K := mem_singleton t
  let w (k : Space3) := flightFrameOffset 2 0 k ^ m
  have hOffset (k : Space3) : flightFrameOffset 2 0 k = 1 + (2 : ℝ)⁻¹ * ‖k‖ := by
    simp only [flightFrameOffset, smul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by norm_num : (0:ℝ) ≤ 2))]
  have hw : Measurable w := by
    dsimp only [w]
    simp_rw [hOffset]
    fun_prop
  have hWeight (k : Space3) : |w k| ≤ (2 : ℝ)^m * bracket k ^ m := by
    have hOne : 1 ≤ bracket k :=
      Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖k‖))
    have hNorm : ‖k‖ ≤ bracket k :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
    simp only [w, hOffset]
    rw [abs_of_nonneg (by positivity), ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hOne, hNorm, norm_nonneg k]
  have hfWeight : Amplitude (weightedAmp f w) :=
    (weighted_amplitude_of_X (xWeight_annular_amp hf m) hw hWeight).1
  obtain ⟨U, V, hU, hV, _⟩ := flight_frame_slots
  have hJ := flight_frame_J.1.1
  have hExp (A : FrameOp) {D : ℝ} (hD : 0 ≤ D)
      (hMoment : ∀ {u : amplitudeSpace} {B : ℝ}, 0 ≤ B →
        (∀ i, FlightFrameMoment 2 0 m (U u i) B) →
        ∀ j, FlightFrameMoment 2 0 m (U ((-A) u) j) (D * B))
      {s r : Amp} (hs : Amplitude s) (hr : Amplitude r)
      (he : amplitudePoint hr = NormedSpace.exp A (amplitudePoint hs))
      (hws : Amplitude (weightedAmp s w)) : Amplitude (weightedAmp r w) := by
    obtain ⟨_, _, price⟩ := flight_frame_time_high_power hU m hD
    refine (price A (fun hB hInput j => ?_) hs hr he hws).1
    have h := (hMoment hB hInput j).smul (-1 : ℂ)
    simpa only [neg_apply, map_neg, Pi.neg_apply, neg_one_smul, neg_neg,
      norm_neg, norm_one, one_mul] using h
  have hFold (l : List (Fin n)) {r : Amp} (hr : Amplitude r)
      (he : amplitudePoint hr =
        (l.map fun i => g i θ 0).foldr (fun q u => NormedSpace.exp (flightFramePart q) u)
          (NormedSpace.exp (pilotGrazingLogOp (p t)) (amplitudePoint hf.1))) :
      Amplitude (weightedAmp r w) := by
    induction l generalizing r with
    | nil =>
      obtain ⟨_, hD, hLog⟩ := flight_frame_time_high_log hU hV hJ hI hK hKI hp m
      exact hExp _ hD (hLog t ht) hf.1 hr he hfWeight
    | cons i l ih =>
      let y := (l.map fun j => g j θ 0).foldr (fun q u => NormedSpace.exp (flightFramePart q) u)
        (NormedSpace.exp (pilotGrazingLogOp (p t)) (amplitudePoint hf.1))
      obtain ⟨hy, ey⟩ := flight_frame_rep y
      have hyWeight := ih hy ey
      obtain ⟨_, hD, hMatrix⟩ :=
        flight_frame_time_high_matrix hU hJ hI hK hKI (Nat.succ_pos _) (hg i) m
      refine hExp (flightFramePart (g i θ 0)) hD (hMatrix t ht) hy hr ?_ hyWeight
      rw [ey]
      exact he
  obtain ⟨hr, he⟩ := (frame.2.2 hf.1).1
  obtain ⟨_, _, _, hWeightOut⟩ := flight_frame_time_high_weight m
  apply (hWeightOut (hFold (List.finRange n).reverse hr ?_)).1
  simpa only [t, pilotGrazingCorrections, List.map_map, Function.comp_def] using he

end QG.Scalar.Measurements.Stations
