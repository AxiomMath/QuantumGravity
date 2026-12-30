import QG.Scalar.Fields.Flight.Grazing.FlightFrameExact
import QG.Scalar.Fields.Flight.Screen.FlightFrameAxis
import QG.Scalar.Fields.Flight.Grazing.FlightFrameFirst

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_path {c : Constants} (F : EinsteinFlow c)
    {b R B M : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ K ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop, ∀ i : Fin 6, 2 ≤ i.val →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    ∀ {T : Tangent} {Z : Amp} {ε lam : ℝ},
    FlightFrameAxis c T N l R M B ε lam Z →
    let f := flightFrameSeed c T l Z
    ∀ {z : Amp} {A d D : ℝ}, F.TangentInterval A z D → d ≤ D →
      PilotGrazingForcedPath F z N b d R K f (F.tangent z f) (fun _ => 0) := by

  obtain ⟨C, hC, hFirst⟩ := flight_frame_first c hb hR hM
  obtain ⟨_, _, hRate⟩ := flight_frame_rate κ hκ hM
  let S := ∑ i, κ i
  let K := max B (C * S)
  have hBK : B ≤ K := le_max_left _ _
  have hSum (i : Fin 6) : κ i ≤ S :=
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hκ j)) (Finset.mem_univ i)
  refine ⟨K, hB.trans hBK, ?_⟩
  filter_upwards [hRate 1 zero_lt_one, eventually_gt_atTop (0 : ℕ)] with N hN hN₀
  intro i hi l T Z ε lam hAxis f z A d D hTangent hd
  obtain ⟨hf, hEnergy, hCap, hInverse, hInverseBound, hNorm, _⟩ := hAxis
  have hl : 1 ≤ l := (hN i hi).1
  obtain ⟨hWeighted, hWeightedBound⟩ := hFirst hl hf hCap hNorm
  have hlSq : l ^ 2 = κ i * pilotDecay N (-(9/4)) := by
    have h := Real.one_le_sqrt.mp hl
    rw [show l ^ 2 = κ i * ScalarModel.Stations.frequency N i from Real.sq_sqrt (zero_le_one.trans h)]
    simp only [ScalarModel.Stations.frequency, ite_eq_right (not_lt.mpr hi), pilotDecay, neg_neg]
  have hWeightedRate : C * l ^ 2 ≤ K * pilotDecay N (-(9/4)) := by
    rw [hlSq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hSum i) (zero_le_one.trans hC)).trans (le_max_right _ _))
      (pilotDecay_pos hN₀ _).le
  have hGrow := mul_le_mul_of_nonneg_right hBK (pilotDecay_pos hN₀ (-(9/8))).le
  exact (flight_frame_exact F hTangent le_rfl hf).2 hN₀ hd (zero_le_one.trans (hB.trans hBK))
    (hEnergy.trans hGrow) hCap hInverse (hInverseBound.trans hGrow) hWeighted
    (hWeightedBound.trans hWeightedRate)

end QG.Scalar.Fields
