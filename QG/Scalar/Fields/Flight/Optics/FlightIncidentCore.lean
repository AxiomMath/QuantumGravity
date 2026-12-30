import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows
import QG.Scalar.Measurements.NullFaces.Operators.PatchWeyl
import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCoordinatesDomain
import QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum

/-! The closed incident one-body space of the positive null inverse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical ContDiff ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null Boson QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Geometry.DifferenceProof (real_smul_amp)
open private modeHalfSq halfSq_eq_tsum
  from QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum
open private smoothList_finite from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
open private faceOneBodyOfAmp_rep from QG.Scalar.Measurements.NullFaces.Operators.FaceProjectedGreenRows

set_option autoImplicit false

local instance : ContinuousConstSMul ℝ FaceOneBody :=
  ⟨fun a => show Continuous (fun v : FaceOneBody => (a : ℂ) • v) from continuous_const_smul _⟩

private theorem flightHalfSq_sub_comm (F G : Profile) :
    halfSq (F - G) = halfSq (G - F) := by
  simp only [halfSq_eq_tsum]
  apply tsum_congr
  intro j
  unfold modeHalfSq
  congr 1
  apply lintegral_congr
  intro p
  congr 1
  simp only [Pi.sub_apply]
  ring

private theorem flightIncident_approx {B : ℝ} {F : Profile} (hF : completed B F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : stationFlatDomain B, halfSq (U.val - F) < ENNReal.ofReal ε := by
  obtain ⟨G, hG, hApprox⟩ := hF.2.2 (ε / 2) (half_pos hε)
  have hCost : (∑' j, modeHalfSq (F j)) ≠ ⊤ := by
    rw [← halfSq_eq_tsum]
    exact hF.2.1.ne
  obtain ⟨s, hTail⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hCost).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hε)))).exists
  let U : Profile := fun j => if j ∈ s then G j else 0
  have hZero (j : ModeIndex) (hj : j ∉ s) : U j = 0 := ite_eq_right hj
  have hFinite : (Function.support U).Finite :=
    s.finite_toSet.subset fun j hj => by
      by_contra hj'
      exact hj (hZero j hj')
  obtain ⟨_, _, hInside, hSupport⟩ := hG.1
  have hSmooth (j : ModeIndex) : ContDiff ℝ ∞ (U j) := by
    by_cases hj : j ∈ s
    · simpa only [U, ite_eq_left hj] using contDiff_infty.mpr (hG.2.1 j)
    · rw [hZero j hj]
      exact contDiff_const
  have hSupportU (j : ModeIndex) : tsupport (U j) ⊆ Ioo 0 B := by
    by_cases hj : j ∈ s
    · simpa only [U, ite_eq_left hj] using (hSupport j).trans hInside
    · simp [hZero j hj]
  refine ⟨⟨U, stationFlatDomain_mem_iff.mpr
    ⟨smoothList_finite s hZero hSmooth hSupportU, hFinite⟩⟩, ?_⟩
  change halfSq (U - F) < ENNReal.ofReal ε
  rw [flightHalfSq_sub_comm U F, halfSq_eq_tsum, ← ENNReal.sum_add_tsum_compl s]
  have hHead : (∑ j ∈ s, modeHalfSq ((F - U) j)) ≤ halfSq (F - G) := by
    calc
      _ = ∑ j ∈ s, modeHalfSq ((F - G) j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Pi.sub_apply, U, ite_eq_left hj]
      _ ≤ _ := by
        rw [halfSq_eq_tsum]
        exact ENNReal.sum_le_tsum s
  have hHeadLe := hHead.trans hApprox.le
  have hRest :
      (∑' j : {j // j ∉ s}, modeHalfSq ((F - U) j)) < ENNReal.ofReal (ε / 2) := by
    refine lt_of_eq_of_lt (tsum_congr fun j => ?_) hTail
    simp only [Pi.sub_apply, hZero _ j.property, sub_zero]
  refine (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHeadLe)
    hHeadLe hRest).trans_eq ?_
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics}

private theorem flightIncident_completed (F : stationFlatDomain D.B) : completed D.B F.val :=
  (faceEnergyDomain_smooth (positive := true) D.regular.2.2.2.2.2.2.1
    (stationFlatDomain_mem_iff.mp F.property).1).1

private def flightIncidentMap (V : Inverse H D true C) :
    stationFlatDomain D.B →ₗ[ℝ] FaceOneBody := by
  let u (F : stationFlatDomain D.B) :=
    faceOneBodyOfAmp (V.f F.val) (V.norm _ (flightIncident_completed F)).1
  have hAmp (F : stationFlatDomain D.B) : Amplitude (V.f F.val) :=
    (V.norm _ (flightIncident_completed F)).1
  have hZero : completed D.B (0 : Profile) := flightIncident_completed 0
  have hfZero : V.f 0 =ᵐ[volume] (0 : Amp) := by
    simpa only [smul_zero, add_zero, neg_one_smul, neg_add_cancel] using
      V.realLinear 0 0 hZero hZero (-1)
  refine { toFun := u, map_add' := ?_, map_smul' := ?_ }
  · intro F G
    have hEq : V.f (F + G).val =ᵐ[volume] V.f F.val + V.f G.val := by
      simpa only [Submodule.coe_add, one_smul] using
        V.realLinear F.val G.val (flightIncident_completed F) (flightIncident_completed G) 1
    apply Subtype.ext
    change ampLp (V.f (F + G).val) = ampLp (V.f F.val) + ampLp (V.f G.val)
    rw [ampLp_congr (hAmp (F+G)) (amplitude_add (hAmp F) (hAmp G)) hEq,
      ampLp_add (hAmp F) (hAmp G)]
  · intro a F
    have hEq : V.f (a • F).val =ᵐ[volume] (a : ℂ) • V.f F.val := by
      have he := V.realLinear F.val 0 (flightIncident_completed F) hZero a
      rw [add_zero, real_smul_amp a (V.f F.val)] at he
      exact he.trans ((EventuallyEq.rfl.add hfZero).trans (Filter.EventuallyEq.of_eq (add_zero _)))
    apply Subtype.ext
    change ampLp (V.f (a • F).val) = (a : ℂ) • ampLp (V.f F.val)
    rw [ampLp_congr (hAmp (a • F)) (amplitude_smul _ (hAmp F)) hEq,
      ampLp_smul _ (hAmp F)]

/-- Smooth finite-mode profiles have dense image in the closed incident
one-body subspace, which contains the image of every completed profile. -/
theorem flight_incident_core {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b C : ℝ} {z : Label} {D : Diamond e b z} {H : Harmonics} (V : Inverse H D true C) :
    ∃ (N : Submodule ℝ FaceOneBody) (A : stationFlatDomain D.B →ₗ[ℝ] N),
      IsClosed (N : Set FaceOneBody) ∧ DenseRange A ∧
      (∀ F, frameRep (A F : FaceOneBody) =ᵐ[volume] V.f F.val) ∧
      ∀ G (hG : completed D.B G), faceOneBodyOfAmp (V.f G) (V.norm G hG).1 ∈ N := by
  let M := flightIncidentMap V
  let N := M.range.topologicalClosure
  let A := M.codRestrict N (fun F => M.range.le_topologicalClosure (LinearMap.mem_range_self M F))
  have hClosed : IsClosed (N : Set FaceOneBody) := M.range.isClosed_topologicalClosure
  refine ⟨N, A, hClosed, ?_, ?_, ?_⟩
  · intro y
    apply closure_subtype.mpr
    rw [← range_comp]
    exact y.property
  · intro F
    exact faceOneBodyOfAmp_rep (V.f F.val) (V.norm _ (flightIncident_completed F)).1
  · intro G hG
    have hApprox (n : ℕ) := flightIncident_approx hG
      (sq_pos_of_pos (show 0 < 1 / ((n : ℝ) + 1) by positivity))
    choose U hU using hApprox
    have hLimit := inverseAmp_tendsto_of_completed_differences V hG
      (fun n => flightIncident_completed (U n))
      (fun n => completed_sub_profiles (flightIncident_completed (U n)) hG)
      (fun n => (hU n).le)
    have hLimitN : Tendsto (fun n => M (U n)) atTop
        (𝓝 (faceOneBodyOfAmp (V.f G) (V.norm G hG).1)) := by
      exact tendsto_subtype_rng.mpr hLimit
    exact hClosed.mem_of_tendsto hLimitN (Eventually.of_forall fun n => (A (U n)).property)

end QG.Scalar.Fields
