import QG.Scalar.Fields.Flight.Corrections.FlightFrameAtInfinity
import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientParameter

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}


namespace FlightFrameAtInfinity

variable {a : ℝ}

theorem smooth (hf : FlightFrameAtInfinity I f a) :
    ContDiffOn ℝ ∞ (fun p : E × Space3 => f p.1 p.2) (I ×ˢ univ) := by
  have h : FlightFrameCoefficient I (fun t x => f t x - a) := hf
  exact (h.smooth.add contDiffOn_const).congr (fun p _ => (sub_add_cancel (f p.1 p.2) a).symm)

theorem diff (hf : FlightFrameAtInfinity I f a) (hI : IsOpen I)
    (i : Axis) : FlightFrameCoefficient I (fun t => partialD (f t) i) := by
  have h : FlightFrameCoefficient I (fun t x => f t x - a) := hf
  exact (h.diff hI i).congr fun t _ => funext fun x => by
    simp only [partialD, fderiv_sub_const]

theorem parameter (hf : FlightFrameAtInfinity I f a) (hI : IsOpen I)
    (v : E) : FlightFrameCoefficient I (fun t x => fderiv ℝ (fun s => f s x) t v) := by
  have h : FlightFrameCoefficient I (fun t x => f t x - a) := hf
  exact (h.parameter hI v).congr fun t _ => funext fun x => by
    simp only [fderiv_sub_const]

theorem bounds (hf : FlightFrameAtInfinity I f a) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I) (l : List Axis) :
    ∃ C ≥ (0:ℝ), ∀ t ∈ K, ∀ x, ‖spatialDerivative (f t) l x‖ ≤ C := by
  have h : FlightFrameCoefficient I (fun t x => f t x - a) := hf
  obtain ⟨u, hu, he⟩ := (h.word hI l).strong
  let F (t : E) := scalarDerivativeBCF [] (by simp) (u t)
  have hF : ContinuousOn F K :=
    (scalarDerivativeBCF [] (by simp)).continuous.comp_continuousOn (hu.continuousOn.mono hKI)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF
  have hBound (t : E) (ht : t ∈ K) (x : Space3) :
      ‖spatialDerivative (fun z => f t z - a) l x‖ ≤ max 0 B := by
    rw [congrFun (he t (hKI ht)) x]
    exact ((F t).norm_coe_le_norm x).trans ((hB t ht).trans (le_max_right _ _))
  have hDeriv (t : E) (i : Axis) (w : List Axis) :
      spatialDerivative (fun z => f t z - a) (i :: w) = spatialDerivative (f t) (i :: w) := by
    induction w generalizing i with
    | nil =>
      funext x
      simp only [spatialDerivative, List.foldr_cons, List.foldr_nil, partialD, fderiv_sub_const]
    | cons j w ih =>
      change partialD (spatialDerivative (fun z => f t z - a) (j :: w)) i =
        partialD (spatialDerivative (f t) (j :: w)) i
      rw [ih j]
  refine ⟨max 0 B + ‖a‖, add_nonneg (le_max_left _ _) (norm_nonneg _), fun t ht x => ?_⟩
  cases l with
  | nil =>
    change ‖f t x‖ ≤ max 0 B + ‖a‖
    rw [← sub_add_cancel (f t x) a]
    exact (norm_add_le _ _).trans (add_le_add (hBound t ht x) le_rfl)
  | cons i w =>
    rw [← hDeriv t i w]
    exact (hBound t ht x).trans (le_add_of_nonneg_right (norm_nonneg _))

end FlightFrameAtInfinity

end QG.Scalar.Fields
