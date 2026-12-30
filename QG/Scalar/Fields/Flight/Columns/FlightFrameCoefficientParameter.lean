import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficient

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

theorem FlightFrameCoefficient.parameter (hf : FlightFrameCoefficient I f) (hI : IsOpen I)
    (v : E) :
    FlightFrameCoefficient I (fun t x => fderiv ℝ (fun s => f s x) t v) := by
  obtain ⟨u, hu, he⟩ := hf
  have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  refine ⟨fun p => fderiv ℝ u p (v, 0),
    (hu.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const, ?_⟩
  intro t ht x r
  let S (s : E) := (s, x)
  let A : E →L[ℝ] E × Space3 := (ContinuousLinearMap.id ℝ E).prod 0
  have hS : HasFDerivAt S A t := (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  have hMem : (t, x) ∈ I ×ˢ (univ : Set Space3) := ⟨ht, mem_univ x⟩
  have hd := (hu.contDiffAt (hU.mem_nhds hMem)).differentiableAt (by simp)
  have hRead := (scalarValue r).hasFDerivAt.comp t (hd.hasFDerivAt.comp t hS)
  have hNear : (fun s => f s (r + x)) =ᶠ[𝓝 t] scalarValue r ∘ (u ∘ S) :=
    mem_of_superset (hI.mem_nhds ht) fun s hs => (he s hs x r).symm
  have hDeriv := (hRead.congr_of_eventuallyEq hNear).fderiv
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v) hDeriv).symm

theorem FlightFrameCoefficient.uniform (hf : FlightFrameCoefficient I f) (hI : IsOpen I) :
    ∃ u : E → Space3 →ᵇ ℝ, ContDiffOn ℝ ∞ u I ∧ ∀ t ∈ I, (∀ x, u t x = f t x) ∧
      ∀ v : E, ∀ x, fderiv ℝ u t v x = fderiv ℝ (fun s => f s x) t v := by
  obtain ⟨U, hU, hEq⟩ := hf.strong
  let B : ScalarCompletion 2 →L[ℝ] (Space3 →ᵇ ℝ) := scalarDerivativeBCF [] (by simp)
  let u := B ∘ U
  have hu : ContDiffOn ℝ ∞ u I := B.contDiff.comp_contDiffOn hU
  have hPoint (t : E) (ht : t ∈ I) (x : Space3) : u t x = f t x :=
    (congrFun (hEq t ht) x).symm
  refine ⟨u, hu, fun t ht => ⟨hPoint t ht, ?_⟩⟩
  intro v x
  let ev : (Space3 →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have hd := (hu.contDiffAt (hI.mem_nhds ht)).differentiableAt (by simp)
  have hRead := ev.hasFDerivAt.comp t hd.hasFDerivAt
  have hNear : (fun s => f s x) =ᶠ[𝓝 t] ev ∘ u :=
    mem_of_superset (hI.mem_nhds ht) fun s hs => (hPoint s hs x).symm
  have hDeriv := (hRead.congr_of_eventuallyEq hNear).fderiv
  exact (congrArg (fun L : E →L[ℝ] ℝ => L v) hDeriv).symm

end QG.Scalar.Fields
