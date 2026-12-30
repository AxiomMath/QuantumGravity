import QG.Scalar.Geometry.Dirichlet.RateSpace
import QG.Scalar.Geometry.Dirichlet.ScalarApprox
import QG.Scalar.Geometry.Dirichlet.Plancherel

/-! The canonical velocity input in the strong rate space. -/

noncomputable section
open Filter MeasureTheory
open scoped ContDiff Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow QG.Geometry QG.Approximation

set_option synthInstance.maxSize 2048

private theorem smooth_velocity {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    ∀ m : ℕ, ContDiff ℝ m (velocity y i) := by
  intro m
  have h := velocity_contDiffOn_of_coordinates (I := Set.univ) (f := fun _ => y)
    (fun _ _ => hy) (fun _ => contDiff_const.contDiffOn) i
  rw [Set.univ_prod_univ, contDiffOn_univ] at h
  have hx : ContDiff ℝ ∞ (fun x : Space3 => ((0 : ℝ), x)) :=
    contDiff_const.prodMk contDiff_id
  exact (h.comp hx).of_le (by simp)

private def velocityJets (i : ScalarModel.Component) : Phase →L[ℝ] RateJets :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun a => velocityDerivativeLp (List.ofFn a.2) (by simp; omega) i)

private theorem velocityJets_mem (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    velocityJets i (coordinates 2 y) ∈ rateSpace := by
  have hm (a : List Axis) (ha : a.length ≤ 2) : MemLp (spatialDerivative (velocity y i) a) 2 volume :=
    (velocityDerivative_l2_xNorm_two a ha hy i).1
  obtain ⟨g, hg, _⟩ := exists_l2_cutoff 2 (velocity y i) (smooth_velocity hy i) hm
  have hJ : Tendsto (fun n => rateJets (g n)) atTop (𝓝 (velocityJets i (coordinates 2 y))) := by
    apply (PiLp.homeomorph 2 (fun _ : Orders 2 => RealL2)).isEmbedding.tendsto_nhds_iff.mpr
    apply tendsto_pi_nhds.mpr
    intro a
    let l := List.ofFn a.2
    have hl : l.length ≤ 2 := by simp [l]; omega
    change Tendsto (fun n => (testDerivatives l (g n)).toLp 2 volume) atTop
      (𝓝 (velocityDerivativeLp l hl i (coordinates 2 y)))
    have he : velocityDerivativeLp l hl i (coordinates 2 y) =
        (hm l hl).toLp (spatialDerivative (velocity y i) l) :=
      Lp.ext ((velocityDerivativeLp_ae l hl i hy).trans (hm l hl).coeFn_toLp.symm)
    rw [he]
    exact tendsto_cutoffDerivative (hm l hl) (hg l hl)
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hJ
    (Eventually.of_forall fun n => (includeRate (g n)).property)

/-- The velocity jets as a bounded linear map into the strong rate space.
The projection acts as the identity on every smooth canonical input. -/
def velocityInput (i : ScalarModel.Component) : Phase →L[ℝ] Rate :=
  rateSpace.orthogonalProjectionOnto ∘L velocityJets i

theorem velocityInput_derivative (i : ScalarModel.Component) (a : List Axis) (ha : a.length ≤ 2)
    {y : Amp} (hy : SmoothEnergy y) :
    rateDerivativeL2 a ha (velocityInput i (coordinates 2 y)) =
      velocityDerivativeLp a ha i (coordinates 2 y) := by
  let u : Rate := ⟨velocityJets i (coordinates 2 y), velocityJets_mem i hy⟩
  have he : velocityInput i (coordinates 2 y) = u :=
    rateSpace.orthogonalProjectionOnto_mem_subspace_eq_self u
  rw [he]
  change velocityDerivativeLp (List.ofFn a.get) (by simpa only [List.ofFn_get] using ha)
    i (coordinates 2 y) = _
  simp only [List.ofFn_get]

theorem velocityInput_ae (i : ScalarModel.Component) (a : List Axis) (ha : a.length ≤ 2)
    {y : Amp} (hy : SmoothEnergy y) :
    ⇑(rateDerivativeL2 a ha (velocityInput i (coordinates 2 y))) =ᵐ[volume]
      spatialDerivative (velocity y i) a := by
  rw [velocityInput_derivative i a ha hy]
  exact velocityDerivativeLp_ae a ha i hy

end QG.Scalar.Geometry.Dirichlet
