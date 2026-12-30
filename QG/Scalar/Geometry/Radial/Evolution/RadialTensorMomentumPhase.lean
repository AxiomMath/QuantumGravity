import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumProjection
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixFourier

/-! Readout of the physical momentum equation in the completed order-six
free phase. -/

noncomputable section
open MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry
open QG.Geometry.Hamiltonian

/-- Cartesian tensor momentum in spatial Lebesgue L², for each ordered
word through order six of the same completed free phase. -/
def radialTensorMomentumCLM (l : List Axis) (hl : l.length ≤ 6) : Phase →L[ℝ] TensorL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => QG.Approximation.RealL2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun ij => phaseSixVelocityDerivativeLp l hl (tt ij.1 ij.2))

theorem radial_tensor_momentum_clm_ae (l : List Axis) (hl : l.length ≤ 6) {y : Amp}
    (hy : SmoothEnergy y) (i j : Axis) :
    ⇑(radialTensorMomentumCLM l hl (coordinates 6 y) (i,j)) =ᵐ[volume]
      spatialDerivative (velocity y (tt i j)) l :=
  phaseSixVelocityDerivativeLp_ae l hl (tt i j) hy

/-- Every true ADM slab differentiable in the completed free coordinates
satisfies the projected physical momentum equation in order zero.
The generator representative is the original stress plus transport. -/
theorem radial_slab_tensor_momentum_phase {I : Set ℝ} {y f : ℝ → Amp} {d : ℝ}
    {solve : Solver} (hI : IsOpen I) (h : slab I y d f solve)
    {t : ℝ} (ht : t ∈ I) (v : Phase)
    (hv : HasDerivAt (fun s => coordinates 6 (f s)) v t)
    (hX : ∀ i j, MemLp (fun x => units.kappa *
      (generator units (Energy.data (f t)) (Energy.potentials (solve t (f t)))
        (1 + (solve t (f t)).2.1) (solve t (f t)).2.2 x).momentum i j) 2 volume) :
    radialTensorMomentumCLM [] (by simp) v =
      spatialTT.starProjection (spatialTensorL2 (fun x => Matrix.of fun i j =>
        units.kappa * (generator units (Energy.data (f t)) (Energy.potentials (solve t (f t)))
          (1 + (solve t (f t)).2.1) (solve t (f t)).2.2 x).momentum i j) hX) := by
  let M := radialTensorMomentumCLM [] (by simp)
  have hd := M.hasFDerivAt.comp_hasDerivAt t hv
  exact radial_slab_tensor_momentum_projection hI h ht
    (fun s => M (coordinates 6 (f s))) (M v)
    (fun s hs i j => radial_tensor_momentum_clm_ae [] (by simp) (h.2 s hs).1.1 i j) hd hX

end QG.Scalar.Geometry.Dirichlet
