import QG.Scalar.Geometry.Dirichlet.FourierTest
import QG.Scalar.Geometry.Dirichlet.SolvedCurve

/-! Pointwise time derivatives of the Fourier fields on the interior of a
solved trajectory. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The canonical position evolves by the velocity of the energy gradient. -/
theorem solves_position_deriv {r T : ℝ} {grad : Amp → Amp} {y : Amp} {f : ℝ → Amp}
    (hf : solves r grad y f T) {t : ℝ} (ht : t ∈ Set.Ioo (-T) T)
    (i : Component) (x : Space3) :
    HasDerivAt (fun s => position (f s) i x) (velocity (grad (f t)) i x) t := by
  let L := positionEvaluation 2 i x
  have ht' := Ioo_subset_Icc_self ht
  have hd := L.hasFDerivAt.comp_hasDerivAt t (solves_coordinates_hasDerivAt hf 2 t ht')
  have hv : X 2 (vectorField (grad (f t))) := ((hf.2 t ht').2.2 2).1
  change HasDerivAt (fun s => L (coordinates 2 (f s)))
    (L (coordinates 2 (vectorField (grad (f t))))) t at hd
  have hval : L (coordinates 2 (vectorField (grad (f t)))) = velocity (grad (f t)) i x := by
    exact (positionEvaluation_eq le_rfl hv i x).trans
      (congrFun (position_vectorField (grad (f t)) i) x)
  rw [hval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (positionEvaluation_eq le_rfl (hf.2 s (Ioo_subset_Icc_self hs)).1.1 i x).symm

/-- The canonical velocity differentiates by reconstruction of the
Hamiltonian vector of the energy gradient. -/
theorem solves_velocity_deriv {r T : ℝ} {grad : Amp → Amp} {y : Amp} {f : ℝ → Amp}
    (hf : solves r grad y f T) {t : ℝ} (ht : t ∈ Set.Ioo (-T) T)
    (i : Component) (x : Space3) :
    HasDerivAt (fun s => velocity (f s) i x) (velocity (vectorField (grad (f t))) i x) t := by
  let L := velocityEvaluation 2 i x
  have ht' := Ioo_subset_Icc_self ht
  have hd := L.hasFDerivAt.comp_hasDerivAt t (solves_coordinates_hasDerivAt hf 2 t ht')
  have hv : X 2 (vectorField (grad (f t))) := ((hf.2 t ht').2.2 2).1
  change HasDerivAt (fun s => L (coordinates 2 (f s)))
    (L (coordinates 2 (vectorField (grad (f t))))) t at hd
  have hval : L (coordinates 2 (vectorField (grad (f t)))) = velocity (vectorField (grad (f t))) i x :=
    velocityEvaluation_eq le_rfl hv i x
  rw [hval] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (velocityEvaluation_eq le_rfl (hf.2 s (Ioo_subset_Icc_self hs)).1.1 i x).symm

end QG.Scalar.Geometry.Dirichlet
