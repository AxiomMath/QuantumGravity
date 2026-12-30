import QG.Canonical.RegularPoint
import QG.Geometry.Constraints.LocalGenerator

/-! Spatial regularity and continuity of the actual scalar Hamiltonian current. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 2048

/-- The scalar current of smooth stationary data is continuously
differentiable in space. -/
theorem scalar_flow_current {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    Current (scalarFlow ((Energy.data y).metric c (Energy.potentials a))
      (Energy.data y) (1 + a.2.1) a.2.2) := by
  have hr := Energy.regularPoint_of_stationary ha hs
  have hA := densInv_smooth hr.metric fun x => (hr.positive x).det_pos
  have hφ := Energy.position_smooth hs sc
  have hπ : ContDiff ℝ 1 (Energy.data y).pi := (Energy.velocity_smooth hs sc).of_le (by norm_num)
  intro i
  exact ((contDiff_const.add hr.n).mul
    (ContDiff.sum fun j _ => (hA i j).mul (partialD_smooth (m := 1) hφ j))).add
      ((hr.v i).mul hπ)

/-- The scalar momentum component of the Hamiltonian generator is a
continuous spatial field. -/
theorem generator_pi_continuous {c : Constants} {y : Amp} {a : Aux}
    (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    Continuous (fun x => (generator c (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 x).pi) := by
  simp only [generator, divergence]
  exact continuous_finsetSum _ fun i _ => partialD_continuous (scalar_flow_current hs ha i) i

end QG.Scalar.Geometry.Dirichlet
