import QG.Scalar.Geometry.Dirichlet.Fourier
import QG.Scalar.Geometry.Dirichlet.Buffers
import QG.Canonical.CarrierLabels

/-! The exact field ray produced by varying a compact scalar momentum test. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow QG.Geometry

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

/-- Shift the scalar momentum, keeping the scalar configuration and both
tensor fields fixed. -/
def scalarMomentumRay (z : Fields) (q : Function3) (t : ℝ) : Fields :=
  { z with pi := fun x => z.pi x + t * q x }

theorem scalarMomentumRay_data {c : Constants} {y : Amp} (hy : X 2 y) (q : Test) (t : ℝ) :
    Energy.data (y + t • energyData c ((0, 0), (0, q))) =
      scalarMomentumRay (Energy.data y) q t := by
  let z := energyData c ((0, 0), (0, q))
  have hz : X 2 z := CarrierLabels.smoothLabels c ((0, 0), (0, q)) 2
  have hcomb : X 2 (y + t • z) := x_add hy (x_smul t hz)
  have hp (i : Component) : position (y + t • z) i = position y i + t • position z i := by
    funext x
    rw [← positionEvaluation_eq le_rfl hcomb, coordinates_add hy (x_smul t hz),
      coordinates_smul t hz, map_add, map_smul,
      positionEvaluation_eq le_rfl hy, positionEvaluation_eq le_rfl hz]
    rfl
  have hv (i : Component) : velocity (y + t • z) i = velocity y i + t • velocity z i := by
    funext x
    rw [← velocityEvaluation_eq le_rfl hcomb, coordinates_add hy (x_smul t hz),
      coordinates_smul t hz, map_add, map_smul,
      velocityEvaluation_eq le_rfl hy, velocityEvaluation_eq le_rfl hz]
    rfl
  have hd : Energy.data z = ⟨0, 0, 0, q⟩ := by
    rw [show z = energyData c ((0, 0), (0, q)) from rfl, Energy.data_energyData]
    rfl
  have hq₀ (i j : Axis) : position z (tt i j) = 0 :=
    congrArg (fun d : Fields => d.q i j) hd
  have hphi₀ : position z sc = 0 := congrArg Fields.phi hd
  have hp₀ (i j : Axis) : velocity z (tt i j) = 0 :=
    congrArg (fun d : Fields => d.p i j) hd
  have hpi : velocity z sc = q := congrArg Fields.pi hd
  change Energy.data (y + t • z) = _
  simp only [Energy.data, scalarMomentumRay, hp, hv, hq₀, hphi₀, hp₀, hpi, smul_zero, add_zero]
  rfl

end QG.Scalar.Geometry.Dirichlet
