import QG.Scalar.Laboratory.Communication.Probes.ProbeLine
import QG.Scalar.Fields.SplitStress.LabSplitShift

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory.ProbeTerm

open ScalarModel Boson Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open private riesz from QG.Scalar.Fields.Returns.Closing.RareReturnWickSplit

theorem spatial_vanish (X : ProbeTerm) {c : Constants} (s : Shear c)
    (u : Test) (j : Axis) (a b : Amp) (z : ℂ) :
    let w := labSplitAxes c 1 u j.succ
    let Q := wick (s.form (shift (amplitude c.hbar w)))
    Q.coefficient X a b z = 0 ∧ X.coefficient Q a b z = 0 := by
  intro w Q
  let P := s.form (shift (amplitude c.hbar w))
  have hShift : shift (amplitude c.hbar w) = 0 :=
    shift_zero_of_commuting c.quantum (labSplitAxes_spatial_commutingShift c 1 u j)
  have hB : P.B = 0 := by
    ext p q
    simp [P, hShift, Shear.form_B]
  have hRiesz : riesz (0 : WhiteLinear) = 0 := by
    unfold riesz
    exact map_zero _
  have hDirection (f : Amp) : P.quadraticVelocity f =ᵐ[volume] 0 := by
    simpa only [WickForm.quadraticVelocity, WickForm.drift, WickForm.translated,
      WickForm.quadraticPart, hB, zero_apply, smul_zero, add_zero, hRiesz]
      using config_zero
  have hVelocity (t : ℂ) : Q.velocity a b t =ᵐ[volume] 0 := by
    change P.quadraticVelocity a + t • P.quadraticVelocity b =ᵐ[volume] 0
    filter_upwards [hDirection a, hDirection b] with k ha hb
    simp only [Pi.add_apply, Pi.smul_apply, ha, hb, Pi.zero_apply, smul_zero, add_zero]
  have hScalar : Q.scalar a b z = 0 := by
    change quadratic_amount P a b z = 0
    simp [quadratic_amount, hB]
  constructor
  · rw [coefficient, realFrame_pair_congr (hVelocity (conj z)) EventuallyEq.rfl, hScalar]
    simp [pairAmp]
  · rw [coefficient, realFrame_pair_congr EventuallyEq.rfl (hVelocity z), hScalar]
    simp [pairAmp]

end QG.Scalar.Measurements.Laboratory.ProbeTerm
