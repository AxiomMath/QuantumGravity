import QG.Scalar.Dynamics.Einstein.MarkedWords.UniformOrder
import QG.Scalar.Dynamics.Einstein.MarkedWords.UniformProbe
import QG.Scalar.Integration.Calibration.PhysicalWeylPolynomial
import QG.Spectral.Interpolate

/-! Uniform ordinary energy bounds for the bare marked probe. -/

noncomputable section

open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Scalar.Integration (cutWeyl_powerPolynomial)
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open private uniformProbe_weight from QG.Scalar.Dynamics.Einstein.MarkedWords.UniformProbe

set_option autoImplicit false

/-- The probe label has a uniform weighted budget, so the integer graph
estimate interpolates to every positive real order. -/
theorem uniform_order_probe {c : Constants} (A : Shear c) (B : WhiteBasis) (z : Label)
    {p : ℝ} (hp : 0 < p) :
    UniformOrder (base c).F.energy
      (fun L => A.W completedSectors B (responseProbe L (amplitude c.hbar z))) p := by
  let E : Spectrum completedHilbert := (base c).F.energy
  have hE : E.nonnegative := (freeOrbit (base c).F c.quantum).positive
  let m := ⌈p⌉₊
  have hpm : p ≤ (m : ℝ) := Nat.le_ceil p
  have hm : 0 < (m : ℝ) := hp.trans_le hpm
  obtain ⟨D, hD, hPower⟩ := cutWeyl_powerPolynomial A completedSectors B m
  let M := normAmp (weightAmp (labelWeight (m+2)) (amplitude c.hbar z))
  let C := max 1 (D*(1+M)^(7*m))
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C, zero_le_one.trans hC, fun L hL => ?_⟩
  let g := responseProbe L (amplitude c.hbar z)
  let U := A.W completedSectors B g
  let T := U.toLinearIsometry.toContinuousLinearMap
  have hNorm : ‖T‖ ≤ C := U.toLinearIsometry.norm_toContinuousLinearMap_le.trans hC
  obtain ⟨hg, hgWeight, hSize⟩ := uniformProbe_weight (c := c) hL z (m+2)
  have hEnd (v w : completedHilbert.E) (hw : Graph (E.power m) v w) :
      E.graphBound m (T v) (C*‖w‖) := by
    obtain ⟨y, hy, hyN⟩ := hPower hg hgWeight hw
    refine ⟨y, hy, hyN.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hBase : 0 ≤ 1 + normAmp (weightAmp (labelWeight (m+2)) g) :=
      add_nonneg zero_le_one (Real.sqrt_nonneg _)
    have hDegree := pow_le_pow_left₀ hBase (add_le_add le_rfl hSize) (7*m)
    exact (mul_le_mul_of_nonneg_left hDegree hD).trans (le_max_right ..)
  have hθ : p/(m : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hp.le hm.le, (div_le_one hm).mpr hpm⟩
  have hBound := powerGraphBoundInterpolate E E hE hE hm.le hm.le T (zero_le_one.trans hC)
    hNorm hEnd (p/(m : ℝ)) hθ
  rwa [show (m : ℝ)*(p/(m : ℝ)) = p by field_simp] at hBound

end QG.Scalar.Dynamics.Radiation
