import QG.Scalar.Dynamics.Einstein.Rotations.TinyFloor
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Canonical.FactorBounds

/-! The Newton low-square condition removes placement at the tiny entrance. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields

set_option autoImplicit false

/-- Below a strict energy cap inside the low-square window, cancelling the
particle factor in the final map leaves exactly the regular map. -/
theorem tiny_placement_low_agreement {c : Constants} {x : Realized c} {f : Factors x}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    {J R : ℝ} (hGap : (R/c.hbar)^2 < (J/2)/c.length^2) (hLow : NewtonLowSquare f S J)
    {v : x.H.E} (hv : boundedEnergy x R v) : (x.J.trans f.particle.symm) v = f.regular v := by
  have hFixed := (response_weak_placement_low_identity hF (newtonPlacement f) hGap hLow hv).1
  rw [h.2.1]
  change f.particle.symm (f.particle (f.regular (newtonPlacement f v))) = f.regular v
  rw [LinearIsometryEquiv.symm_apply_apply, hFixed]

/-- In comoving coordinates the particle-cancelled final map and the
regular map differ by any prescribed inverse power of `L` on a sufficiently
high free-energy graph. -/
theorem tiny_placement_difference {c : Constants} {x : Realized c} {f : Factors x}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (h : Assigned x f)
    (hBounds : Canonical.FactorBounds f) {J : ℝ} (hJ : 0 < J) (hLow : NewtonLowSquare f S J)
    (m a : ℕ) : ∃ k : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {v z : x.H.E},
      Graph (x.F.energy.power k) v z →
      let R := x.F.scaling L
      x.F.energy.graphBound m (R.symm ((x.J.trans f.particle.symm) (R v) - f.regular (R v)))
        (C/L^a * ‖z‖) := by
  have hRadial : GraphControl x.F.energy f.radial.symm := (hBounds _ (by simp)).2
  have hRegular : GraphControl x.F.energy f.regular := (hBounds _ (by simp)).1
  have hComposite : (x.J.trans x.energyMap).trans f.radial.symm = x.J.trans f.particle.symm := by
    rw [h.1]
    ext v
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hCancel : GraphControl x.F.energy (x.J.trans f.particle.symm) := by
    rw [← hComposite]
    exact Canonical.graphControl_trans h.2.2.2.1 hRadial
  let j := (J/2)/c.length^2
  have hLen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hj : 0 < j := div_pos (half_pos hJ) (pow_pos hLen _)
  let d := c.hbar * Real.sqrt j / 2
  have hRoot : 0 < c.hbar * Real.sqrt j := mul_pos c.quantum (Real.sqrt_pos.mpr hj)
  have hd : 0 < d := half_pos hRoot
  have hGap : (d/c.hbar)^2 < j := by
    have hlt : d/c.hbar < Real.sqrt j := (div_lt_iff₀ c.quantum).mpr
      ((half_lt_self hRoot).trans_eq (mul_comm _ _))
    exact (pow_lt_pow_left₀ hlt (div_nonneg hd.le c.quantum.le) (by decide : (2 : ℕ) ≠ 0)).trans_eq
      (Real.sq_sqrt hj.le)
  exact tiny_floor_difference S hF (x.J.trans f.particle.symm) f.regular hCancel hRegular hd
    (fun _ hv => tiny_placement_low_agreement S hF h hGap hLow hv) m a

end QG.Scalar.Dynamics.Einstein
