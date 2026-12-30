import QG.Scalar.Dynamics.Einstein.Fluctuations.WaitPowers
import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree
import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidJoint
import QG.Canonical.FactorBounds

/-! Polynomial free-energy powers of the installed cut frame. -/

noncomputable section
open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Measurements.Laboratory.PlanePrice
open private centre_weyl from QG.Scalar.Dynamics.Einstein.Fluctuations.WaitPowers
open private shortPath_scaling_graph from QG.Scalar.Fields.Newton.Cubic.ShortPathWaitPower

set_option autoImplicit false

private theorem framePowers_map {H : Hilbert} {E : Spectrum H} (hE : E.nonnegative)
    {U : Unitary H H} (hU : GraphControl E U)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) {u : ℕ → H.E}
    (hu : PolynomialColumn E L u) :
    PolynomialColumn E L (fun n => U (u n)) := by
  intro m
  obtain ⟨q, C, _, hC, hMap⟩ := hU m (Nat.cast_nonneg m)
  obtain ⟨a, hSource⟩ := hu ⌈q⌉₊
  refine ⟨a + 1, ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop C, hSource]
    with n hLn hLarge hInput
  obtain ⟨z, hz, hzn⟩ := hInput
  obtain ⟨y, hy, hyn⟩ := powerMono hE (Nat.le_ceil q) hz
  obtain ⟨d, hd, hdn⟩ := hMap ⟨_, hy.1⟩
  rw [hy.2] at hdn
  refine ⟨d, hd, hdn.trans ((mul_le_mul_of_nonneg_left (hyn.trans hzn) hC.le).trans ?_)⟩
  rw [Real.rpow_add (zero_lt_one.trans_le hLn), Real.rpow_one, mul_comm ((L n)^a)]
  exact mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg (zero_le_one.trans hLn) _)

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
  {L : ℕ → ℝ} {y : ℕ → Amp} {v : ℕ → x.H.E}

/-- After removing the identification, each fixed joint-energy order of the
installed cut frame has an eventual polynomial bound on an incident joint column. -/
theorem cut_unidentified_powers (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hL : Tendsto L atTop atTop) (hy : CentreMoments c L y)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    PolynomialColumn (S.jointEnergy c.hbar 1) L
      (fun n => x.J.symm (cutFrame w (L n) (y n) (v n))) := by
  intro m
  obtain ⟨D, _, hInput⟩ := hv m 1 zero_lt_one
  refine ⟨((22*m + 2 : ℕ) : ℝ), ?_⟩
  filter_upwards [hL.eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop D,
    hInput, centre_weyl A S B hL hy m] with n hLn hLarge hV hW
  have hLp := zero_lt_one.trans_le hLn
  let g := L n • dilate (L n) (toAmp c (y n))
  obtain ⟨hg, hWeyl⟩ := hW (L n) (abs_of_pos hLp).le
  have hEntry : cutFrame w (L n) (y n) (v n) = x.J (A.W S B g (S.scaling (L n) (v n))) := by
    rw [cutFrame, cutEntry, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      hF, field_action x A S B hx w hg]
    rfl
  obtain ⟨z, hz, hzn⟩ := hV
  have hScaled := bound_enlarge (shortPath_scaling_graph S c.quantum hLn m hz) hzn
  obtain ⟨b, hb, hbn⟩ := hWeyl hScaled
  rw [hEntry, x.J.symm_apply_apply, Real.rpow_natCast]
  refine ⟨b, hb, hbn.trans ?_⟩
  rw [Real.rpow_one, pow_add, pow_two]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLarge hLp.le) (by positivity)

private theorem cutFrame_symm_powers (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hL : Tendsto L atTop atTop) (hy : CentreMoments c L y)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    PolynomialColumn x.F.energy L (fun n => x.J.symm (cutFrame w (L n) (y n) (v n))) := by
  intro m
  obtain ⟨a,hAt⟩ := cut_unidentified_powers w hx hF hL hy hv m
  refine ⟨a,?_⟩
  filter_upwards [hAt] with n hn
  obtain ⟨b,hb,hN⟩ := hn
  rw [hF]
  exact bound_enlarge (free_of_joint_graph S c.quantum m hb) hN

private theorem cutFrame_energy_nonnegative (hF : x.F = S.fock c.hbar) :
    x.F.energy.nonnegative := by
  rw [hF]
  exact (S.energyScale c.quantum).nonnegative

/-- Each fixed free-energy order of the installed cut frame has an eventual
polynomial bound on an incident joint column. -/
theorem cutFrame_free_powers (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (hAssigned : Assigned x f)
    (hBounds : Canonical.FactorBounds f) (hL : Tendsto L atTop atTop)
    (hy : CentreMoments c L y) (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    PolynomialColumn x.F.energy L (fun n => cutFrame w (L n) (y n) (v n)) := by
  have hMap : GraphControl x.F.energy x.energyMap.symm := by
    rw [hAssigned.1, LinearIsometryEquiv.symm_trans]
    exact Canonical.graphControl_trans (hBounds f.radial (by simp)).2 (hBounds f.particle (by simp)).1
  have hJ : GraphControl x.F.energy x.J := by
    have hCancel : (x.J.trans x.energyMap).trans x.energyMap.symm = x.J := by
      ext u
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hCancel]
    exact Canonical.graphControl_trans hAssigned.2.2.2.1 hMap
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    framePowers_map (cutFrame_energy_nonnegative hF) hJ hL (cutFrame_symm_powers w hx hF hL hy hv)

/-- The cut frame read through the assigned energy map has an eventual
polynomial bound in the same free-energy graph at each fixed order. -/
theorem cutFrame_charge_powers (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (hAssigned : Assigned x f)
    (hL : Tendsto L atTop atTop) (hy : CentreMoments c L y)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    PolynomialColumn x.F.energy L (fun n => x.energyMap (cutFrame w (L n) (y n) (v n))) := by
  simpa only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] using
    framePowers_map (cutFrame_energy_nonnegative hF) hAssigned.2.2.2.1 hL
      (cutFrame_symm_powers w hx hF hL hy hv)

end QG.Scalar.Dynamics.Einstein
