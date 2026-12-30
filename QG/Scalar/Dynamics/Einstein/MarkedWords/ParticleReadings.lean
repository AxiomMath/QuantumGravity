import QG.Scalar.Dynamics.Einstein.MarkedWords.CalibrationFlux
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleBand
import QG.Scalar.Dynamics.Einstein.Fluctuations.RegularChange
import QG.Scalar.Dynamics.Einstein.Fluctuations.DisplacedPowers
import QG.Scalar.Dynamics.Einstein.MarkedWords.FrameReadings

/-! `sp:II:dy:calibrated` and `sp:II:dy:fluctuations`. Start with the regular change alone
on the incident cut. The two readings then use the raw time action in particle coordinates
and a forward norm approximation to the displaced calibration. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Boson Radiation
open private framePowers_map from QG.Scalar.Dynamics.Einstein.MarkedWords.FramePowers

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {w : Field x} {A : Shear c} {B : WhiteBasis} {L : ℕ → ℝ}
    {y p r z grad : ℕ → Amp} {a fitted : ℕ → ℝ} {R : ℕ → Tangent}

/-- The norm calculation in the calibrated frame. The approximant
can be chosen at the requested precision, without any graph error. -/
def CalibrationApprox (f : Factors x) (S : Sectors x.H) (L : ℕ → ℝ) (p r : ℕ → Amp) : Prop :=
  ∀ v, JointColumn (S.jointEnergy c.hbar 1) L v → ∀ a > (0 : ℝ),
    ∃ u, JointColumn (S.jointEnergy c.hbar 1) L u ∧ ∀ᶠ n in atTop,
      ‖f.particle (fittedDisplacement (x := x) S (L n) 1 (p n) (v n)) -
        fittedDisplacement (x := x) S (L n) 1 (r n) (u n)‖ ≤ L n ^ (-a)

theorem CalibrationApprox.joint (h : CalibrationApprox f S L p r)
    (hP : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.particle) (hL : Tendsto L atTop atTop)
    (hp : FittedCentre c L p) (hr : FittedCentre c L r)
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    JointColumn (S.jointEnergy c.hbar 1) L
      (fun n => calibrationChange f S (L n) (p n) (r n) (v n)) := by
  have hE := S.joint_nonnegative c.quantum zero_le_one
  have hPoly := framePowers_map hE (hP.sum c.quantum).1 hL
    (fitted_displacement_powers (x := x) hL hp hv)
  refine jointColumn_of_rapid _ hE hL ?_ ?_
  · have hUndo := hPoly.undo_centre hL hr
    simpa only [calibrationChange, fittedDisplacement_eq_soft S one_ne_zero,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply] using hUndo
  · intro b hb
    obtain ⟨u,hu,near⟩ := h v hv b hb
    refine ⟨u,hu,?_⟩
    filter_upwards [near] with n hn
    rw [← (fittedDisplacement (x := x) S (L n) 1 (r n)).norm_map, map_sub]
    simpa only [calibrationChange, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] using hn

/-- The order-one time reading, all three momenta and the oscillator
use the same actual fitted output. Spatial agreement is derived by
testing the calibration on the vacuum. -/
theorem particle_readings (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (hf : Assigned x f)
    (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hP : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.particle)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hy : FittedCentre c L y) (hp : FittedCentre c L p) (hr : FittedCentre c L r)
    (hChange : CutExpansion S c.hbar L (fun n => regularChange f A S (hl n) (y n) (p n)) R)
    (hCal : CalibrationApprox f S L p r)
    (hGrad : ∀ᶠ n in atTop, X 2 (grad n))
    (hSize : subpower atTop L (fun n => xNorm 2 (grad n)) 0)
    (hBand : ∃ k, ∀ᶠ n in atTop, BroadTimeBand f S (L n) 1 (p n) (grad n) (fitted n) k)
    (ha : Tendsto (fun n => fitted n - a n) atTop (𝓝 0))
    (hClose : Tendsto (fun n => normAmp (r n - z n)) atTop (𝓝 0)) :
    FrameReadings w f S L y z a := by
  have hFlux := calibration_flux hf hF hL hp hr
    (hCal.joint hP hL hp hr (JointColumn.vacuum S c.hbar hL))
  refine ⟨p,grad,r,fitted,hFlux,ha,fun n => hr.smooth n 2,hr.valid,⟨1,zero_le_one,?_⟩,hClose,?_⟩
  · filter_upwards [hr.size 2 (1/4) (by norm_num)] with n hn
    rw [one_mul]
    rw [zero_add] at hn
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ((le_abs_self _).trans hn)
  intro v hv u
  have hColumn := particle_change_joint hx hF hf hReg hL hy hp
    (particle_change_expansion w hf hx hF hL hl hy hChange) hv
  constructor
  · have hOrd := hColumn.ordinary hF
    rw [hF] at hOrd
    obtain ⟨k,hk⟩ := hBand
    simpa only [true_implies] using
      particle_column_of_broad_band f S (u := u) (R := fun _ => True)
        (a := fitted) (grad := grad) hL hp (hGrad.mono fun _ hn _ => hn)
        hSize hOrd ⟨k,hk.mono fun _ hn _ => hn⟩
  · simpa only [calibrationChange_apply hf hF] using hCal.joint hP hL hp hr hColumn

end QG.Scalar.Dynamics.Einstein
