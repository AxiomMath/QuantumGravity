import QG.Scalar.Dynamics.Einstein.Fluctuations.JointFree
import QG.Scalar.Dynamics.Einstein.Fluctuations.RegularChange

/-! Ordinary graph control of the unplaced opening in its fitted particle frame. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open private framePowers_map from QG.Scalar.Dynamics.Einstein.MarkedWords.FramePowers

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {A : Shear c} {B : WhiteBasis} {S : Sectors x.H}
    {f : Factors x} {L : ℕ → ℝ} {y p : ℕ → Amp}

/-- For the opening vacuum, a rapid norm comparison of the regular image
supplies ordinary graph control after removing the fitted frame. -/
theorem opening_unplaced_joint (w : Field x)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hf : Assigned x f) (hReg : QG.Scalar.Integration.JointOrders (S.fock c.hbar) f.regular)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (hy : FittedCentre c L y) (hp : FittedCentre c L p)
    (hApprox : ∀ a > (0 : ℝ), ∃ u : ℕ → x.H.E, JointColumn (S.jointEnergy c.hbar 1) L u ∧
      ∀ᶠ n in atTop, ‖regularChange f A S (hl n) (y n) (p n)
        ((responseLargeKickQuadratic A (hl n) (toAmp c (y n))).action S B (-1 / c.hbar) S.vac) -
          u n‖ ≤ L n ^ (-a)) :
    JointColumn x.F.energy L (fun n =>
      (fittedFrame f S (L n) 1 (p n)).symm (unplacedFrame w f (L n) (y n) x.o)) := by
  let v (n : ℕ) := (fittedFrame f S (L n) 1 (p n)).symm (unplacedFrame w f (L n) (y n) x.o)
  let z (n : ℕ) := regularChange f A S (hl n) (y n) (p n)
    ((responseLargeKickQuadratic A (hl n) (toAmp c (y n))).action S B (-1 / c.hbar) S.vac)
  have ho : x.o = S.vac := (show x.o = x.F.o from x.Q.vacuum).trans (by rw [hF]; rfl)
  have hvac : JointColumn (S.jointEnergy c.hbar 1) L (fun _ => x.o) := by
    rw [ho]
    exact JointColumn.vacuum S c.hbar hL
  have hE := S.joint_nonnegative c.quantum zero_le_one
  have hPoly : PolynomialColumn (S.jointEnergy c.hbar 1) L v := by
    change PolynomialColumn _ _ (fun n => particleChange w f S (L n) (y n) (p n) x.o)
    simp only [particleChange_apply w hf]
    exact (framePowers_map hE (hReg.sum c.quantum).1 hL
      (cut_unidentified_powers w hx hF hL hy.moments hvac)).undo_centre hL hp
  have hPhase (n : ℕ) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ v n = ω • z n := by
    obtain ⟨_, ω, hω, hFrame⟩ := unplaced_particle_frame w hf hx hF (hl n) (hy.valid n)
    refine ⟨ω, hω, ?_⟩
    simpa only [v, z, regularChange, newtonRegularFrame, fittedDisplacement_eq_soft S one_ne_zero,
      LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, ho] using hFrame (p n) x.o
  choose ω hω hFrame using hPhase
  have hJoint : JointColumn (S.jointEnergy c.hbar 1) L v := by
    apply jointColumn_of_rapid _ hE hL hPoly
    intro a ha
    obtain ⟨u, hu, hNear⟩ := hApprox a ha
    refine ⟨fun n => ω n • u n, hu.smul zero_le_one (.of_forall fun n => (hω n).le), ?_⟩
    filter_upwards [hNear] with n hn
    rw [hFrame, ← smul_sub, norm_smul, hω, one_mul]
    exact hn
  exact hJoint.ordinary hF

end QG.Scalar.Dynamics.Einstein
