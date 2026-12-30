import QG.Scalar.Dynamics.Einstein.Fluctuations.QuadraticTangent
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleJoint
import QG.Scalar.Fields.Newton.Cubic.NewtonTrialOpening

/-! `sp:II:dy:fit` and `sp:II:dy:moving`. The shear part of the fitted change has exact
Weyl transport. Its common phase is absorbed in the leading unitary, so only the regular
change needs a moving expansion. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open QG.Scalar.Geometry (tangentComp)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {A : Shear c} {B : WhiteBasis}
    {w : Field x} {f : Factors x} {L : ℕ → ℝ} {y p : ℕ → Amp} {R : ℕ → Tangent}

private theorem kick_pure (A : Shear c) {l : ℝ} (hl : 0 < l) (g : Amp) :
    (responseLargeKickQuadratic A hl g).L = 0 := by
  ext
  rfl

/-- The amplitude differential of the shear at a fitted centre. -/
def kickTangent (A : Shear c) {l : ℝ} (hl : 0 < l) (g : Amp) : Tangent :=
  (quadratic_mark_tangent (responseLargeKickQuadratic A hl g)
    (kick_pure A hl g) rfl (-1/c.hbar)).choose

theorem kickTangent_apply (A : Shear c) {l : ℝ} (hl : 0 < l) (g : Amp)
    {a : Amp} (ha : Amplitude a) :
    let P := responseLargeKickQuadratic A hl g
    (kickTangent A hl g).direct a = P.quadraticShearLabel (-1/c.hbar) a ∧
      (kickTangent A hl g).inverse a = P.quadraticShearLabel (-(-1/c.hbar)) a :=
  (quadratic_mark_tangent (responseLargeKickQuadratic A hl g)
    (kick_pure A hl g) rfl (-1/c.hbar)).choose_spec.1 a ha

theorem kick_expansion (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hy : FittedCentre c L y) :
    CutExpansion S c.hbar L
      (fun n => (responseLargeKickQuadratic A (hl n) (toAmp c (y n))).action S B (-1/c.hbar))
      (fun n => kickTangent A (hl n) (toAmp c (y n))) := by
  let P n := responseLargeKickQuadratic A (hl n) (toAmp c (y n))
  let t := -1/c.hbar
  have hInv (n : ℕ) : ((P n).action S B t).symm = (P n).action S B (-t) := by
    ext v
    apply ((P n).action S B t).injective
    rw [LinearIsometryEquiv.apply_symm_apply, WickForm.group, add_neg_cancel,
      WickForm.action_zero]
  apply CutExpansion.exact _ (fun _ hv => hy.action A S B hL hl hv t) _ hL
  · exact fun n => (quadratic_mark_tangent (P n) (kick_pure A _ _) rfl t).choose_spec.2 S B
  · intro v hv
    change JointColumn _ _ (fun n => ((P n).action S B t).symm (v n))
    simp only [hInv]
    exact hy.action A S B hL hl hv (-t)

/-- In the regular factor the incident displacement already contains
the shear drift. The exit is the ordinary particle displacement. -/
def regularChange (f : Factors x) (A : Shear c) (S : Sectors x.H) {l : ℝ}
    (hl : 0 < l) (y p : Amp) : Unitary x.H x.H :=
  (newtonRegularFrame f A S hl (toAmp c y)).trans
    (fittedDisplacement (x := x) S l 1 p).symm

theorem particle_change_expansion (w : Field x) (hf : Assigned x f)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n) (hy : FittedCentre c L y)
    (hReg : CutExpansion S c.hbar L (fun n => regularChange f A S (hl n) (y n) (p n)) R) :
    CutExpansion S c.hbar L (fun n => particleChange w f S (L n) (y n) (p n))
      (fun n => tangentComp (kickTangent A (hl n) (toAmp c (y n))) (R n)) := by
  choose ω hω hEntry using fun n => (unplaced_particle_frame w hf hx hF (hl n) (hy.valid n)).2
  apply ((kick_expansion A S B hL hl hy).trans hReg hL).phase hω
  intro n v
  simp only [particleChange,regularChange,newtonRegularFrame,
    LinearIsometryEquiv.trans_apply,hEntry n]
  rw [fittedDisplacement_eq_soft S one_ne_zero]
  rfl

end QG.Scalar.Dynamics.Einstein
