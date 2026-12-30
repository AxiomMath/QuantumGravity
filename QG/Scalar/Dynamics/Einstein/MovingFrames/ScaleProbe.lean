import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleAlgebra
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleKick
import QG.Scalar.Dynamics.Einstein.Fluctuations.CentredPull

/-! The two small insertions in `sp:II:dy:ideal`. In each case the same fixed operator acts
between the two fitted frames, so the graph of the difference needs the clock gain only
once. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {k a : ℕ → ℝ} {U V : ℕ → ℝ → Op H}

theorem ScaleJet.phase (h : ScaleJet E s k a a U V)
    {q : ℕ → ℂ} (hq : ∀ᶠ n in atTop, ‖q n‖ ≤ 1) :
    ScaleJet E s k a a (fun n t => q n • U n t) (fun n t => q n • V n t) := by
  let A (n : ℕ) (_ : ℝ) := q n • (1 : Op H)
  have hf : ScaleJet E s k 1 1 A A := by
    apply ScaleJet.constant h.rate (.of_forall fun _ => zero_le_one)
    intro p u v hp
    rw [one_mul]
    exact hp.smul zero_le_one hq
  simpa only [A,smul_mul_assoc,one_mul] using hf.product h

variable {c : Constants} {x : Realized c} {A : Shear c}
  {S : Sectors x.H} {B : WhiteBasis} (w : Field x)
  (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)

def responseProbeDelta (w : Field x) (L : ℝ) (z : Label) : Op x.H :=
  pullOp (cutEntry x L) (unitaryOp (w.W (responseProbe L (amplitude c.hbar z)))) - 1

include hx hF in
theorem response_scale_probe (z : Label) (hk : ∀ᶠ n in atTop, 0 ≤ k n) :
    let P := fun n (_ : ℝ) => responseProbeDelta w (s.L n) z
    ScaleJet x.F.energy s k s.probe s.probe P P := by
  intro P
  apply ScaleJet.constant hk (s.probe_bounds.mono fun _ hn => hn.1)
  intro p u v h
  refine ⟨ScaleColumn.probe w hx hF z h.actual, ScaleColumn.probe w hx hF z h.ideal,?_⟩
  have hg := ScaleColumn.probe w hx hF z h.gap
  rw [mul_left_comm] at hg
  exact hg.congr (.of_forall fun _ => map_sub _ _ _)

variable (W : ℝ → Unitary x.H x.H) (b : ℕ → ℝ) (Y : ℕ → History → Amp)

/-- The paired moving frames at a date, with the common scalar
chosen before taking either generator graph. -/
def ScalePrefixAt (w : Field x) (W : ℝ → Unitary x.H x.H) (s : ResponseScale)
    (b : ℕ → ℝ) (Y : ℕ → History → Amp) (d : History) : Prop :=
  (∀ᶠ n in atTop, Amplitude (toAmp c (Y n d))) ∧
    ScaleTransport x.F.energy s
      (fun n => responseCutPrefix w x.wait (s.L n) (b n) d (Y n d))
      (fun n => responseCutPrefix w W (s.L n) (b n) d (Y n d))

def scaleKickMean (c : Constants) (s : ResponseScale) (Y : ℕ → History → Amp)
    (n : ℕ) (p : History × Label) : ℝ :=
  (s.L n)^2 * ell c (amplitude c.hbar p.2) (Y n p.1)

include hx hF in
theorem scale_pulled_line (p : History × Label) (h : ScalePrefixAt w W s b Y p.1) :
    let C (Z : ℝ → Unitary x.H x.H) (n : ℕ) :=
      responseClockLine w Z (s.L n) (b n) (scaleKickMean c s Y n) p
    ScaleJet x.F.energy s s.kick 1 1 (C x.wait) (C W) ∧
    ScaleJet x.F.energy s s.kick 1 1 (fun n t => (C x.wait n t).adjoint)
      (fun n t => (C W n t).adjoint) := by
  intro C
  have hf : ScaleJet x.F.energy s s.kick 1 1 (C x.wait) (C W) := by
    refine ((response_scale_kick w hx hF p.2 s).pull h.2).congr ?_ ?_
    all_goals
      filter_upwards [s.large.eventually_gt_atTop 0,h.1] with n hL hy
      exact funext fun t => (response_centred_kick w _ hx hL hy p.2 t).symm
  refine ⟨hf,hf.reverse.congr ?_ ?_⟩
  all_goals
    filter_upwards [s.large.eventually_gt_atTop 0] with n hL
    have hg := line_valid (dilate_valid hL (amplitude_valid c.quantum p.2)) (s.L n)
    exact funext fun t => ((response_frame_line w _ hg (scaleKickMean c s Y n p)).2.1 t).symm

include hx hF in
theorem scale_pulled_probe (p : History × Label) (h : ScalePrefixAt w W s b Y p.1) :
    let q (n : ℕ) := cis (ell c (amplitude c.hbar p.2) (Y n p.1))
    let C (Z : ℝ → Unitary x.H x.H) (n : ℕ) (_ : ℝ) :=
      responseClockMark w Z (s.L n) (b n) p - q n • 1
    ScaleJet x.F.energy s s.kick s.probe s.probe (C x.wait) (C W) := by
  intro q C
  have hq : ∀ᶠ n in atTop, ‖q n‖ ≤ 1 := .of_forall fun _ => (Barriers.norm_cis _).le
  refine (((response_scale_probe (s := s) w hx hF p.2 s.kick_nonneg).pull h.2).phase hq).congr
    ?_ ?_
  all_goals
    filter_upwards [s.large.eventually_gt_atTop 0,h.1] with n hL hy
    exact funext fun _ => (response_centred_probe w _ hx hL hy p.2).symm

end QG.Scalar.Fields
