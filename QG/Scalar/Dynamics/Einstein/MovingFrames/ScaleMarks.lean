import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleProbe
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScalePrefix

/-! Compare the signed word with the same word using free particle
flight. The two differentiations through the pulled-back earlier kicks
keep the small probe factor, also at coincident additions. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {A : Shear c}
    {S : Sectors x.H} {B : WhiteBasis} (w : Field x) (W : ℝ → Unitary x.H x.H)
    {s : ResponseScale} {b : ℕ → ℝ} {Y : ℕ → History → Amp}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)

include hx hF in
private theorem scale_shifted_kicks (l : TestsAtMarks)
    (h : ∀ p ∈ l, ScalePrefixAt w W s b Y p.1) :
    let C := fun Z n t =>
      (l.map fun p => responseClockLine w Z (s.L n) (b n) (scaleKickMean c s Y n) p t).prod
    ScaleJet x.F.energy s s.kick 1 1 (C x.wait) (C W) ∧
    ScaleJet x.F.energy s s.kick 1 1 (fun n t => (C x.wait n t).adjoint)
      (fun n t => (C W n t).adjoint) := by
  induction l with
  | nil =>
    have h₁ := ScaleJet.one x.F.energy s s.kick_nonneg (b := 1) (.of_forall fun _ => zero_le_one)
    simpa only [List.map_nil,List.prod_nil,
      ← ContinuousLinearMap.star_eq_adjoint, star_one] using And.intro h₁ h₁
  | cons p l ih =>
    obtain ⟨ha,hb⟩ := scale_pulled_line w hx hF W b Y p (h p List.mem_cons_self)
    obtain ⟨hc,hd⟩ := ih (fun a h₀ => h a (List.mem_cons_of_mem _ h₀))
    simpa only [List.map_cons,List.prod_cons,one_mul,
      ← ContinuousLinearMap.star_eq_adjoint,star_mul] using
      And.intro (ha.product hc) (hd.product hb)

include hx hF in
private theorem scale_shifted_mark (p : History × Label)
    (h : ∀ i ≤ p.1.length, ScalePrefixAt w W s b Y (p.1.take i)) :
    ScaleJet x.F.energy s s.kick 1 s.probe
      (fun n t => responseClockMark w x.wait (s.L n) (b n+t) p)
      (fun n t => responseClockMark w W (s.L n) (b n+t) p) := by
  let q (n : ℕ) := cis (ell c (amplitude c.hbar p.2) (Y n p.1))
  have hq : ∀ᶠ n in atTop, ‖q n‖ ≤ 1 := .of_forall fun _ => (Barriers.norm_cis _).le
  have hp : ScalePrefixAt w W s b Y p.1 := by simpa using h _ le_rfl
  have hK : ∀ a ∈ (responseEarlier p.1).reverse, ScalePrefixAt w W s b Y a.1 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    exact h i (List.mem_range.mp hi).le
  obtain ⟨hf,hr⟩ := scale_shifted_kicks w W hx hF _ hK
  have hQ := scale_pulled_probe w hx hF W b Y p hp
  have hResult := (hr.product hQ).product hf
  rw [one_mul,mul_one] at hResult
  apply ScaleJet.restore hq
  refine hResult.congr ?_ ?_
  all_goals
    filter_upwards [s.large.eventually_gt_atTop 0] with n hL
    exact funext fun t =>
      (response_clock_shifted_mark_centered w _ hL (b n) t p.1 p.2
        (scaleKickMean c s Y n) (q n)).symm

/-- The ordered product for a fixed clock, in the original incident frame. -/
def responseClockWord (w : Field x) (W : ℝ → Unitary x.H x.H) (a : TestsAtMarks)
    (L b : ℝ) : Op x.H := (a.map (responseClockMark w W L b)).prod

include hx hF in
/-- Each differentiated mark costs an additional factor L√R after
the first extraction of √R/L. The ordered product keeps these prices
and the factor R³/L² on the difference of either coefficient. -/
theorem response_scale_marks (a : TestsAtMarks)
    (h : ∀ p ∈ a, ∀ i ≤ p.1.length, ScalePrefixAt w W s b Y (p.1.take i)) :
    ScaleJet x.F.energy s s.kick 1 s.probe
      (fun n t => quantumResponse w a (s.L n) (b n + t))
      (fun n t => responseClockWord w W a (s.L n) (b n + t)) := by
  simp only [← response_clock_actual,responseClockWord]
  induction a with
  | nil =>
    simpa only [List.map_nil,List.prod_nil] using
      ScaleJet.one x.F.energy s s.kick_nonneg (s.probe_bounds.mono fun _ hl => hl.1)
  | cons p l ih =>
    exact (scale_shifted_mark w W hx hF p (h p List.mem_cons_self)).marks
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

end QG.Scalar.Fields
