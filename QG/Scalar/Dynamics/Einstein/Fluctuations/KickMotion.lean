import QG.Scalar.Dynamics.Einstein.Fluctuations.KickCentre
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLines
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleFlat
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMoving

/-! `sp:II:dy:ideal`. The two insertions into the moving quadratic impulse cost R and R² in
every normalized energy graph. The date can have either sign. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {H : Hilbert} {s : ResponseScale}
    {f : ℕ → ℝ → Amp} (A : Shear c) (S : Sectors H) (B : WhiteBasis)

private theorem kick_action_small :
    ∀ {l : ℝ}, 0 < l → ∃ C ≥ (0 : ℝ), ∀ {g : Amp}, Amplitude g →
      (∀ j, Amplitude (weightAmp (labelWeight j) g)) →
      ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power 1) v w → ∀ a : ℝ,
      ‖(scaleKickForm A l g).action S B a v - v‖ ≤
        |a| * (C * normAmp (weightAmp (labelWeight 4) g) * ‖w‖) := by
  have hE := S.energyScale c.quantum
  obtain ⟨C,hC,hGraph⟩ := QG.Scalar.Integration.RegisteredQuiet.quadratic_graphControl A S hE
  intro l hl
  refine ⟨C 0 * scaleCost l^4,mul_nonneg (hC _).le (by positivity),?_⟩
  intro g hg hw v w hv a
  have hinv := (Removal.graphInverse_iff hE.nonnegative 1 v w).mp (by exact_mod_cast hv)
  obtain ⟨T,_,_,hT,_,_,hG,_⟩ := hGraph B hl hg hw 0
  let P := responseLargeKickQuadratic A hl g
  have hv' : Graph (P.stoneSpectrum S B).operator v (T w) := by
    rw [hinv]
    exact hG _
  rw [scaleKickForm,dite_eq_left hl]
  have h := rareReturn_stone_move (P.stone_action S B) hv' 0 a
  rw [sub_zero,P.action_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((T.le_opNorm w).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) (abs_nonneg _))

private theorem kick_lines {g : ℕ → Amp} (hg : ScaleLabel s.L g) (τ : ℝ) :
    let E := (S.fock c.hbar).energy
    let Q := fun n => scaleKickForm A (s.L n) (g n)
    ScaleMotion E s (fun n t => unitaryOp ((Q n).action S B (τ*t))) ∧
      ScaleMotion E s (fun n t => unitaryOp ((Q n).action S B (τ*t^2))) := by
  intro E Q
  obtain ⟨K,hK,hPrice,_⟩ := hg.kick_control A S B
  have h (r : ℝ) := scale_stone_lines (s := s) (k := s.R)
    (s.range.mono fun _ hn => hn.1)
    (.of_forall fun n => (Q n).stone_action S B)
    (fun {_ _} hu => hu.wick_insert S B (S.energyScale c.quantum).nonnegative hK hPrice) r
  refine ⟨(h τ).1.motion, ((h (2*τ)).2.motion).congr ?_⟩
  exact .of_forall fun n => .of_forall fun t => by
    dsimp only
    rw [show 2*τ*(t^2/2) = τ*t^2 by ring]

theorem ScaleLabelJet.kick_motion (hf : ScaleLabelJet s.L f) (τ : ℝ) :
    ScaleMotion (S.fock c.hbar).energy s (fun n t =>
      unitaryOp ((scaleKickForm A (s.L n) (f n t)).action S B τ)) := by
  have hValid := hf.valid
  obtain ⟨hBase,d,e,r,hd,he,hr⟩ := hf
  let E := (S.fock c.hbar).energy
  let Q := fun n => scaleKickForm A (s.L n)
  let P := fun n => Q n (f n 0)
  have hR : ∀ᶠ n in atTop, 0 ≤ s.R n := s.range.mono fun _ h => zero_le_one.trans h.1
  have hStatic : ScaleMotion E s (fun n _ => unitaryOp ((P n).action S B τ)) := by
    obtain ⟨K,hK,hPrice,hThird⟩ := hBase.kick_control A S B
    have hAction {p u} (hu : ScaleColumn E s p u) :=
      hu.wick_action S B (S.energyScale c.quantum).nonnegative hK hPrice hThird τ
    apply ScaleJet.motion
    apply ScaleJet.constant hR (.of_forall fun _ => zero_le_one)
    intro p u v hu
    rw [one_mul]
    exact ⟨hAction hu.actual,hAction hu.ideal,
      (hAction hu.gap).congr (.of_forall fun n => map_sub ((P n).action S B τ) _ _)⟩
  have hRest : ScaleMotion E s (fun n t => unitaryOp ((Q n (r n t)).action S B (τ*t^3))) := by
    apply ScaleJet.motion
    apply scale_flat hR
    filter_upwards [s.large.eventually_gt_atTop 0,hr] with n hl hn
    refine ⟨fun v => by rw [zero_pow (by decide : 3 ≠ 0),mul_zero,WickForm.action_zero],?_⟩
    intro v w hv
    obtain ⟨C,hC,hSmall⟩ := kick_action_small A S B hl
    obtain ⟨M,_,hM⟩ := hn.2 4
    refine ⟨|τ| * (C*M*‖w‖),?_⟩
    filter_upwards [hM,hn.1] with t ht ht'
    refine (hSmall ht'.1 ht'.2.1 hv (τ*t^3)).trans ?_
    rw [abs_mul,abs_pow,mul_right_comm |τ|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC) (norm_nonneg _))
      (abs_nonneg _)) (by positivity)
  apply (hStatic.mul ((kick_lines A S B hd τ).1.mul
    ((kick_lines A S B he τ).2.mul hRest))).congr
  filter_upwards [s.large.eventually_gt_atTop 0,hBase.valid,hd.valid,he.valid,hr,hValid]
    with n hl hn h₁ h₂ h₃ hv
  filter_upwards [h₃.1,hv] with t ht hv
  have hD := line_valid h₁.1 t
  have hE := line_valid h₂.1 (t^2)
  have hR := line_valid ht.1 (t^3)
  have h₀₁ := amplitude_add hn.1 hD
  have h₀₂ := amplitude_add h₀₁ hE
  rw [(scale_kick_congr A hl hv (amplitude_add h₀₂ hR) ht.2.2).2]
  apply ContinuousLinearMap.ext
  intro v
  simp only [P,Q,scaleKickForm,dite_eq_left hl,mul_apply_eq_comp]
  change _ = (responseLargeKickQuadratic A hl _).action S B τ v
  rw [kick_action_add A S B hl h₀₂ hR,kick_action_add A S B hl h₀₁ hE,
    kick_action_add A S B hl hn.1 hD,kick_action_smul A S B hl h₁.1,
    kick_action_smul A S B hl h₂.1,kick_action_smul A S B hl ht.1]
  rfl

theorem ScaleLabelJet.kick (hf : ScaleLabelJet s.L f) (τ : ℝ) :
    ScaleMoving (S.fock c.hbar).energy s (fun n t =>
      (scaleKickForm A (s.L n) (f n t)).action S B τ) := by
  refine ⟨fun _ _ => 1,fun _ _ => norm_one,?_,?_⟩
  · simp only [one_smul]
    exact hf.kick_motion A S B τ
  · simp only [map_one,one_smul]
    apply (hf.kick_motion A S B (-τ)).congr
    refine .of_forall fun n => .of_forall fun t => ?_
    apply ContinuousLinearMap.ext
    intro v
    let P := scaleKickForm A (s.L n) (f n t)
    change P.action S B (-τ) v = (P.action S B τ).symm v
    rw [LinearIsometryEquiv.eq_symm_apply,P.group,add_neg_cancel,P.action_zero]

end QG.Scalar.Fields
