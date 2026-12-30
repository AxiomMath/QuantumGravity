import QG.Scalar.Fields.Newton.Readings.HighSecondAlgebra
import QG.Scalar.Fields.Newton.Activation.HighJet
import QG.Scalar.Fields.Newton.Readings.HighQuadratic

/-! Affine operations on the displaced Taylor and Gram rows.
The same first and second coefficients apply at all retained precisions. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private broad_regular_mono broad_regular_add broad_regular_smul
  from QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadSecondContinuous

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants}
local notation "J" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "E" => (completedSectors.fock c.hbar).energy
local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
variable {I : Set ℝ} {L : ℕ → ℝ} {y : ℕ → ℝ → Amp}
    {T U : ℕ → Op completedHilbert} {t u : ℕ → Amp → ℝ}
    {B D W Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

private theorem high_op_add (hL : Tendsto L atTop atTop)
    (h : subpower atTop L (fun n => ‖T n‖) 0) (g : subpower atTop L (fun n => ‖U n‖) 0) :
    subpower atTop L (fun n => ‖T n + U n‖) 0 := by
  refine high_subpower_mono (high_subpower_add hL h g) (.of_forall fun n => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact norm_add_le _ _

theorem high_op_mul (hL : Tendsto L atTop atTop)
    (h : subpower atTop L (fun n => ‖T n‖) 0) (g : subpower atTop L (fun n => ‖U n‖) 0) :
    subpower atTop L (fun n => ‖T n * U n‖) 0 := by
  refine high_subpower_mono (closing_pair_subpower_mul hL h g) (.of_forall fun n => ?_)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact norm_mul_le _ _

theorem high_regular_one {H : Hilbert} {G : Spectrum H} :
    BroadRegular G I 0 (fun _ => 1) :=
  ⟨fun _ => continuousOn_const,fun _ => ⟨1,zero_le_one,fun _ _ _ => by simp⟩⟩

theorem high_regular_add {H : Hilbert} {G : Spectrum H} (hg : G.nonnegative)
    {m k : ℕ} {P Q : ℝ → Module.End ℂ (movingEnergyCore G)}
    (hP : BroadRegular G I m P) (hQ : BroadRegular G I k Q) :
    BroadRegular G I (max m k) (fun s => P s + Q s) :=
  broad_regular_add (broad_regular_mono hg (le_max_left _ _) hP)
    (broad_regular_mono hg (le_max_right _ _) hQ)

namespace HighJet

theorem add (h : HighJet c I L y T t) (g : HighJet c I L y U u)
    (hL : Tendsto L atTop atTop) :
    HighJet c I L y (fun n => T n + U n) (fun n => t n + u n) := by
  obtain ⟨B,D,hVar,hSecond,h⟩ := h
  obtain ⟨W,Q,gVar,gSecond,g⟩ := g
  have hScalar := h.value.add g.value hL
  have hForm := h.forms.add g.forms hL
  refine ⟨fun n s => B n s + W n s,fun n s => D n s + Q n s,
    (hVar.and gVar).mono (fun _ hn => hn.1.add hn.2),
    (hSecond.and gSecond).mono (fun _ hn s hs => (hn.1 s hs).add (hn.2 s hs)),
    high_op_add hL h.op g.op,hScalar.bound,hScalar.continuous,?_,?_,hForm.1,
    hForm.2,?_,?_,?_⟩
  · obtain ⟨C,hC,hc⟩ := h.line
    obtain ⟨A,hA,ha⟩ := g.line
    refine ⟨fun n p => C n p + A n p,fun p =>
      high_subpower_add (Real.tendsto_log_atTop.comp hL) (hC p) (hA p),?_⟩
    filter_upwards [hc,ha] with n hn₁ hn₂
    intro s hs
    obtain ⟨f,hf,hfN⟩ := hn₁ s hs
    obtain ⟨w,hw,hwN⟩ := hn₂ s hs
    refine ⟨_,hf.add hw,fun p => ?_⟩
    rw [weighted_amp_add]
    exact (normAmp_add_bound (hf.weighted p) (hw.weighted p)).trans
      (add_le_add (hfN p) (hwN p))
  · exact (h.regular.and g.regular).mono fun _ H => broad_regular_add H.1 H.2
  · exact (h.first.add g.first hL).congr (.of_forall fun _ _ _ => (smul_add _ _ _).symm)
  · exact (h.second.add g.second hL).congr (.of_forall fun _ _ _ => (smul_add _ _ _).symm)
  · intro k hk
    obtain ⟨P,hP,hP₃,hT⟩ := h.expansion k hk
    obtain ⟨R,hR,hR₃,hU⟩ := g.expansion k hk
    refine ⟨fun n s => P n s + R n s,?_,?_,hT.add hU hL⟩
    · filter_upwards [hP,hR] with n hp hr
      obtain ⟨m,hm⟩ := hp
      obtain ⟨l,hl⟩ := hr
      exact ⟨_,high_regular_add (completedSectors.joint_nonnegative c.quantum zero_le_one) hm hl⟩
    · refine (hP₃.add hR₃ hL).congr (.of_forall fun n s _ => ?_)
      simp only [Pi.add_apply,Complex.ofReal_add,smul_add,add_smul]
      abel

theorem smul (h : HighJet c I L y T t) (hL : Tendsto L atTop atTop)
    (hI : IsCompact I) {a : ℕ → ℝ} (ha : subpower atTop (Real.log ∘ L) a 0) :
    HighJet c I L y (fun n => a n • T n) (fun n => a n • t n) := by
  obtain ⟨B,D,hVar,hSecond,h⟩ := h
  have hA : HighScalar I L (fun n _ => a n) := HighScalar.constant ha
  have hScalar := hA.mul h.value hL
  have hForm := h.forms.smul hA hL hI
  have h₀ := high_subpower_log hL ha
  refine ⟨fun n s => (a n:ℂ) • B n s,fun n s => (a n:ℂ) • D n s,
    hVar.mono (fun n hn => hn.smul (a := fun _ => a n) continuousOn_const),
    hSecond.mono (fun n hn s hs => (hn s hs).smul (a n)),
    ?_,hScalar.bound,hScalar.continuous,?_,hA.regular hI h.regular,
    hForm.1,hForm.2,?_,?_,?_⟩
  · simpa only [norm_smul,Real.norm_eq_abs] using
      closing_pair_subpower_mul hL (high_subpower_abs h₀) h.op
  · obtain ⟨C,hC,hc⟩ := h.line
    refine ⟨fun n p => |a n| * C n p,fun p =>
      closing_pair_subpower_mul (Real.tendsto_log_atTop.comp hL) (high_subpower_abs ha) (hC p),?_⟩
    filter_upwards [hc] with n hn
    intro s hs
    obtain ⟨f,hf,hfN⟩ := hn s hs
    refine ⟨_,hf.smul (a n),fun p => ?_⟩
    rw [weightAmp_real_smul,normAmp_real_smul _ (hf.weighted _)]
    exact mul_le_mul_of_nonneg_left (hfN p) (abs_nonneg _)
  · exact (h.first.smul (hA.price hL) hL).congr (.of_forall fun _ _ _ => smul_comm _ _ _)
  · exact (h.second.smul (hA.price hL) hL).congr (.of_forall fun _ _ _ => smul_comm _ _ _)
  · intro k hk
    obtain ⟨P,hP,hP₃,hT⟩ := h.expansion k hk
    refine ⟨fun n s => (a n:ℂ) • P n s,?_,?_,hT.smul h₀ hL⟩
    · filter_upwards [hP] with n hp
      obtain ⟨m,hm⟩ := hp
      exact ⟨m,broad_regular_smul hI continuousOn_const hm⟩
    · refine (hP₃.smul (hA.price hL) hL).congr (.of_forall fun n s _ => ?_)
      simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,smul_sub,smul_add]
      rw [← smul_smul,smul_comm (a n:ℂ) (((L n)⁻¹:ℝ):ℂ),
        smul_comm (a n:ℂ) ((((L n)⁻¹:ℝ):ℂ)^2)]

theorem sub (h : HighJet c I L y T t) (g : HighJet c I L y U u)
    (hL : Tendsto L atTop atTop) (hI : IsCompact I) :
    HighJet c I L y (fun n => T n - U n) (fun n => t n - u n) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul hL hI
    (high_subpower_const (Real.tendsto_log_atTop.comp hL) (-1))) hL

end HighJet

end QG.Scalar.Fields
