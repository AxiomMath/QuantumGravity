import QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
import QG.Scalar.Dynamics.Einstein.MovingFrames.DilatedQuadratic
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Einstein.Fluctuations.PlainOrdinary
import QG.Scalar.Dynamics.Einstein.MarkedWords.TwoQuadratics
import QG.Scalar.Laboratory.Communication.WorkingSpace.ComovingWeyl

/-! The low part of `sp:III:first-return` on the original joint graph. The cutoff only
restricts high momentum, so no infrared weight is charged to the probe. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition Spectral QG.Scalar.Dynamics.Einstein
open QG.Scalar.Measurements.Laboratory (jointLabelWeight)
open private wick_action_norm_sub_le from QG.Scalar.Laboratory.Communication.WorkingSpace.ComovingWeyl
open private weightAmp_budget from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private weightAmp_real_smul from QG.Scalar.Integration.Propagation.RegisteredComovingQuadratic
open private normAmp_real_smul from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {H : Hilbert}

private theorem flight_truncate_weight {f : Amp} (hf : Amplitude f) {R : ℝ} (hR : 1 ≤ R)
    (m : ℕ) :
    let g := {k : Space3 | ‖k‖ ≤ R}.indicator f
    Amplitude (weightAmp (jointLabelWeight m) g) ∧
      normAmp (weightAmp (jointLabelWeight m) g) ≤ (2*R)^m * normAmp f := by
  intro g
  let V := {k : Space3 | ‖k‖ ≤ R}
  have hV : MeasurableSet V := measurableSet_le measurable_norm measurable_const
  have hEq : weightAmp (jointLabelWeight m) g = weightAmp (V.indicator (jointLabelWeight m)) f := by
    funext k
    change weightAmp _ (V.indicator f) k = _
    by_cases hk : k ∈ V <;> simp [weightAmp,hk]
  have hOne : weightAmp (fun _ => 1) f = f := by funext k i; simp [weightAmp]
  have hM : Measurable (jointLabelWeight m) := by unfold jointLabelWeight; fun_prop
  have hR₀ := zero_lt_one.trans_le hR
  rw [hEq]
  have h := weightAmp_budget hf (hM.indicator hV) (show Amplitude (weightAmp (fun _ => 1) f) by
    rwa [hOne]) (by positivity : 0 ≤ (2*R)^m) (fun k => by
      rw [abs_one,mul_one]
      by_cases hk : k ∈ V
      · rw [Set.indicator_of_mem hk,jointLabelWeight,abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hR,show ‖k‖ ≤ R from hk]) _
      · rw [Set.indicator_of_notMem hk,abs_zero]
        positivity)
  rwa [hOne] at h

private theorem flight_joint_quadratic {S : Sectors H} {B : WhiteBasis}
    {P : WickForm} {K : ℕ → ℝ} {E : Spectrum H}
    (hP : P.GraphControl S B E K) (hE : E.nonnegative)
    {v z : H.E} (hz : Graph (E.power 1) v z) (t : ℝ) :
    ‖P.action S B t v - v‖ ≤ |t| * (K 0 * ‖z‖) := by
  obtain ⟨T,_,_,hT,_,_,hG,_⟩ := hP 0
  have h : Graph (P.stoneSpectrum S B).operator v (T z) := by
    rw [(graphInverse_iff hE 1 v z).mp (by simpa only [Nat.cast_one] using hz)]
    exact hG z
  exact (wick_action_norm_sub_le S B P t h).trans
    (mul_le_mul_of_nonneg_left (T.le_of_opNorm_le hT _) (abs_nonneg _))

private theorem flight_truncated_weyl_bound (A : Shear c) (S : Sectors H) (B : WhiteBasis) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ {M : ℝ}, 1 ≤ M →
    ∀ {f : Amp}, Amplitude f →
      (∀ m, Amplitude (weightAmp (jointLabelWeight m) f)) →
      normAmp (weightAmp (jointLabelWeight 3) f) ≤ M →
      normAmp (weightAmp (jointLabelWeight 4) f) ≤ M →
      ∀ {v z : H.E}, Graph ((S.jointEnergy c.hbar 1).power 1) v z →
      ‖(S.scaling L).symm (A.W S B (dilate L f) (S.scaling L v)) - S.displacement f v‖ ≤
        C * (L^(1/16 : ℝ)/L) * M^3 * ‖z‖ := by
  obtain ⟨D,hD,hQ⟩ := joint_dilated_quadratic_control A S B (by norm_num : (0:ℝ) < 1/16)
  obtain ⟨G,hG,hU⟩ := ordinary_joint_power S c.quantum 1
  let t := -1/c.hbar
  let s := t*(1/4)
  let r := t*(3/4)
  refine ⟨(|s| + |r| * (4*G))*D 0, by positivity [hD 0], ?_⟩
  intro L hL M hM f hf hw h₃ h₄ v z hz
  have hp := zero_lt_one.trans_le hL
  have hm := zero_lt_one.trans_le hM
  let E := S.jointEnergy c.hbar 1
  have hE := (S.jointScale c.quantum zero_le_one).nonnegative
  let P := (A.form (shift (dilate L f))).quadraticPart.pullback (dilationFrame hp)
  let K := D 0 * (L^(1/16 : ℝ)/L) * M
  have hK : 0 ≤ K := by unfold K; positivity [hD 0]
  have hStep {u y : H.E} (hy : Graph (E.power 1) u y) (a : ℝ) :
      ‖P.action S B a u - u‖ ≤ |a| * (K * ‖y‖) := by
    have h := flight_joint_quadratic (hQ hL hf hw) hE hy a
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ (by positivity [hD 0]))
        (norm_nonneg _)) (abs_nonneg _))
  let g := (2/3 : ℝ) • f
  have hg : Amplitude g := line_valid hf _
  have hg₃ : Amplitude (weightAmp (jointLabelWeight 3) g) := by
    unfold g
    rw [weightAmp_real_smul]
    exact line_valid (hw 3) _
  have hgN : normAmp (weightAmp (jointLabelWeight 3) g) ≤ M := by
    unfold g
    rw [weightAmp_real_smul,normAmp_real_smul _ (hw 3),abs_of_pos (by norm_num : (0:ℝ) < 2/3)]
    linarith only [hm,h₃]
  obtain ⟨y,hy,hyN⟩ := hU hg hg₃ (by simpa only [Nat.cast_one] using hz :
    Graph (E.power (↑(1 : ℕ))) v z)
  rw [Nat.cast_one] at hy
  have hyB : ‖y‖ ≤ 4*G*M^2 * ‖z‖ := by
    rw [pow_one] at hyN
    exact hyN.trans (mul_le_mul_of_nonneg_right (by
      have hn : 0 ≤ normAmp (weightAmp (jointLabelWeight 3) g) := Real.sqrt_nonneg _
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith only [hgN,hM] : 1 + normAmp (weightAmp (jointLabelWeight 3) g) ≤ 2*M) 2)
        hG.le).trans_eq (by ring)) (norm_nonneg _))
  have hSplit := cut_weyl_scaled_split A S B hp hf 1 v
  simp only [one_smul,mul_one] at hSplit
  have hLine : S.displacement f v = S.displacement ((1/3 : ℝ) • f) (S.displacement g v) := by
    rw [ordinary_line S hf,show (1/3 : ℝ)+2/3 = 1 by norm_num,one_smul]
  rw [hSplit,hLine,← map_sub,LinearIsometryEquiv.norm_map]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (P.action S B r (S.displacement g v)) _).trans
  rw [← map_sub,LinearIsometryEquiv.norm_map,← map_sub,LinearIsometryEquiv.norm_map]
  apply (add_le_add (hStep hz s) (hStep hy r)).trans
  have hM₂ := one_le_pow₀ hM (n := 2)
  calc
    _ ≤ |s| * (K * ‖z‖) * M^2 + |r| * (K * (4*G*M^2 * ‖z‖)) :=
      add_le_add (le_mul_of_one_le_right (by positivity) hM₂)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyB hK) (abs_nonneg _))
    _ = _ := by unfold K; ring

/-- On every moving joint column the low part of any bounded incident
amplitude costs a vanishing error. The bound is uniform even for labels
concentrating at the origin. -/
theorem flight_low_weyl (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {v : ℕ → H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v)
    {f : ℕ → Amp} (hf : ∀ n, Amplitude (f n)) {F : ℝ} (hF : 0 ≤ F)
    (hb : ∀ᶠ n in atTop, normAmp (f n) ≤ F) :
    let g := fun n => {k : Space3 | ‖k‖ ≤ L n ^ (1/16 : ℝ)}.indicator (f n)
    Tendsto (fun n => ‖(S.scaling (L n)).symm
      (A.W S B (dilate (L n) (g n)) (S.scaling (L n) (v n))) -
      S.displacement (g n) (v n)‖) atTop (𝓝 0) := by
  intro g
  obtain ⟨C,hC,hStep⟩ := flight_truncated_weyl_bound A S B
  obtain ⟨D,hD,hJoint⟩ := hv 1 (1/16) (by norm_num)
  let Z := C * (16*(1+F))^3 * D
  have hLim : Tendsto (fun n => Z * (L n)^(-(1/8) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/8)).comp hL).const_mul Z
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ hLim
  filter_upwards [hL.eventually (eventually_ge_atTop 1),hJoint,hb] with n hn hvn hfn
  let R := L n ^ (1/16 : ℝ)
  let M := (2*R)^4 * (1+F)
  have hp := zero_lt_one.trans_le hn
  have hR : 1 ≤ R := Real.one_le_rpow hn (by norm_num)
  have hr : 1 ≤ 2*R := by linarith only [hR]
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
    (le_add_of_nonneg_right hF)
  have hM₀ := zero_lt_one.trans_le hM
  have hW (m : ℕ) := flight_truncate_weight (hf n) hR m
  have hNorm (m : ℕ) (hm : m ≤ 4) :
      normAmp (weightAmp (jointLabelWeight m) (g n)) ≤ M := by
    exact (hW m).2.trans (mul_le_mul (pow_le_pow_right₀ hr hm)
      (by linarith only [hfn] : normAmp (f n) ≤ 1+F) (Real.sqrt_nonneg _) (by positivity))
  have hg : Amplitude (g n) := amplitude_indicator (hf n)
    (measurableSet_le measurable_norm measurable_const)
  obtain ⟨z,hz,hzn⟩ := hvn
  rw [Nat.cast_one] at hz
  refine (hStep hn hM hg (fun m => (hW m).1) (hNorm 3 (by decide))
    (hNorm 4 le_rfl) hz).trans
    ((mul_le_mul_of_nonneg_left hzn (by positivity)).trans_eq ?_)
  have hRate : R^14 / L n = (L n)^(-(1/8) : ℝ) := by
    unfold R
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub_one hp.ne']
    norm_num
  rw [← hRate]
  change C * (R / L n) * M^3 * (D * R) = Z * (R^14 / L n)
  unfold M Z
  ring

end QG.Scalar.Fields
