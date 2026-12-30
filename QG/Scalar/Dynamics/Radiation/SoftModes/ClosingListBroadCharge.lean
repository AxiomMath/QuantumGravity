import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadClock
import QG.Scalar.Dynamics.Radiation.Counting.LargeFittedCharge
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetExitResidual

/-! Fitted charge prices from the broad comparison and the raw time band. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private subpower_zero_add from QG.Scalar.Fields.Returns.Closing.RareReturnFilteredColumn
open private graphBound_mono_carry from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareCarry

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

/-- The broad incident cap puts the scaled input in the fixed particle sector. -/
theorem fittedFrame_broad_eq (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : Assigned x f)
    (hParticle : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hL : Tendsto L atTop atTop) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    {d : History} {y : ℕ → Amp} :
    ∀ᶠ n in atTop, ∀ j : ℕ, (2 : ℝ)^j ≤ (L n)^(41/100 : ℝ) → ∀ v,
      rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(41/100 : ℝ)) →
      (fittedFrame f S (L n) (b n) (y n)).symm
        (exitRun w d (L n) (b n) (x.F.scaling (L n) v)) =
      (((pulseLabFrame x S (L n) 0).trans
        ((f.particle.trans (exitRun w d (L n) (b n))).trans f.particle.symm)).trans
        (pulseLabFrame x S (L n) (L n • toAmp c (y n))).symm) v := by
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hFix := pulseOutgoingBand_scaling_symm_fixed S hF f.particle hParticle
  filter_upwards [hL.eventually_ge_atTop 1,hL.eventually hFix,hb] with n hn hFix hb
  intro j hj v hv
  have hCap : (L n)^(41/100 : ℝ) ≤ (L n)^(9/10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  have hv' : rareReturnOutgoingBand x.F.energy v ((2 : ℝ)^j) ((L n)^(9/10 : ℝ)) :=
    hv.mono fun _ he => ⟨he.1,he.2.1,he.2.2.trans hCap⟩
  have hFix' : f.particle (S.scaling (L n) v) = S.scaling (L n) v := by
    have h := congrArg f.particle (hFix (hj.trans hCap) hv')
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h.symm
  rw [fittedFrame,particle_frame_eq f ha,fittedDisplacement_eq_soft S hb]
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans,
    pulseLabFrame,hScale,S.displacement_zero,hFix']

/-- Lift the leading comparison column and apply the raw time estimate to its fitted residual. -/
theorem fittedChargePrices_of_broad (w : Field x) (f : Factors x) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (ha : Assigned x f)
    (hParticle : ∀ v, boundedEnergy x 1 v → f.particle v = v)
    (hsmall : SmallSignal L b) (hb : subpower atTop L (fun n => |b n|⁻¹) 0)
    {d : History} {y grad : ℕ → Amp} {F : ℝ → Amp → ℝ}
    {V : ℕ → Unitary x.H x.H}
    (h : BroadComparison x L (fun n => ((pulseLabFrame x S (L n) 0).trans
      ((f.particle.trans (exitRun w d (L n) (b n))).trans f.particle.symm)).trans
      (pulseLabFrame x S (L n) (L n • toAmp c (y n))).symm) V)
    (hRaw : ∃ k : ℕ, ∀ᶠ n in atTop, BroadTimeBand f S (L n) (b n) (y n) (grad n)
      (F (L n) (y n)) k) : FittedChargePrices w f S d L b y grad F := by
  have hL := hsmall.1
  have hb₀ : ∀ᶠ n in atTop, b n ≠ 0 := hsmall.2.eventually self_mem_nhdsWithin
  obtain ⟨k,hRaw⟩ := hRaw
  obtain ⟨Gₖ,hGₖ,hBandₖ⟩ := h.bands hL k
  obtain ⟨G₁,hG₁,hBand₁⟩ := h.bands hL 1
  let κ (n : ℕ) : ℝ := 2*|b n|⁻¹
  let G (n : ℕ) : ℝ := 1 + |G₁ n| + |Gₖ n|
  have hConst (A : ℝ) : subpower atTop L (fun _ => A) 0 := by
    intro ε hε
    simpa only [Function.comp_apply,zero_add] using
      Tendsto.eventually_ge_atTop ((tendsto_rpow_atTop hε).comp hL) |A|
  have hκ : subpower atTop L κ 0 := closing_pair_subpower_mul hL (hConst 2) hb
  have hG : subpower atTop L G 0 := by
    have hAbs (n : ℕ) : abs ((1 : ℝ) + |G₁ n|) = 1 + |G₁ n| :=
      abs_of_nonneg (add_nonneg zero_le_one (abs_nonneg _))
    simpa only [G,abs_one,hAbs] using
      subpower_zero_add hL (subpower_zero_add hL (hConst 1) hG₁) hGₖ
  have hBroad : ∀ᶠ n in atTop, 1 < κ n * |b n| := by
    filter_upwards [hb₀] with n hn
    dsimp only [κ]
    rw [mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr hn),mul_one]
    norm_num
  have hEq := fittedFrame_broad_eq w f S hF ha hParticle hL hb₀ (d := d) (y := y)
  refine ⟨κ,G,1,le_rfl,hκ,hG,?_,?_,?_⟩
  · exact hBroad.mono fun _ hn hSmall => (hn.not_ge hSmall).elim
  · exact hBroad.mono fun _ hn hSmall => (hn.not_ge hSmall).elim
  · filter_upwards [hEq,hRaw,hBand₁,hBandₖ] with n hEq hRaw hBand₁ hBandₖ
    intro _ j hj v hv
    let J := fittedFrame f S (L n) (b n) (y n)
    let out := exitRun w d (L n) (b n) (x.F.scaling (L n) v)
    let R := (2 : ℝ)^j
    let H := |G n| * ‖v‖
    have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
    have hGpos : 1 ≤ |G n| := by
      rw [abs_of_nonneg (show 0 ≤ G n by dsimp only [G]; positivity)]
      dsimp only [G]
      linarith [abs_nonneg (G₁ n),abs_nonneg (Gₖ n)]
    have hG₁le : |G₁ n| ≤ |G n| :=
      le_trans (by dsimp only [G]; linarith [abs_nonneg (Gₖ n)]) (le_abs_self _)
    have hGₖle : |Gₖ n| ≤ |G n| :=
      le_trans (by dsimp only [G]; linarith [abs_nonneg (G₁ n)]) (le_abs_self _)
    have hFirst := hBand₁ j hj v hv
    have hGraph := hBandₖ j hj v hv
    refine ⟨J (V n v),?_,?_,?_⟩
    · change ‖out - J (V n v)‖ ≤ 1*(L n)^(-(9/10 : ℝ))*R^(3/2 : ℝ)*‖v‖
      rw [← J.symm.norm_map, map_sub, J.symm_apply_apply]
      have hHere := hEq j hj v hv
      change J.symm out = _ at hHere
      rw [hHere,one_mul]
      exact hFirst.1
    · change (S.fock c.hbar).energy.graphBound 1 (J.symm (J (V n v))) (|G n| * R*‖v‖)
      rw [J.symm_apply_apply,← hF]
      apply graphBound_mono_carry _ (by simpa only [Nat.cast_one,pow_one] using hFirst.2)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hG₁le (zero_le_one.trans hR)) (norm_nonneg _)
    · change ClockRawTimeComparison f S (L n) (b n) (y n) (grad n) (F (L n) (y n))
        (J.symm (J (V n v))) 0 (|G n| * R*‖v‖)
      rw [J.symm_apply_apply, show |G n| * R*‖v‖ = R*H by dsimp only [H]; ring]
      have hNorm : ‖V n v‖ ≤ H := by
        rw [LinearIsometryEquiv.norm_map]
        exact le_mul_of_one_le_left (norm_nonneg _) hGpos
      apply hRaw hR hj hNorm
      rw [← hF]
      apply graphBound_mono_carry _ hGraph.2
      calc
        _ ≤ |G n| * R^k*‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hGₖle (by positivity [zero_le_one.trans hR])) (norm_nonneg _)
        _ = H*R^k := by dsimp only [H]; ring

end QG.Scalar.Dynamics.Radiation
