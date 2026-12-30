import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListBroad
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealImpulse
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseQuadratic

/-! Exact impulse transport in the outgoing coherent frame. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private graphBound_cis from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingOrders
open private cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The phase-corrected moving impulse is the actual comoving quadratic group. -/
theorem broadImpulse_action (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {l : ℝ} (hl : 0 < l) {f a : Amp}
    (hf : Amplitude f) (ha : Amplitude a) (t : ℝ) (v : x.H.E) :
    let e := dilate l ((l*t) • f)
    let V := ((pulseLabFrame x S l a).trans (A.W S B e)).trans
      (pulseLabFrame x S l (idealImpulseExit A l a e)).symm
    cis (idealImpulseAngle A l a e) • V v =
      (responseLargeKickQuadratic A hl f).action S B ((-1/c.hbar)*t) v := by
  intro e V
  let q := dilate l (l • f)
  have hq : Amplitude q := dilate_valid hl (line_valid hf l)
  have he : e = (t : ℂ) • q := by
    change dilate l (((l*t : ℝ) : ℂ) • f) = (t : ℂ) • dilate l ((l : ℂ) • f)
    rw [Complex.ofReal_mul,mul_comm (l : ℂ),← smul_smul,dilate_smul_amp]
  have hScale : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hQuad : (idealImpulseQuadratic A hl q).action S B t v =
      (responseLargeKickQuadratic A hl f).action S B ((-1/c.hbar)*t) v := by
    simp only [idealImpulseQuadratic,responseLargeKickQuadratic,← show q = dilate l (l • f) from rfl,
      ← WickForm.action_pullback_dilation S B hl]
    change (S.scaling l).symm ((A.form (shift (((-1/c.hbar : ℝ) : ℂ) • q))).quadraticPart.action
      S B t (S.scaling l v)) = _
    rw [A.wick_quadratic_smul S B hq,mul_comm t]
  have hExact := idealImpulse_exact A S B hl ha hq t v
  dsimp only [V]
  rw [he]
  simpa only [pulseLabFrame,hScale,LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_trans,map_smul] using hExact.trans hQuad

/-- The exact outgoing labels leave a unitary residual with subpower graph
cost at all fixed orders, uniformly on both incident ball radii. -/
theorem broadImpulse_transfer (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {f : Amp} (hf : Annular f) {L b : ℕ → ℝ}
    (hsmall : SmallSignal L b) {a g : ℕ → Amp}
    (hPos : ∀ᶠ n in atTop, Amplitude (a n))
    (hg : ∀ᶠ n in atTop, g n = idealImpulseExit A (L n) (a n) (dilate (L n) ((L n*b n) • f))) :
    let U := fun n => A.W S B (dilate (L n) ((L n*b n) • f))
    let V := fun n => ((pulseLabFrame x S (L n) (a n)).trans (U n)).trans
      (pulseLabFrame x S (L n) (g n)).symm
    PulseTransport x L V ∧ BroadComparison x L V V := by
  intro U V
  let τ := -1/c.hbar
  let E := (S.fock c.hbar).energy
  have hE : x.F.energy = E := congrArg Fock.energy hF
  have hL := hsmall.1
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).abs
  have hBall (m : ℕ) (ξ : ℝ) (hξ : 0 < ξ) :
      ∀ᶠ n in atTop, ∀ {R : ℝ}, 1 ≤ R → ∀ {v : x.H.E} {D : ℝ}, ‖v‖ ≤ D →
        x.F.energy.graphBound m v (D*R^m) →
        x.F.energy.graphBound m (V n v) ((L n)^ξ*D*R^m) := by
    obtain ⟨δ,hδ,C,hC,hQuadratic⟩ := shifted_annular_quadratic_integer A S hf m (abs_nonneg τ)
    obtain ⟨I,hI,hLog⟩ := impulse_annular_log_bound hδ (2*(2*(m+2)+5)*m) (half_pos hξ)
    have hGrow := Tendsto.eventually_ge_atTop
      ((tendsto_rpow_atTop (half_pos hξ)).comp hL) (C*I)
    filter_upwards [hL.eventually_ge_atTop 1,hPos,hg,hAbs.eventually_le_const zero_lt_one,hGrow]
      with n hn ha hg ht hGrow
    intro R hR v D hD hv
    have hl := zero_lt_one.trans_le hn
    let θ := idealImpulseAngle A (L n) (a n) (dilate (L n) ((L n*b n) • f))
    have hAction : cis θ • V n v =
        (responseLargeKickQuadratic A hl f).action S B (τ*b n) v := by
      dsimp only [V,U]
      rw [hg]
      exact broadImpulse_action A S B hF hl hf.1 ha (b n) v
    have hDate : |τ*b n| ≤ |τ| := by
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht (abs_nonneg τ)
    obtain ⟨z,hz,hzN⟩ := hv
    have hzShift : Graph ((impulseShiftedEnergy E 0).power m) v z := by
      rw [impulseShiftedEnergy_graph]
      simpa only [zero_add,hE,Spectrum.power,powerSymbol] using hz
    obtain ⟨y,hy,hyN⟩ := hQuadratic hl B hDate (s := 0) le_rfl hzShift
    rw [impulseShiftedEnergy_graph] at hy
    have hy' : Graph (x.F.energy.power m) (cis θ • V n v) y := by
      rw [hAction,hE]
      simpa only [zero_add,Spectrum.power,powerSymbol] using hy
    have hLogN : C*rareReturn_annularLog δ (L n)^(2*(2*(m+2)+5)*m) ≤ (L n)^ξ := by
      calc
        _ ≤ C*(I*(L n)^(ξ/2)) := mul_le_mul_of_nonneg_left (hLog (L n) hn) (zero_le_one.trans hC)
        _ = (C*I)*(L n)^(ξ/2) := by ring
        _ ≤ (L n)^(ξ/2)*(L n)^(ξ/2) := mul_le_mul_of_nonneg_right hGrow (by positivity)
        _ = _ := by rw [← Real.rpow_add hl,add_halves]
    have hPhase : x.F.energy.graphBound m (cis θ • V n v) ((L n)^ξ*D*R^m) := by
      refine ⟨y,hy',hyN.trans ?_⟩
      calc
        _ ≤ (L n)^ξ*‖z‖ := mul_le_mul_of_nonneg_right hLogN (norm_nonneg _)
        _ ≤ (L n)^ξ*(D*R^m) := mul_le_mul_of_nonneg_left hzN (by positivity)
        _ = _ := by ring
    simpa only [smul_smul,cis_neg_mul,one_smul] using graphBound_cis (-θ) hPhase
  constructor
  · intro m _ ξ hξ
    refine ⟨m,le_rfl,?_⟩
    filter_upwards [hBall m ξ hξ] with n hBall
    intro R hR _ v D hD hv
    exact hBall hR hD hv
  · constructor
    · intro m _ ξ hξ
      refine ⟨m,le_rfl,?_⟩
      filter_upwards [hBall m ξ hξ] with n hBall
      intro R hR _ v D hD hv
      exact hBall hR hD hv
    · intro ξ _
      refine ⟨1,le_rfl,?_⟩
      filter_upwards [hL.eventually_ge_atTop 1] with n hn
      intro R hR _ v D hD _
      rw [sub_self,norm_zero]
      positivity [zero_le_one.trans hn,zero_le_one.trans hR,(norm_nonneg v).trans hD]

end QG.Scalar.Dynamics.Radiation
