import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadImpulse
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPlacement
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphWord

/-! Broad comparison in moving frames, including both physical placements. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ → ℝ}

/-- A laboratory map has a leading comparison between the stated coherent frames. -/
def BroadTransfer (x : Realized c) (S : Sectors x.H) (L : ℕ → ℝ)
    (a g : ℕ → Amp) (U : ℕ → Unitary x.H x.H) : Prop :=
  ∃ V, BroadComparison x L (fun n => ((pulseLabFrame x S (L n) (a n)).trans (U n)).trans
    (pulseLabFrame x S (L n) (g n)).symm) V

/-- Uniform smooth weights and eventual small first weight for the moving centre. -/
def BroadCentre (c : Constants) (L : ℕ → ℝ) (a : ℕ → Amp) : Prop :=
  ∃ M : ℕ → ℝ, (∀ i, 0 ≤ M i) ∧ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∃ y, SmoothEnergy y ∧ (∀ i, xNorm i y ≤ M i) ∧ Amplitude (toAmp c y) ∧
      xNorm 1 y ≤ ε ∧ a n = L n • toAmp c y

theorem BroadTransfer.trans {a g z : ℕ → Amp} {U₁ U₂ : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h₁ : BroadTransfer x S L a g U₁)
    (h₂ : BroadTransfer x S L g z U₂) :
    BroadTransfer x S L a z (fun n => (U₁ n).trans (U₂ n)) := by
  obtain ⟨V₁,h₁⟩ := h₁
  obtain ⟨V₂,h₂⟩ := h₂
  refine ⟨fun n => (V₁ n).trans (V₂ n), (BroadComparison.trans hL h₁ h₂).congr ?_ ?_⟩
  · exact Eventually.of_forall fun n v => by
      simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply]
  · exact Eventually.of_forall fun _ _ => rfl

theorem BroadTransfer.congr {a a' g g' : ℕ → Amp} {U U' : ℕ → Unitary x.H x.H}
    (h : BroadTransfer x S L a g U) (ha : a =ᶠ[atTop] a') (hg : g =ᶠ[atTop] g')
    (hU : ∀ᶠ n in atTop, ∀ v, U n v = U' n v) : BroadTransfer x S L a' g' U' := by
  obtain ⟨V,h⟩ := h
  refine ⟨V,h.congr ?_ (Eventually.of_forall fun _ _ => rfl)⟩
  filter_upwards [ha,hg,hU] with n ha hg hU
  intro v
  simp only [LinearIsometryEquiv.trans_apply,ha,hg,hU]

private theorem broadTransport_identity (hL : Tendsto L atTop atTop) :
    BroadTransport x L (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
  intro m _ ξ hξ
  refine ⟨m,le_rfl,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  intro R hR _ v D hD hv
  obtain ⟨z,hz,hzN⟩ := hv
  refine ⟨z,hz,hzN.trans ?_⟩
  rw [mul_assoc]
  exact le_mul_of_one_le_left
    (mul_nonneg ((norm_nonneg v).trans hD) (pow_nonneg (zero_le_one.trans hR) _))
    (Real.one_le_rpow hn hξ.le)

theorem BroadTransfer.refl (S : Sectors x.H) (hL : Tendsto L atTop atTop) (a : ℕ → Amp) :
    BroadTransfer x S L a a (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
  refine ⟨fun _ => LinearIsometryEquiv.refl ℂ x.H.E,broadTransport_identity hL,?_⟩
  intro ξ _
  refine ⟨1,le_rfl,?_⟩
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  intro R hR _ v D hD _
  let J := pulseLabFrame x S (L n) (a n)
  change ‖J.symm (J v) - v‖ ≤ _
  rw [LinearIsometryEquiv.symm_apply_apply,sub_self,norm_zero]
  positivity [zero_le_one.trans hn,zero_le_one.trans hR,(norm_nonneg v).trans hD]

/-- A placement fixing a strict square cap has the identity as its leading map. -/
theorem BroadTransfer.square (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {U : Unitary x.H x.H} (hU : GraphControl x.F.energy U) {r : ℝ} (hr : 0 < r)
    (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → U v = v)
    (hL : Tendsto L atTop atTop) {a : ℕ → Amp} (ha : BroadCentre c L a) :
    BroadTransfer x S L a a (fun _ => U) := by
  obtain ⟨ε,hε,hPlacement⟩ := movingPlacement_reached_graph S hF U hU hr hFix
  obtain ⟨M,hM,ha⟩ := ha
  obtain ⟨k,hk,hPrice⟩ := hPlacement M hM 1 1
  refine ⟨fun _ => LinearIsometryEquiv.refl ℂ x.H.E,broadTransport_identity hL,?_⟩
  intro ξ hξ
  refine ⟨k,hk,?_⟩
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  filter_upwards [hL.eventually hPrice,ha ε hε,hL.eventually_ge_atTop 1]
    with n hPrice ⟨y,hy,hY,hAmp,hSmall,ha⟩ hn
  intro R hR hRange v D hD hv
  have hRange' := hRange.trans (Real.rpow_le_rpow_of_exponent_le hn
    (show (41/100 : ℝ) ≤ 9/10 by norm_num))
  obtain ⟨z,hz,hzN⟩ := (hPrice hy hY hAmp hSmall hR hRange' hD hv).1
  have hRate : (L n)^(-1 : ℝ) ≤ (L n)^(-93/100+ξ : ℝ)*R^(3/2 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith : (-1 : ℝ) ≤ -93/100+ξ)).trans
      (le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hn) _)
        (Real.one_le_rpow hR (by norm_num)))
  rw [Nat.cast_one] at hzN
  simp only [pulseLabFrame,hScale,ha,LinearIsometryEquiv.trans_apply]
  exact (powerExpansive (freeOrbit x.F c.quantum).positive (Nat.cast_nonneg 1) hz).trans
    (hzN.trans (mul_le_mul_of_nonneg_right hRate ((norm_nonneg v).trans hD)))

/-- Insert the exact moving impulse between the two placed regular maps. -/
theorem broadTransfer_kick (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) {f : Factors x} (hBounds : Canonical.FactorBounds f)
    {r : ℝ} (hr : 0 < r) (hFix : ∀ v, QG.Scalar.Integration.SquareCap x r v → pulsePrefix f v = v)
    {p : Amp} (hp : Annular p) {b : ℕ → ℝ} (hs : SmallSignal L b)
    {a d g h : ℕ → Amp} (hd : BroadCentre c L d) (hg : BroadCentre c L g)
    (hImpulse : ∀ᶠ n in atTop, g n = idealImpulseExit A (L n) (d n)
      (dilate (L n) ((L n*b n) • p)))
    (hIn : BroadTransfer x S L a d (fun _ => f.regular.symm))
    (hOut : BroadTransfer x S L g h (fun _ => f.regular)) :
    BroadTransfer x S L a h (fun n => pulsePlaced f (A.W S B (dilate (L n) ((L n*b n) • p)))) := by
  have hDValid : ∀ᶠ n in atTop, Amplitude (d n) := by
    obtain ⟨M,_,hCentre⟩ := hd
    filter_upwards [hCentre 1 one_pos] with n ⟨y,_,_,hAmp,_,he⟩
    rw [he]
    exact line_valid hAmp (L n)
  have hFixInv (v : x.H.E) (hv : QG.Scalar.Integration.SquareCap x r v) : (pulsePrefix f).symm v = v :=
    (pulsePrefix f).symm_apply_eq.mpr (hFix v hv).symm
  obtain ⟨hPrefix,hPrefixInv⟩ := pulsePrefix_graph hBounds
  have hBefore := BroadTransfer.square S hF hPrefixInv hr hFixInv hs.1 hd
  have hAfter := BroadTransfer.square S hF hPrefix hr hFix hs.1 hg
  let U (n : ℕ) := A.W S B (dilate (L n) ((L n*b n) • p))
  have hStep : BroadTransfer x S L d g U :=
    ⟨_, (broadImpulse_transfer A S B hF hp hs hDValid hImpulse).2⟩
  have hLeft := BroadTransfer.trans hs.1 hIn hBefore
  have hRight := BroadTransfer.trans hs.1 hAfter hOut
  have hFull := BroadTransfer.trans hs.1 (BroadTransfer.trans hs.1 hLeft hStep) hRight
  refine hFull.congr (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) ?_
  exact Eventually.of_forall fun n v => by
    simp only [pulsePlaced,U,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_trans]

end QG.Scalar.Dynamics.Radiation
