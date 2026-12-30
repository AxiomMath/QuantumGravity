import QG.Scalar.Dynamics.Radiation.SoftModes.PowerRunKick
import QG.Scalar.Dynamics.Radiation.SoftModes.PowerRunLetters
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerWait

/-! The signed pulse beginning at a nonzero incident second variation. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private innerPulseComoving innerPulseComoving_apply
  from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealProductPulse
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open private powerTransfer_eq from QG.Scalar.Dynamics.Radiation.SoftModes.PowerRunKick

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ} {f : Factors x}
    {N : ℕ} {Q Z : Unitary x.H x.H} {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 3100000 in
/-- The four changes of representation in each impulse and the intervening
physical flight have one free comparison. The comoving graph proof still
uses the full product of actual maps. -/
theorem powerRun_transfer (P : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {w : SplittingWindows N c} {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hZ : w.Rotation P R ρ S Z)
    (hBounds : Canonical.FactorBounds f) (hPrefix : PowerPlacementFix x W (pulsePrefix f))
    (hReg : f.regular = Z.trans Q)
    (hQ : GraphControl x.F.energy Q ∧ GraphControl x.F.energy Q.symm)
    (hOuter : PowerPlacementFix x W Q)
    (R₀ : RadialProduct.Data pack collision f)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hL : Tendsto L atTop atTop) (T : ℝ) {a : Amp} (ha : Annular a)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R ρ w S B₀)
    {d : ℕ} (hd' : 64 ≤ d) (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16:ℝ)/d))
    {G : ℝ → ℝ} (hG : subpower atTop id G 0) {q : ℕ}
    {Y v : ℕ → Amp} {X : ℕ → ℕ → Amp} {θ : ℕ → ℕ → ℝ}
    (hRun : ∀ᶠ n in atTop, PulsePowerRun w S B₀ A T a (L n) (b n) (G (L n)) q d 11
      (Y n) (v n) (X n) (θ n)) :
    PowerTransfer x S L b (fun n => powerLabel (L n) (X n) 0) (fun n => powerLabel (L n) (X n) 11)
      (fun n => pulsePlacedWord f A S B T a (L n) (b n))
      (fun _ => translations x.F.charge c.hbar (-T,0)) := by
  obtain ⟨M,F,K,hM,h₁,hK,hTrack⟩ := powerRunTrack_exists hρ₀ hρ₁ hB A T ha q d hd' hG
  have hPath : ∀ᶠ n in atTop, PowerRunTrack w S B₀ M (8/(d:ℝ)) (q+d*11+1) F (L n) (b n)
      (K (L n)) (X n) (θ n) := by
    filter_upwards [hL.eventually hTrack,hb,hRun] with n h hp hRun
    exact h hp hRun
  obtain ⟨V,hV,hLetters⟩ := powerRun_letters P R hρ hρ₀ hρ₁ w hw hd A S B hF
    Z hZ hL T ha hB hd' hb hRun h₁ hK hPath
  have hδ := (powerCentre_exponent hd').1
  let g j n := powerLabel (L n) (X n) j
  have hPos (j : ℕ) (hj : j ≤ 11) : ∀ᶠ n in atTop,
      ∃ y, MovingPowerCentre c (L n) M (8/(d:ℝ)) y ∧ g j n = L n • toAmp c y :=
    hPath.mono fun _ hn => hn.positions j hj
  let rot (U : Unitary x.H x.H) (n : ℕ) := innerPulseComoving x (L n) U
  have hBack (j : ℕ) (hj : j = 0 ∨ j = 6) :
      PowerTransfer x S L b (g j) (g (j+2)) (fun _ => Z.symm) (rot Z.symm) := by
    have h₀ : PowerTransfer x S L b (g j) (g (j+1)) (fun _ => (V 1 1).symm) (rot (V 1 1).symm) := by
      rcases hj with rfl | rfl
      · exact hLetters 0 (by decide) (by decide)
      · exact hLetters 6 (by decide) (by decide)
    have h₁ : PowerTransfer x S L b (g (j+1)) (g (j+2)) (fun _ => (V 0 1).symm) (rot (V 0 1).symm) := by
      rcases hj with rfl | rfl
      · exact hLetters 1 (by decide) (by decide)
      · exact hLetters 7 (by decide) (by decide)
    rw [hV,LinearIsometryEquiv.symm_trans]
    apply powerTransfer_eq (h₀.trans hL h₁) (fun _ _ => rfl)
    intro n z
    simp only [rot,innerPulseComoving_apply,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hForward (j : ℕ) (hj : j = 3 ∨ j = 9) :
      PowerTransfer x S L b (g j) (g (j+2)) (fun _ => Z) (rot Z) := by
    have h₀ : PowerTransfer x S L b (g j) (g (j+1)) (fun _ => V 0 1) (rot (V 0 1)) := by
      rcases hj with rfl | rfl
      · exact hLetters 3 (by decide) (by decide)
      · exact hLetters 9 (by decide) (by decide)
    have h₁ : PowerTransfer x S L b (g (j+1)) (g (j+2)) (fun _ => V 1 1) (rot (V 1 1)) := by
      rcases hj with rfl | rfl
      · exact hLetters 4 (by decide) (by decide)
      · exact hLetters 10 (by decide) (by decide)
    rw [hV]
    apply powerTransfer_eq (h₀.trans hL h₁) (fun _ _ => rfl)
    intro n z
    simp only [rot,innerPulseComoving_apply,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hFirst : PowerTransfer x S L b (g 2) (g 3)
      (fun n => A.W S B ((L n*b n) • dilate (L n) a))
      (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
    apply PowerComparison.congr (hLetters 2 (by decide) (by decide))
      (Eventually.of_forall fun _ _ => rfl)
    refine Eventually.of_forall fun n u => ?_
    simp only [innerPulseLetter,innerPulseComoving_apply,mul_zero,zero_smul,
      A.W_zero,LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hLast : PowerTransfer x S L b (g 8) (g 9)
      (fun n => rareReturnOutgoingClosingLast A S B T a (L n) (b n))
      (fun _ => LinearIsometryEquiv.refl ℂ x.H.E) := by
    apply PowerComparison.congr (hLetters 8 (by decide) (by decide))
      (Eventually.of_forall fun _ _ => rfl)
    refine Eventually.of_forall fun n u => ?_
    simp only [innerPulseLetter,innerPulseComoving_apply,rareReturnOutgoingClosingLast,
      mul_zero,zero_smul,freeFlight_zero_amp,neg_zero,A.W_zero,LinearIsometryEquiv.symm_apply_apply]
    rfl
  have hFirstKick := powerTransfer_kick hF hBounds hPrefix hReg hQ hOuter hL hδ
    (hPos 0 (by decide)) (hPos 2 (by decide)) (hPos 3 (by decide)) (hPos 5 (by decide))
    (hBack 0 (Or.inl rfl)) hFirst (hForward 3 (Or.inl rfl))
  have hLastKick := powerTransfer_kick hF hBounds hPrefix hReg hQ hOuter hL hδ
    (hPos 6 (by decide)) (hPos 8 (by decide)) (hPos 9 (by decide)) (hPos 11 (by decide))
    (hBack 6 (Or.inr rfl)) hLast (hForward 9 (Or.inr rfl))
  have hWait : ∀ᶠ n in atTop, g 6 n = freeFlight T (g 5 n) := by
    filter_upwards [hL.eventually_ge_atTop 1,hRun] with n hn hRun
    exact (hRun.powerFrames hn ha).2.2.1
  have hClock := powerWait_transfer R₀ S hF hControl hLower hUpper hd₀ hRadial hRadialInv
    hOrders hL T hM hδ (hPos 5 (by decide)) hWait b
  exact (hFirstKick.trans hL hClock).trans hL hLastKick

end QG.Scalar.Dynamics.Radiation
