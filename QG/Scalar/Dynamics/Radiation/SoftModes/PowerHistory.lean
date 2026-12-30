import QG.Scalar.Dynamics.Radiation.SoftModes.PowerRunWord
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSequenceFitted
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetExit
import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeMovingPowerPrices

/-! All divergent-count fitted prices at a fixed power of the scale. -/

noncomputable section

open Filter Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Canonical Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ} {f : Factors x}
    {N : ℕ} {Q Z : Unitary x.H x.H} {pack : Packets x} {collision : CollisionData}

set_option maxHeartbeats 3100000 in
/-- At any power-small strength the entire physical history gives the
charge and moment prices for the same endpoint. The pulse jets start
at each incoming second variation, including on the cancellation leg. -/
theorem powerHistory_fitted_prices (field : Field x) (e : Canonical.Background x)
    (P : WickVertexCubeFamily N)
    (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {win : SplittingWindows N c} {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ win) (hd : 25 ≤ win.d)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hF : x.F = S.fock c.hbar)
    (hZ : win.Rotation P R ρ S Z)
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
    (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (hParticle : ∀ u, boundedEnergy x 1 u → f.particle u = u)
    {B₀ : ℕ → Op x.H} (hB : PulseContacts P R ρ win S B₀)
    (hC : PulseCoefficientLimit e win S B₀ A)
    {h : History} {r : Amp} (hh : closing c h) (hr : Canonical.ReturnWave e h r)
    (hsmall : SmallSignal L b) (hs : Tendsto (countScale L b) atTop atTop)
    (d : ℕ) (hd' : 128 ≤ d) (hb : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(16:ℝ)/d)) :
    let F := fun (_ : ℝ) (z : Amp) => (normAmp z)^2
    ∃ y, FittedEndpoint e h L b y y F ∧ FittedChargePrices field f S h L b y y F ∧
      FittedMomentPrices field f S h L b y y F := by
  intro F
  have hd₁ : 64 ≤ d := by omega
  obtain ⟨G,X,V,hG,_,hPath,hFit⟩ :=
    powerHistory_fitted P R hρ hρ₀ hρ₁ win S A B B₀ hB hC d (by omega) hh hsmall hb
  have hHistory := hPath.mono fun _ hn => hn.2.1
  have hJet := hPath.mono fun _ hn => hn.2.2.1
  have hT := powerHistory_transfer field A S B hx ha hsmall.1 (win := win) (B₀ := B₀)
    (G := G) d hd' (fun T _ hf _ _ _ _ _ _ hRun =>
      powerRun_transfer P R hρ hρ₀ hρ₁ hw hd A S B hF hZ hBounds hPrefix hReg hQ
        hOuter R₀ hControl hLower hUpper hd₀ hRadial hRadialInv hOrders hsmall.1 T
        hf hB hd₁ hb hG hRun) h hh 2 le_rfl (Y := fun _ => 0) (v := fun _ => 0) hHistory
  obtain ⟨hδ,hδmax⟩ := powerCentre_exponent hd₁
  have hb' : ∀ᶠ n in atTop, |b n| ≤ (L n)^(-(8/(d:ℝ))) :=
    ((hsmall.1.eventually_ge_atTop 1).and hb).mono fun _ hn => powerCentre_strength hn.1 hn.2
  exact ⟨_,powerHistory_prices R₀ field S hF hControl hLower hUpper hd₀ hRadial hRadialInv hOrders
    A B hx ha hParticle hsmall hr hs hδ hδmax hb' (q := 2) (d := d) hJet hT hFit⟩

end QG.Scalar.Dynamics.Radiation
