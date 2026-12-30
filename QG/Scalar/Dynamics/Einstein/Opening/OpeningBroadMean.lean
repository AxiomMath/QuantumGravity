import QG.Scalar.Dynamics.Einstein.Opening.OpeningWord
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLaunch
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPulsePair
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFloor
import QG.Scalar.Dynamics.Einstein.Opening.OpeningLow

/-! `sp:II:relative`. Transfer the two physical roundings at the normalized scale to the
divided mean on the original registered field. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Scattering Fields QG.Spectral QG.Approximation
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open QG.Geometry (freeEnergy einsteinChart)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

/-- Only the regular column up to the global colour pair, with
a fixed order-sixteen graph. The tolerance in the fitted centre
is chosen before the sequence index. -/
def OpeningTurn (c : Constants) (V : Unitary completedHilbert completedHilbert)
    (win : Canonical.RadialDelay.Windows) (L b : ℕ → ℝ) (u : ℕ → Label) : Prop :=
  ∀ ρ > (0:ℝ), ∀ τ > (0:ℝ), ∃ A : ℕ → ℝ, subpower atTop L A 0 ∧
    ∀ᶠ k in atTop, openingRadius win ρ (L k) < b k →
      ∃ g : Amp, Amplitude g ∧ (∀ j, Amplitude (weightAmp (labelWeight j) g)) ∧
        normAmp (weightAmp (labelWeight 17) g) ≤ A k ∧
        xNorm 2 (toEnergy c g) ≤ τ ∧
        normAmp (toEnergy c g - energyData c (b k • u k)) ≤ τ*b k ∧
        ∃ v : completedHilbert.E,
          (completedSectors.fock c.hbar).energy.graphBound 16 v ((L k)^(1/8:ℝ)) ∧
          ‖turnLaunch c V (L k) (b k • u k) -
            completedSectors.scaling (L k) (completedSectors.displacement (L k • g) v)‖ ≤
            (L k)^(-4/5:ℝ)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D₀ D₁ : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first D₀ D₁ shell)
    {q : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors q ℓ C)
    (rad : PhysicalRadialBounds S.low U)

set_option quotPrecheck false in
local notation "Zg" => (Z.regular (word.U₀.inverse.trans word.Ug)).map
local notation "Q" => outerWord word.U₀ word.Ug word.Sa word.Ss word.R
set_option quotPrecheck false in
local notation "E₀" => (completedSectors.fock c.hbar).energy

variable {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

local notation "ops" => RadialRegistration.operating S.core o
local notation "X₀" => D.final F p ops
local notation "W" => D.field F p ops
local notation "bg" => D.background F p ops

include trial in
set_option backward.isDefEq.respectTransparency false in
/-- The clipped centre costs at most the temporal error, even at a
null chart momentum. There is no gradient comparison on this interval. -/
theorem opening_broad_relative (ha : S.blocks.a ≤ openingScaleCap c)
    (hU : U.fit = S.fit) (hf : F.radial = RadialRegistration.factor S.core rad)
    (hR : F.regular = Z.regular Q)
    (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare (D.factors F p ops) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    {n' : ℕ} (z : Fin n' → Label) (L b : ℕ → ℝ) (u : ℕ → Label)
    (hL : Tendsto L atTop atTop) (hp : ∀ k, 0 < L k) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ smallData D.s (b k • u k))
    (hTurn : OpeningTurn c Zg S.design.windows L b u)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, openingRadius S.design.windows ρ (L k) < b k →
      |rawMean (X₀).D.energy (launch W (b k • u k) (L k)) /
        (L k * (X₀).Q.cutoff.chart.energy (b k • u k)) - 1| < ε := by
  let R := newtonSelectedRadial S D F p o rad hf
  obtain ⟨τ,hτ,read⟩ := opening_word_graph S word trial rad F hf o ha hU z
    (show 0 < ε/8 by positivity)
  obtain ⟨B,hB,turn⟩ := hTurn ρ hρ τ hτ
  have tests := opening_launch_tests D F p ops orders hLow R z L b u hL hp hb hu
  have hM := mul_nonneg (zero_le_one.trans (bg).positive.2.2.2.1) (bg).positive.1.le
  have hr (a : Label) (l : ℝ) :
      newtonParticleEntry (D.factors F p ops) (lateShear c) completedSectors whiteBasis
        l a completedSectors.vac = turnLaunch c (Z.regular Q).map l a := by
    change turnLaunch c F.regular.map l a = _
    rw [hR]
  filter_upwards [hL.eventually read,tests,turn,opening_floor_prices S.design.windows hρ hL hB,
    hb.eventually_lt_const hτ,hL.eventually (opening_pulsed_pair R hM hε)]
    with k graph launchTests change prices hSmall pair hAbove
  obtain ⟨hFloor,hUnitFloor,hWeight⟩ := prices hAbove
  obtain ⟨g,hg,hw,h₁₇,hSize,hNear,v,hv,hClose⟩ := change hAbove
  obtain ⟨hSpan,hOne,hPos,hs⟩ := hu k
  obtain ⟨d,w,y,hd,hw',hy,hyN⟩ := graph _ hSpan hOne hPos hSmall.le hUnitFloor hg hw
    ((mul_le_mul_of_nonneg_left h₁₇ (by positivity)).trans hWeight) hSize hNear hv hClose
  let a := b k • u k
  let e := (X₀).Q.cutoff.chart.energy a
  have hBase : (b k)^2/2 ≤ e := by
    have h := opening_energy_floor D F p ops hs
    rwa [QG.Geometry.freeEnergy_smul,hOne,mul_one] at h
  have hUpper : |e| ≤ (bg).bound * (bg).radius := by
    have hBall := (D.entrance _ hs).2.2.1
    have h := energy_bound_in_ball bg hBall
    rwa [(bg).agrees _ hs hBall] at h
  have hScalar : |d-e| ≤ ε*e/4 :=
    hd.trans (by linarith only [mul_le_mul_of_nonneg_left hBase hε.le])
  have hNorm : ‖launch W a (L k)‖ = 1 :=
    (LinearIsometryEquiv.norm_map _ _).trans (vacuum_norm X₀)
  have hrNorm := ((newtonParticleEntry (D.factors F p ops) (lateShear c) completedSectors
    whiteBasis (L k) a).norm_map _).trans completedSectors.vac_norm
  obtain ⟨hG,hFace,t,ht,htN⟩ := launchTests
  refine pair hUpper (hFloor.trans hBase) ((X₀).Q.cutoff.chart.positive a hs).1 hScalar hNorm
    hrNorm hG hFace ht htN (v := w) (y := y) ?_ hy hyN
  rw [hr]
  exact hw'

end QG.Scalar.Dynamics.Einstein
