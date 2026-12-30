import QG.Scalar.Dynamics.Einstein.Opening.OpeningTransport
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoftApprox
import QG.Scalar.Dynamics.Einstein.Opening.OpeningSoftMean
import QG.Scalar.Dynamics.Einstein.Opening.OpeningBroadMean
import QG.Scalar.Dynamics.Einstein.Rotations.TinySelected

/-! `sp:II:relative` on the actual opening word. Only the small sequence sees the inner
colours alone. The second sequence admits a different fitted centre after the two
correcting factors. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Scattering Fields QG.Spectral QG.Approximation
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open QG.Geometry (freeEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

/-- Local comparison at the true shear, only on the small ball. -/
def OpeningInner (c : Constants) (V : Unitary completedHilbert completedHilbert)
    (win : Canonical.RadialDelay.Windows) : Prop :=
  ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label},
    Tendsto L atTop atTop → ∀ hp : ∀ k, 0 < L k, Tendsto b atTop (𝓝 0) →
    (∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      0 < b k ∧ b k ≤ openingRadius win 1 (L k)) →
    ∃ y, OpeningRotation (lateShear c) hp b u y ∧
      OpeningTransfer c V hp b u (fun k => toAmp c (y k))

/-- Only the regular image of the quadratic vacuum is needed on
the larger interval. Every sequence in this test has L b² → ∞. -/
def OpeningOuter (c : Constants) (V : Unitary completedHilbert completedHilbert)
    (win : Canonical.RadialDelay.Windows) : Prop :=
  ∀ {m : ℕ} (z : Fin m → Label) {L b : ℕ → ℝ} {u : ℕ → Label},
    Tendsto L atTop atTop → (∀ k, 0 < L k) → Tendsto b atTop (𝓝 0) →
    ∀ ρ > (0:ℝ), (∀ k, u k ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u k) = 1 ∧
      openingRadius win ρ (L k) < b k) → OpeningTurn c V win L b u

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

variable {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {P : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (o : OperatingData completedHilbert)

local notation "X₀" => D.final F p o
local notation "W" => D.field F p o

include trial in
set_option backward.isDefEq.respectTransparency false in
theorem relativeEnergy_of_opening (ha : S.blocks.a ≤ openingScaleCap c)
    (hU : U.fit = S.fit) (hf : F.radial = RadialRegistration.factor S.core rad)
    (hR : F.regular = Z.regular Q)
    (orders : QG.Scalar.Integration.RegisteredCutOrders X₀)
    (hLow : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (hTiny : TinyRange W D.s)
    (hRadial : SoftParticlePrice (D.factors F p o) completedSectors S.design.windows.stage)
    (hFix : Radiation.PowerPlacementFix (RadialRegistration.base c) S.design.windows (Q).map)
    (hCompact : ∀ (n' : ℕ) (z : Fin n' → Label) (K : Set Label), IsCompact K →
      K ⊆ Submodule.span ℝ (range z) → (∀ a ∈ K, smallData D.s a) →
      ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ a ∈ K,
        rms (X₀).D.energy (launch W a L) (L * (X₀).Q.cutoff.chart.energy a) (L * ε))
    (inner : OpeningInner c Z.inner.map S.design.windows)
    (outer : OpeningOuter c Zg S.design.windows) :
    RelativeEnergy W := by
  apply relativeEnergy_of_normalized D F p o hCompact
  intro n' z
  obtain ⟨θ,hθ,tiny⟩ := hTiny n' z
  refine ⟨fun L => L^(θ-1),tiny,?_⟩
  intro L₀ b u hL₀ hb hu ε hε
  let L := fun k => max 1 (L₀ k)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun k => le_max_right _ _) hL₀
  have hp (k : ℕ) : 0 < L k := zero_lt_one.trans_le (le_max_left _ _)
  have hSame : ∀ᶠ k in atTop, L k = L₀ k :=
    (hL₀.eventually_ge_atTop 1).mono fun _ h => max_eq_right h
  let win := S.design.windows
  let ops := RadialRegistration.operating S.core o
  have orders' : QG.Scalar.Integration.RegisteredCutOrders (D.final F p ops) :=
    ⟨orders.forward,orders.inverse,orders.joint⟩
  have low' : NewtonLowSquare (D.factors F p ops) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)) := fun v => hLow v
  let good (k : ℕ) := |rawMean (X₀).D.energy (launch W (b k • u k) (L k)) /
    (L k * (X₀).Q.cutoff.chart.energy (b k • u k)) - 1| < ε
  have broad (ρ : ℝ) (hρ : 0 < ρ) :
      ∀ᶠ k in atTop, openingRadius win ρ (L k) < b k → good k := by
    by_contra h
    have bad : ∃ᶠ k in atTop, openingRadius win ρ (L k) < b k ∧ ¬good k := by
      simpa only [not_imp] using not_eventually.mp h
    obtain ⟨φ,hφ,fail⟩ := extraction_of_frequently_atTop bad
    have hTop := hφ.tendsto_atTop
    have hTurn := outer z (u := u ∘ φ) (hL.comp hTop) (fun k => hp (φ k)) (hb.comp hTop)
      ρ hρ (fun k => ⟨(hu (φ k)).1,(hu (φ k)).2.1,(fail k).1⟩)
    have hBig := opening_broad_relative S word trial rad D F p o ha hU hf hR orders' low'
      z (L ∘ φ) (b ∘ φ) (u ∘ φ) (hL.comp hTop) (fun k => hp (φ k)) (hb.comp hTop)
      (fun k => hu (φ k)) hTurn hρ hε
    obtain ⟨k,hk⟩ := hBig.exists
    exact (fail k).2 (hk (fail k).1)
  suffices ∀ᶠ k in atTop, (L k)^(θ-1) < b k → good k by
    filter_upwards [hSame,this] with k he hk
    simpa only [good,he] using hk
  by_contra h
  have bad : ∃ᶠ k in atTop, (L k)^(θ-1) < b k ∧ ¬good k := by
    simpa only [not_imp] using not_eventually.mp h
  obtain ⟨φ,hφ,fail⟩ := extraction_of_frequently_atTop (bad.and_eventually (broad 1 one_pos))
  have hTop := hφ.tendsto_atTop
  have hSmall (k : ℕ) : b (φ k) ≤ openingRadius win 1 (L (φ k)) :=
    le_of_not_gt (fun h => (fail k).1.2 ((fail k).2 h))
  have unit (k : ℕ) := hu (φ k)
  obtain ⟨y,hRot,hTransfer⟩ := inner z (u := u ∘ φ) (hL.comp hTop) (fun k => hp (φ k))
    (hb.comp hTop) (fun k => ⟨(unit k).1,(unit k).2.1,(unit k).2.2.1,hSmall k⟩)
  obtain ⟨v,hV,hN,hApprox⟩ := hTransfer.column z (hL.comp hTop) (hb.comp hTop)
    (fun k => ⟨(unit k).1,(unit k).2.1⟩)
  have hReg : (D.factors F p o).regular = Z.inner.map.trans (Q).map := by
    change F.regular.map = _
    rw [hR]
    rfl
  have fix : Radiation.PowerPlacementFix X₀ win (Q).map := hFix
  obtain ⟨w,hw,hSoft,r,hr,near⟩ := opening_soft_approx D F p o hLow hReg fix z
    (L ∘ φ) (b ∘ φ) (u ∘ φ) (hL.comp hTop) (fun k => hp (φ k)) (hb.comp hTop)
    unit hRot hV hN hApprox
  obtain ⟨ρ,hρ,price⟩ := opening_soft_mean D F p o orders hRadial hθ.1 z
    (L ∘ φ) (b ∘ φ) (u ∘ φ) (hL.comp hTop) (fun k => hp (φ k)) (hb.comp hTop)
    unit hw hSoft hr near
  obtain ⟨k,hs,hl⟩ := ((price ε hε).and (hTop.eventually (broad ρ hρ))).exists
  exact (fail k).1.2 ((le_or_gt (b (φ k)) (openingRadius win ρ (L (φ k)))).elim
    (hs (fail k).1.1) hl)

end QG.Scalar.Dynamics.Einstein
