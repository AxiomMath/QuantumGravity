import QG.Scalar.Dynamics.Einstein.Opening.OpeningPositiveRms
import QG.Scalar.Dynamics.Einstein.Opening.OpeningPositiveTrials
import QG.Scalar.Dynamics.Einstein.Opening.OpeningZero

/-! The zero-wait RMS over every compact subset of a finite label
plane, with all directions varying together on the selected cut. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Fields Scattering QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open RegisteredSplitting RegisteredNearby RegisteredContinuation
open QG.Geometry (freeEnergy freeEnergy_eq_zero_iff)
open private labelEnergyAmplitude labelEnergyAmplitude_norm from QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

set_option backward.isDefEq.respectTransparency false in
private theorem compact_above_energy (c : Constants) {n : ℕ} (z : Fin n → Label)
    {K : Set Label} (hK : IsCompact K) (hSpan : K ⊆ Submodule.span ℝ (range z)) (δ : ℝ) :
    IsCompact (K ∩ {a | δ ≤ freeEnergy a}) := by
  let P := Submodule.span ℝ (range z)
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite _ (finite_range z)
  let i : K → P := fun a => ⟨a,hSpan a.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have he : Continuous (fun a : K => freeEnergy a) := by
    let f : P →ₗ[ℝ] RealFrameAmbient := (labelEnergyAmplitude c).comp P.subtype
    have : IsModuleTopology ℝ P := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := ↥P)
    have h : Continuous f := IsModuleTopology.continuous_of_linearMap f
    convert (h.comp hi).norm.pow 2 using 1
    funext a
    exact (labelEnergyAmplitude_norm c a).symm
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h := (isClosed_le (continuous_const (y := δ)) he).isCompact.image
    (continuous_subtype_val (p := fun a => a ∈ K))
  rw [show K ∩ {a | δ ≤ freeEnergy a} =
      Subtype.val '' {a : K | δ ≤ freeEnergy a} by
    ext a
    exact ⟨fun ha => ⟨⟨a,ha.1⟩,ha.2,rfl⟩,by rintro ⟨b,hb,rfl⟩; exact ⟨b.property,hb⟩⟩]
  exact h

/-- The same visible, local and first tails as the affine opening.
No marked orbit assumption is needed to take the compact limit. -/
theorem opening_compact_rms {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors b widths C)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell),
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)), F.radial = RadialRegistration.factor S.core bnd →
      F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert),
      let D := newtonKickSlab D₀ S.fit.region.a_pos
      let X := D.final F p o
      RegisteredCutOrders X →
      NewtonLowSquare (D.factors F p o) completedSectors
        (Barriers.threshold c (D.e.bound * D.e.small)) →
      ∀ (n' : ℕ) (z : Fin n' → Label) (K : Set Label), IsCompact K →
        K ⊆ Submodule.span ℝ (range z) → (∀ a ∈ K, smallData D.s a) →
        ∀ ε > (0:ℝ), ∀ᶠ L in atTop, ∀ a ∈ K,
          rms X.D.energy (launch (D.field F p o) a L) (L * X.Q.cutoff.chart.energy a) (L * ε) := by
  filter_upwards [opening_positive_trials c cube] with visible allStages
  filter_upwards [allStages] with j₀ allWords
  intro r₀ cap horizon D₀ A S b widths C trial η δ Z Y hδ E cost rate windows motion rotation s
  filter_upwards [allWords D₀ S trial Y hδ windows rotation s] with first allTrials
  intro d d' shell word arcs U bnd hU F hF hReg axes m p o D X orders low n' z K hK hSpan hSmall ε hε
  let ops := RadialRegistration.operating S.core o
  let R := newtonSelectedRadial S D F p o bnd hF
  have orders' : RegisteredCutOrders (D.final F p ops) :=
    ⟨orders.forward,orders.inverse,orders.joint⟩
  have low' : NewtonLowSquare (D.factors F p ops) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)) := fun v => low v
  have trials := allTrials word arcs bnd hU F hF hReg p o
  obtain ⟨r,hr,small⟩ := opening_zero_rms D F p o orders z ε hε
  have positive := opening_positive_rms D F p ops orders' low' R trials z _
    (compact_above_energy c z hK hSpan r) (fun _ ha => hSpan ha.1)
    (fun a ha => hSmall a ha.1) (by
      rintro a ha rfl
      exact hr.not_ge (ha.2.trans (freeEnergy_eq_zero_iff 0 |>.mpr rfl).le)) ε hε
  filter_upwards [small,positive] with l h₁ h₂ a ha
  rcases le_total (freeEnergy a) r with h | h
  · exact h₁ a (hSpan ha) (hSmall a ha) h
  · exact h₂ a ⟨ha,h⟩

end QG.Scalar.Dynamics.Einstein
