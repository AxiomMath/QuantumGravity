import QG.Scalar.Dynamics.Einstein.Transport.OrbitLiveTrack
import QG.Scalar.Fields.Newton.Cubic.NewtonKickSlab

/-! Select the classical bounds before the upper clock and marked
blocks. The common chart restriction then supplies the exact
directions for every choice of the kick scale and registered cut. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness QG.Approximation Fields QG.Scalar.Integration Scattering Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (outerWord)
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem exists_signed_orbit_slab (c : Constants) {r₀ cap horizon : ℝ}
    (hr₀ : 0 < r₀) (hcap : 0 < cap) (hhorizon : 0 < horizon) :
    ∃ δ ∈ Ioc 0 cap, ∃ τ ∈ Ioc 0 horizon, ∃ D : RegisteredSlab c r₀ δ τ,
      ∀ {a : ℝ} (ha : 0 < a) {P : WeightedAxes} {m : ℕ → ℕ}
        (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
        (o : OperatingData completedHilbert),
        OrbitDirections ((newtonKickSlab D ha).background F p o) D.S := by
  obtain ⟨δ,hδ,τ,hτ,good⟩ := registered_orbit_directions c
  obtain ⟨D⟩ := exists_registeredSlab c hr₀ (lt_min hcap hδ) (lt_min hhorizon hτ)
  refine ⟨_,⟨lt_min hcap hδ,min_le_left ..⟩,_,⟨lt_min hhorizon hτ,min_le_left ..⟩,D,?_⟩
  intro a ha P m F p o
  exact good (newtonKickSlab D ha) (min_le_right ..) (min_le_right ..) F p o

set_option backward.isDefEq.respectTransparency false in
theorem registered_orbit_extract {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : RegisteredSplitting.Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first d d' shell)
    (hReg : F.regular.map = (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ d)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (clock : SoftOrbitFlight (D.factors F p o) completedSectors S.design.windows.stage)
    (directions : OrbitDirections (D.background F p o) D.S)
    {U : Set History} (hU : Canonical.GoodFamily (D.background F p o) U)
    (upper : OrbitUpperSteps (D.background F p o) D.S (D.factors F p o) (lateShear c)
      completedSectors S.design.windows U) :
    ExtractedOrbits (D.background F p o) D.S (D.factors F p o) (lateShear c)
      completedSectors U := by
  let f : Factors (base c) := { D.factors F p o with }
  refine extracted_orbits_of_upper_steps (registered_orbit_stability D F p o) directions ?_
    (orbit_soft_pair Q f (lateShear c) hReg hF hPay hδ hW hSpace hFirst) clock hU upper
  intro L hL hl
  obtain ⟨φ,hφ,y,V,hy,hZero,_,hCut⟩ :=
    orbit_initial_cut Q f (lateShear c) hReg hF hPay hδ hW hSpace hFirst hL hl
  exact ⟨φ,hφ,y,V,hy,by simpa only [xNorm_zero_eq_normAmp] using hZero 0,hCut⟩

end QG.Scalar.Dynamics.Einstein
