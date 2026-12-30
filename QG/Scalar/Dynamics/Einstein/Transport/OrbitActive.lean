import QG.Scalar.Dynamics.Einstein.Transport.OrbitActiveExtract
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTurnsInstalled
import QG.Scalar.Dynamics.Einstein.Transport.OrbitRegistered

/-! Registration of the active clock and the fixed positive observations
on the same cut as the two physical colour changes. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition Witness Radiation
open QG.Scalar.Integration.RegisteredNearby (NewtonRows PhysicalWord)
open QG.Scalar.Integration.RegisteredSplitting (Choice outerWord)
open Scattering.RadialRegistration (base)
open QG.Approximation QG.Scalar.Integration
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D D' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D D' shell)
    {j : ℕ → ℕ} {sign : Bool} {L : ℕ → ℝ} {x y : ℕ → Amp}


/-- Only the reached profiles enter the frequency, clock and observation tests. -/
def OrbitActiveSteps {X : Realized c} (e : Canonical.Background X) (f : Factors X)
    (T : Sectors X.H) (U : Set History) : Prop :=
  ∃ P, OrbitReach (lateShear c) S.design.windows U P ∧ OrbitTurnPrices Q P ∧
    OrbitActiveClock e f (lateShear c) T S.design.windows P ∧
    OrbitObservation e f (lateShear c) T P

set_option backward.isDefEq.respectTransparency false in
theorem registered_orbit_active {r₀ cap horizon : ℝ} (slab : RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (hReg : F.regular.map = (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)).map)
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hδ : 0 < δ) (hW : TrialOnsets S.design.windows)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (low : SoftOrbitFlight (slab.factors F p o) completedSectors S.design.windows.stage)
    (radial : OrbitConeFlight (slab.factors F p o) completedSectors S.design.windows ∧
      QG.Scalar.Integration.PowerOrderOn (slab.final F p o).F.energy (slab.factors F p o).radial univ 1 1 ∧
      QG.Scalar.Integration.PowerOrderOn (slab.final F p o).F.energy (slab.factors F p o).radial.symm univ 1 1)
    (transport : OrbitTransport (slab.background F p o) slab.S)
    {U : Set History} (hU : Canonical.GoodFamily (slab.background F p o) U)
    (active : OrbitActiveSteps Q (slab.background F p o) (slab.factors F p o) completedSectors U) :
    ExtractedOrbits (slab.background F p o) slab.S (slab.factors F p o) (lateShear c)
      completedSectors U := by
  obtain ⟨P,reach,prices,clock,observe⟩ := active
  have turns := registered_orbit_turns slab F p o Q hReg hF hPay hδ hW hSpace hFirst reach prices
  refine extracted_orbits_of_active rfl radial.2 hW low radial.1 turns reach clock observe
    transport hU ?_
  let f : Factors (base c) := { slab.factors F p o with }
  intro L hL hl
  obtain ⟨φ,hφ,y,V,hy,hZero,_,hCut⟩ :=
    orbit_initial_cut Q f (lateShear c) hReg hF hPay hδ hW hSpace hFirst hL hl
  exact ⟨φ,hφ,y,V,hy,by simpa only [xNorm_zero_eq_normAmp] using hZero 0,hCut⟩

end QG.Scalar.Dynamics.Einstein
