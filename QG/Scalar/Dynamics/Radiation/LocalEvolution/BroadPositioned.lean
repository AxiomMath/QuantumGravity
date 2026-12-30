import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadGatePrice
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadPreparation
import QG.Scalar.Dynamics.Radiation.Shares.BroadActiveForward

/-! The simultaneous choice of both ordered colour comparisons. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open Einstein
local notation "Auto" => Unitary completedHilbert completedHilbert
set_option quotPrecheck false in
local notation "τ" => (-1/c.hbar:ℝ)

variable {Y : NewtonRows Z visible Ec δ a} {s : Schedule} {near : ℕ → Op completedHilbert}
    {F : Bool → NewtonLocalGroup c} {P : (ℕ → ℝ) → (ℕ → Amp) → Prop}
    {V U : Bool → Auto} {L b : ℕ → ℝ} {x : ℕ → Amp}

/-- On the two ordered installations, the preparation and price use
the very same physical cutoffs at every order. -/
def BroadPositioned (Y : NewtonRows Z visible Ec δ a) (F : Bool → NewtonLocalGroup c)
    (s : Schedule) (near : ℕ → Op completedHilbert) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop)
    (V U : Bool → Auto) : Prop :=
  BroadPreparation Y F s near P ∧
    ∀ p > (0 : ℝ), ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ) ≤ d → d ≤ l →
      (∀ i, BroadGatePrice Y s near false i l d p ∅ (F i).generator (V i)) ∧
      ∀ j, d/8 ≤ c.mass*r j → c.mass*r j ≤ 8*d →
        BroadWindowTest c W Ec l d true (broadGridWindows l) →
        ∀ i, BroadGatePrice Y s near true i l d p (broadGridWindows l)
          (broadRawGroup Y true i j).generator (U i)

open QG.Scalar.Integration.RegisteredNearby (PhysicalWord nearTest)

theorem broad_positioned (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {B : CollisionData} (S : RadialRegistration.Selection c B)
      {η δ : ℝ} {Z : Choice c C 25 η j₀ S.design.windows}
      {visible : ℕ} (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → TrialOnsets S.design.windows →
      ∀ {F : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z F →
      ∀ (s : Schedule) (P : (ℕ → ℝ) → (ℕ → Amp) → Prop), BroadDetection c S.design.windows P →
      ∃ floor : ℕ → ℝ, ∀ {space species : ℕ → ℝ} {first : ℕ}
        {shell : ℕ → Op completedHilbert} (Q : PhysicalWord S Y F s first space species shell),
        floor ≤ space →
        ∃ V U : Bool → Auto, Q.U₀.map = (V false).trans (V true) ∧
          Q.Ug.map = (U false).trans (U true) ∧
          BroadPositioned Y F s (nearTest c S.design.g space) P V U := by
  filter_upwards [broad_gate_price c C,broad_preparation c C] with j₀ gate prep
  intro B S η δ Z visible Y hδ hW F rot s P hp
  have ha := S.fit.region.a_pos
  obtain ⟨floor,hFloor⟩ := prep Z Y hδ ha hW rot S.design.g s P hp
  refine ⟨floor,?_⟩
  intro space species first shell Q hs
  obtain ⟨width,hPrep⟩ := hFloor space hs
  obtain ⟨V₀,V₁,hV,hV₀,hV₁⟩ := Q.localRows.ordered
  obtain ⟨U₀,U₁,hU,hU₀,hU₁⟩ := Q.globalRows.ordered
  let V (i : Bool) := if i then V₁ else V₀
  let U (i : Bool) := if i then U₁ else U₀
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hM : 0 < c.mass*r visible/2 := by unfold r; positivity
  refine ⟨V,U,hV,hU,hPrep,?_⟩
  intro p hp
  filter_upwards [gate Z Y hδ ha hW s Q.position width Q.forms hM p hp,
    eventually_ge_atTop (c.mass*r 0), eventually_ge_atTop (0:ℝ)] with l test hl hl₀
  intro d hd hd'
  constructor
  · intro i
    have hTest : BroadWindowTest c S.design.windows S.fit.region.carrierStart l d false ∅ := by
      simp [BroadWindowTest]
    apply test hd hd' false i 0 (by linarith only [hl,hl₀]) (by simp) hTest Q.localRows
    · cases i
      · exact hV₀
      · exact hV₁
    · intro n v hv
      rw [broad_local_reference Y rot i hv]
      exact ((F i).step n v hv).1
  · intro j hlo hhi grid i
    refine test hd hd' true i j (by linarith only [hl₀,hd',hhi]) (fun _ => ⟨hlo,hhi⟩)
      grid Q.globalRows ?_ _ (broadRawGroup Y true i j).step
    cases i
    · exact hU₀
    · exact hU₁

end QG.Scalar.Dynamics.Radiation
