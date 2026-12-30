import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadLocalHamiltonian
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourComparison
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore

/-! The leading signed solution on the full energy core with a
finite-count entrance. Compare the solution on the free marginal
without using a number price on the incident vector. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W₀ : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W₀}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

local notation "Auto" => Unitary completedHilbert completedHilbert

variable {δ a t : ℝ} {b : Bool}

/-- The joint-domain realization of the coefficient at one signed date. -/
def BroadQuadraticLift (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) (l : ℝ) (y g : Amp) (α : ℝ) (A : EndJ) : Prop :=
  ∃ (hl : 1 ≤ l) (hf : Amplitude (toAmp c y)) (Q : EndE),
    BroadQuadratic C w δ a j b hl hf α g Q ∧
    ∀ v, (A v).1 = (Q (newtonJointToFree completedSectors c v)).1

private theorem broad_counted_core (v : CoreE)
    (hv : ∃ n, finiteCount (base c) n v.1) : v.1 ∈ CoreJ := by
  apply (broad_joint_core_iff completedSectors c v.1).mpr
  refine ⟨v.2,?_⟩
  obtain ⟨n,hn⟩ := hv
  let Q := (completedSectors.fock c.hbar).number
  change Q.P (Iic (n:ℝ)) v.1 = v.1 at hn
  have hQ : Q.nonnegative := wickVertexDyadic_number_nonnegative completedSectors c.hbar
  rw [← hn]
  exact (broadCutCore hQ n v.1).2

/-- One propagator is used at every order. The marginal cost is tested
only on the chosen segment, after this propagator has been fixed. -/
theorem broad_leading_colour (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
    ∀ {δ a t l : ℝ} {j : ℕ} {y g : ℝ → Amp} {α : ℝ → ℝ} {A : ℝ → EndJ},
      0 < l → BroadHamiltonian Jc (uIcc 0 t) A →
      (∀ s ∈ uIcc 0 t, BroadQuadraticLift cube Z.window δ a j b l (y s) (g s) (α s) (A s)) →
      ∃ V : ℝ → Auto,
        BroadLeadingColour cube Z.window δ a j b l t (F b) y g α V ∧
        ∀ (p : ℕ) (M : ℝ), (∀ s ∈ uIcc 0 t, BroadImaginary Jc Ec p (A s) M) →
          ∀ s ∈ uIcc 0 t, ∀ v z, Graph ((Ec).power p) v z →
            (Ec).graphBound p (V s v)
              ((Real.exp (|(-1/c.hbar:ℝ)| * (K p+M) * |s|)+2)*‖z‖) := by
  choose K hK hLocal using broad_local_energy hF b
  refine ⟨K,hK,?_⟩
  intro δ a t l j y g α A hl hA hLift
  let S := completedSectors
  let J := S.jointEnergy c.hbar 1
  let E := (S.fock c.hbar).energy
  let κ := -1/c.hbar
  let I := uIcc 0 t
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  obtain ⟨R,hR,hH⟩ := broad_local_hamiltonian hF b hl I
  obtain ⟨T,hT,hEq⟩ := (hH.add hA).velocity hJ κ
  obtain ⟨U,hU,_,hProp,hDiff⟩ := broad_evolution hJ hT
  refine ⟨U 0,⟨hU 0,?_⟩,?_⟩
  · intro s hs
    obtain ⟨h₁,hf,Q,hQ,hAct⟩ := hLift s hs
    refine ⟨h₁,hf,Q,hQ,?_⟩
    intro v hv
    let x : CoreJ := ⟨v.1,broad_counted_core v hv⟩
    obtain ⟨u,hu,hd⟩ := hDiff 0 s x
    let v₁ := newtonJointToFree S c u
    have hNum : u.1 ∈ ((base c).F.number.power 4).domain := by
      have hN := ((broad_joint_core_iff S c u.1).mp u.2).2
      change u.1 ∈ ((S.fock c.hbar).number.power 4).domain
      simpa only [Nat.cast_ofNat] using ((Submodule.mem_iInf _).mp hN 4)
    refine ⟨v₁,(T s u).1,hu,hNum,hd,_,hR u,?_⟩
    rw [hEq s hs,LinearMap.smul_apply,Submodule.coe_smul_of_tower,LinearMap.add_apply,
      Submodule.coe_add,hAct u,LinearIsometryEquiv.symm_apply_apply]
  · intro p M hM s hs v z hz
    have hForm : ∀ q ∈ uIcc 0 s, BroadForm J E p (T q) (|κ| * (K p+M)) := by
      intro q hq
      have hqt : q ∈ I := uIcc_subset_uIcc_left hs hq
      rw [hEq q hqt]
      exact ((hLocal p hl hR).add (hM q hqt)).form κ
    have hMarg : BroadMarginal J E := broad_joint_support S
    simpa only [sub_zero] using
      hProp E (S.energyScale c.quantum).nonnegative hMarg p 0 s _ hForm v z hz

end QG.Scalar.Dynamics.Radiation
