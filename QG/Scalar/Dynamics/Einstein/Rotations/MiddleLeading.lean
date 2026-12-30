import QG.Scalar.Dynamics.Einstein.Rotations.MiddleHamiltonian
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleCentre
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleParts
import QG.Scalar.Dynamics.Radiation.Profiles.BroadLeading

/-! The leading propagator on the shrinking opening path. Its scalar
phase, the first Stone line and the quadratic in its equation come
from the same finite sum of unrestricted contacts. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {c : Constants} {N j₀ : ℕ} {η : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ

local notation "Auto" => Unitary completedHilbert completedHilbert

open private broad_counted_core from QG.Scalar.Dynamics.Radiation.Profiles.BroadLeading

def MiddleLeading (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) (l t : ℝ) (G : QG.Scalar.Laboratory.NewtonLocalGroup c)
    (y : ℝ → Amp) (V : ℝ → Auto) (θ : ℝ → ℝ) : Prop :=
  ∃ (hl : 1 ≤ l) (hf : ∀ s, Amplitude (toAmp c (y s))),
    let α := fun s => ∑ i ∈ I, -(l^2 * (newtonCubicScalar C w i l (toAmp c (y s))/l^2) / c.hbar)
    let g := fun s => middleSpeed C w I hl (hf s)
    MiddleCentre C w I hl y hf t ∧ BroadColourPhase c l t y g α θ ∧
    (∀ x, V 0 x = x) ∧ ∀ s ∈ uIcc 0 t,
      ∃ (B : ℕ → EndE) (Q : EndE), (∀ i, BroadLowRow C w i hl (hf s) (B i)) ∧
        BroadLinearPart c (∑ i ∈ I, B i) Q (α s) (g s) ∧
        ∀ v : CoreE, (∃ k, finiteCount (base c) k v.1) →
          ∃ (u : CoreE) (v' : completedHilbert.E), V s v.1 = u.1 ∧
            u.1 ∈ ((base c).F.number.power 4).domain ∧
            HasDerivAt (fun q => V q v.1) v' s ∧ BroadColourDerivative G l Q u v'

/-- The identity, cocycle and strong joint-core equation for the same
two-date unitary. The coefficient is extended at the two endpoints. -/
structure ResponseEvolution {H : Hilbert} (J : Spectrum H)
    (T : ℝ → Module.End ℂ (movingEnergyCore J)) (U : ℝ → ℝ → Unitary H H) : Prop where
  identity : ∀ r v, U r r v = v
  compose : ∀ r s t v, U s t (U r s v) = U r t v
  derivative : ∀ r t (v : movingEnergyCore J), ∃ w : movingEnergyCore J,
    U r t v.1 = w.1 ∧ HasDerivAt (fun s => U r s v.1) (T t w).1 t

/-- Only the middle quadratic depends on the displaced trajectory.
The local operator is identified by its installed Stone graph. -/
def MiddleEquation (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) (l t : ℝ) (G : QG.Scalar.Laboratory.NewtonLocalGroup c)
    (y : ℝ → Amp) (T : ℝ → EndJ) : Prop :=
  ∀ s ∈ uIcc 0 t, ∃ (hl : 1 ≤ l) (hf : Amplitude (toAmp c (y s))) (R A : EndJ),
    SmoothEnergy (y s) ∧ BroadLocalOperator G l R ∧ MiddleKernel C w I hl hf A ∧
    T s = (Complex.I * ((-1/c.hbar:ℝ) : ℂ)) • (R + A)

/-- The unitaries and phase are chosen before the graph order.
The bound for the free marginal has no dilation loss. -/
theorem middle_two_date (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
    ∀ {l t : ℝ} {I : Finset ℕ} {y : ℝ → Amp}
      {hl : 1 ≤ l} {hf : ∀ s, Amplitude (toAmp c (y s))},
      MiddleCentre cube Z.window I hl y hf t →
      ∃ (A : ℝ → EndJ) (T : ℝ → EndJ) (V : ℝ → ℝ → Auto) (θ : ℝ → ℝ),
        (∀ s ∈ uIcc 0 t, MiddleKernel cube Z.window I hl (hf s) (A s)) ∧
        MiddleLeading cube Z.window I l t (F b) y (V 0) θ ∧
        ResponseEvolution Jc T V ∧ MiddleEquation cube Z.window I l t (F b) y T ∧
        ∀ p : ℕ, (∀ s ∈ uIcc 0 t, BroadImaginary Jc Ec₀ p (A s) 1) →
          ∀ r ∈ uIcc 0 t, ∀ s ∈ uIcc 0 t, ∀ v z, Graph ((Ec₀).power p) v z →
            (Ec₀).graphBound p (V r s v)
              ((Real.exp (|(-1/c.hbar:ℝ)| * (K p+1) * |t|)+2)*‖z‖) := by
  choose K hK hLocal using broad_local_energy hF b
  refine ⟨K,hK,?_⟩
  intro l t I y hl hf hc
  let S := completedSectors
  let J := S.jointEnergy c.hbar 1
  let E := (S.fock c.hbar).energy
  let κ := -1/c.hbar
  have hJ : J.nonnegative := S.joint_nonnegative c.quantum zero_le_one
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨A,hA,hAct⟩ := middle_hamiltonian cube Z.window I hl hc.smooth hf hc.continuous
  obtain ⟨R,hR,hH⟩ := broad_local_hamiltonian hF b hl₀ (uIcc 0 t)
  obtain ⟨T,hT,hEq⟩ := (hH.add hA).velocity hJ κ
  obtain ⟨U,hU,hComp,hProp,hDiff⟩ := broad_evolution hJ hT
  obtain ⟨θ,hθ⟩ := hc.phase
  refine ⟨A,T,U,θ,hAct,⟨hl,hf,hc,hθ,hU 0,?_⟩,⟨hU,hComp,hDiff⟩,?_,?_⟩
  · intro s hs
    obtain ⟨B,Q,hB,hLine,hQ⟩ := middle_parts cube Z.window I hl (hc.smooth s) (hf s)
    refine ⟨B,Q,hB,hLine,?_⟩
    intro v hv
    let x : CoreJ := ⟨v.1,broad_counted_core v hv⟩
    obtain ⟨u,hu,hd⟩ := hDiff 0 s x
    let v₁ := newtonJointToFree S c u
    have hNum : u.1 ∈ ((base c).F.number.power 4).domain := by
      have hN := ((broad_joint_core_iff S c u.1).mp u.2).2
      change u.1 ∈ ((S.fock c.hbar).number.power 4).domain
      simpa only [Nat.cast_ofNat] using ((Submodule.mem_iInf _).mp hN 4)
    have hAction : (A s u).1 = (Q v₁).1 := (hAct s hs u).trans (hQ u).symm
    refine ⟨v₁,(T s u).1,hu,hNum,hd,_,hR u,?_⟩
    rw [hEq s hs,LinearMap.smul_apply,Submodule.coe_smul_of_tower,LinearMap.add_apply,
      Submodule.coe_add,hAction,LinearIsometryEquiv.symm_apply_apply]
  · exact fun s hs => ⟨hl,hf s,R,A s,hc.smooth s,hR,hAct s hs,hEq s hs⟩
  · intro p hM r hr s hs v z hz
    have hSub := uIcc_subset_uIcc hr hs
    have hForm : ∀ q ∈ uIcc r s, BroadForm J E p (T q) (|κ| * (K p+1)) := by
      intro q hq
      have hqt := hSub hq
      rw [hEq q hqt]
      exact ((hLocal p hl₀ hR).add (hM q hqt)).form κ
    have hMarg : BroadMarginal J E := broad_joint_support S
    obtain ⟨a,ha,hBound⟩ :=
      hProp E (S.energyScale c.quantum).nonnegative hMarg p r s _ hForm v z hz
    refine ⟨a,ha,hBound.trans ?_⟩
    have hPos := hK p
    have hst : |s-r| ≤ |t| := by
      simpa only [sub_zero] using abs_sub_le_of_uIcc_subset_uIcc hSub
    gcongr

/-- The unitaries and phase are chosen before the graph order.
The bound for the free marginal has no dilation loss. -/
theorem middle_leading (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F) (b : Bool) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
    ∀ {l t : ℝ} {I : Finset ℕ} {y : ℝ → Amp}
      {hl : 1 ≤ l} {hf : ∀ s, Amplitude (toAmp c (y s))},
      MiddleCentre cube Z.window I hl y hf t →
      ∃ (A : ℝ → EndJ) (V : ℝ → Auto) (θ : ℝ → ℝ),
        (∀ s ∈ uIcc 0 t, MiddleKernel cube Z.window I hl (hf s) (A s)) ∧
        MiddleLeading cube Z.window I l t (F b) y V θ ∧
        ∀ p : ℕ, (∀ s ∈ uIcc 0 t, BroadImaginary Jc Ec₀ p (A s) 1) →
          ∀ s ∈ uIcc 0 t, ∀ v z, Graph ((Ec₀).power p) v z →
            (Ec₀).graphBound p (V s v)
              ((Real.exp (|(-1/c.hbar:ℝ)| * (K p+1) * |t|)+2)*‖z‖) := by
  obtain ⟨K,hK,solve⟩ := middle_two_date hF b
  refine ⟨K,hK,?_⟩
  intro l t I y hl hf hc
  obtain ⟨A,_,V,θ,hA,hV,_,_,hBound⟩ := solve hc
  exact ⟨A,V 0,θ,hA,hV,fun p hp => hBound p hp 0 left_mem_uIcc⟩

end QG.Scalar.Dynamics.Einstein
