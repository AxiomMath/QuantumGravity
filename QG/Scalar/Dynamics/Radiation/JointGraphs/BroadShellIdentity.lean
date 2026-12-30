import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellJoint

/-! Apply the actual ordered scalar and velocity to the two realizations
of each contact, then identify the joint lift on one retained set. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} {C : WickVertexCubeFamily N} {w : SplittingWindows N c}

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


set_option maxRecDepth 4096

variable {δ a l : ℝ} {j i : ℕ} {b : Bool} {y f : Amp} {hl : 1 ≤ l}

theorem BroadNearJoint.parts {Y : EndJ} (hy : SmoothEnergy y) {hf : Amplitude (toAmp c y)}
    (h : BroadNearJoint C w δ a j i hl hf Y) :
    ∃ T Q, BroadTaylorRow C w i δ a (r j) hl hf T ∧
      BroadLinearPart c T Q (-(l^2 * broadNearScalar C w δ a j l (toAmp c y) i / c.hbar))
        (broadNearDirection C w δ a j hl hf i) ∧ BroadRestriction c Y Q := by
  let s := idealColourCutRadius w i
  let u := w.J i
  let f := toAmp c y
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x := newtonProfileCentre c l (r j) (1/s) f
  let z := newtonProfileCentre c l (r j) (u^32/s) f
  let α := newtonCubicScalar C w i l f / l^2
  obtain ⟨A,R,B,S,V,W,hR,hS,hV,hW,rfl⟩ := h
  obtain ⟨V',W',hVW⟩ := broad_contractions C w i hl hy hf
  obtain ⟨P⟩ := broad_insertion c hl (r j) (1/s) hy hf
  obtain ⟨U⟩ := broad_insertion c hl (r j) (u^32/s) hy hf
  have hW' := hW.restrict hVW
  obtain ⟨G,hG,hV',hWact⟩ := hVW
  obtain ⟨hA',hR'⟩ := hR.restrict P
  obtain ⟨hB',hS'⟩ := hS.restrict U
  have hLift := BroadRestriction.second χ ψ x z α (-c.hbar/l) hA' hR' hB' hS'
    (hV.restrict hG hV') hW'
  have hD := broad_first_direction c hl hR.line.amplitude hS.line.amplitude hV.amplitude
    P.stone U.stone hG P.linear U.linear V' P.linear_graph U.linear_graph hV' χ ψ x z α
  refine ⟨_,_,⟨V',W',⟨G,hG,hV',hWact⟩,P,U,rfl⟩,?_,hLift⟩
  exact broad_linear_part (c := c) (L := l) (α := broadNearScalar C w δ a j l f i)
      hD.1 hD.2

theorem BroadKernel.parts {Y : EndJ} (hy : SmoothEnergy y) {hf : Amplitude (toAmp c y)}
    (h : BroadKernel C w i hl hf Y) :
    ∃ T Q, BroadLowRow C w i hl hf T ∧
      BroadLinearPart c T Q (-(l^2*(newtonCubicScalar C w i l (toAmp c y)/l^2)/c.hbar))
        (newtonCubicVelocity C w i hl hf) ∧ BroadRestriction c Y Q := by
  obtain ⟨V,W,hVW⟩ := broad_contractions C w i hl hy hf
  refine ⟨_,W,⟨V,W,hVW,rfl⟩,?_,h.restrict hVW⟩
  obtain ⟨G,hG,hV,_⟩ := hVW
  obtain ⟨_,_,hv⟩ := broad_velocity_weight C w
  refine broad_linear_part (W := newtonCubicLine c l V) (hv hl i 0 hf).1
    (fun v => ⟨G,(V v).1,hG,hV v,?_⟩)
  have hl' := zero_lt_one.trans_le hl
  simp only [newtonCubicLine,LinearMap.smul_apply,Submodule.coe_smul_of_tower,Complex.coe_smul,
    smul_smul,mul_div_cancel₀ _ hl'.ne']

/-- The pair of actual finite sums on the joint core for the same
physical masks used to compute the scalar and the velocity. -/
def BroadJointSum (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) (hl : 1 ≤ l) (hf : Amplitude f) (Y : EndJ) : Prop :=
  ∃ I : Finset ℕ, (∀ i, i ∈ I ↔ newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ l^32) ∧
    let K := I.filter fun i => r (w.d+i) < l^(102/100:ℝ)
    let M := K.filter fun i => l^(98/100:ℝ) ≤ r (w.d+i)
    let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
    ∃ T Q : ℕ → EndJ,
      (∀ i ∈ M, BroadNearJoint C w δ a j i hl hf (T i)) ∧
      (∀ i ∈ N', BroadKernel C w i hl hf (Q i)) ∧
      Y = (∑ i ∈ M, T i) + ∑ i ∈ N', Q i

theorem BroadJointSum.lift {Y : EndJ} {g : Amp} {α : ℝ}
    (hy : SmoothEnergy y) {hf : Amplitude (toAmp c y)}
    (h : BroadJointSum C w δ a j b hl hf Y)
    (hs : BroadSymbol C w δ a j b hl hf α g) :
    BroadQuadraticLift C w δ a j b l y g α Y := by
  obtain ⟨I,hI,T,Q,hT,hQ,rfl⟩ := h
  obtain ⟨J,hJ,hα,hg⟩ := hs
  have he : J = I := Finset.ext fun i => (hJ i).trans (hI i).symm
  subst J
  let K := I.filter fun i => r (w.d+i) < l^(102/100:ℝ)
  let M := K.filter fun i => l^(98/100:ℝ) ≤ r (w.d+i)
  let N' := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
  choose! P V hP hV h₁ using fun i hi => (hT i hi).parts hy
  choose! U W hU hW h₂ using fun i hi => (hQ i hi).parts hy
  have hLin := (BroadLinearPart.sum M hV).add (BroadLinearPart.sum N' hW)
  have hRes := (BroadRestriction.sum M h₁).add (BroadRestriction.sum N' h₂)
  rw [hα,hg]
  exact ⟨hl,hf,_,⟨⟨I,hI,rfl,rfl⟩,_,⟨I,hI,P,U,hP,hU,rfl⟩,hLin⟩,hRes⟩

end QG.Scalar.Dynamics.Radiation
