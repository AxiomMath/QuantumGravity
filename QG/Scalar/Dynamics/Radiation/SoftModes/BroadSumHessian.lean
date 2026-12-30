import QG.Scalar.Dynamics.Radiation.SoftModes.BroadKernelHessian
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadKernelDirection
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadNearDifferential
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointFamily

/-! Translation of the finite comoving quadratic on the screened joint core. -/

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


open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Einstein (JointColumn)
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {j₀ visible : ℕ} {η E₀ δ a : ℝ} {W : Windows}
    {Z : Choice c C 25 η j₀ W} {L : ℕ → ℝ} {i j : ℕ → ℕ} {y : ℕ → Amp}

variable {l t : ℝ} {p : Amp} {b : Bool}

theorem BroadCharge.hessianAt {B d : ℝ} {A R : EndJ} (h : BroadCharge c l B d p A R) :
    BroadHessianAt c (broadChargeDirection c l B d) A :=
  fun x hx => h.hessian x.2 hx

theorem BroadKernel.hessianAt {i : ℕ} {hl : 1 ≤ l} {hf : Amplitude (toAmp c p)}
    {Q : EndJ} (hQ : BroadKernel C w i hl hf Q) (hp : SmoothEnergy p) :
    BroadHessianAt c (fun x => broadKernelDirection C w i hl hf x.2) Q := by
  obtain ⟨_,_,hd⟩ := broad_kernel_direction_bound C w
  exact fun x hx => hQ.hessian hp x.2 hx (hd hl i hf x.2).2.1

theorem BroadNearJoint.hessianAt {i j : ℕ} {hl : 1 ≤ l} {hf : Amplitude (toAmp c p)}
    {Y : EndJ} (hY : BroadNearJoint C w δ a j i hl hf Y) (hp : SmoothEnergy p) :
    BroadHessianAt c (broadNearHessian C w δ a j hl hf i) Y := by
  let s := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x := newtonProfileCentre c l (r j) (1/s) (toAmp c p)
  let z := newtonProfileCentre c l (r j) (u^32/s) (toAmp c p)
  obtain ⟨A,R,B,S,T,Q,hA,hB,hT,hQ,rfl⟩ := hY
  obtain ⟨hFirst,hSecond⟩ := hA.hessianAt.profile hB.hessianAt hA.line hB.line χ ψ x z
  exact hSecond.sandwich (hQ.hessianAt hp) hFirst (hT.smul (-c.hbar/l))
    (χ x*ψ z) (newtonCubicScalar C w i l (toAmp c p)/l^2)

/-- The shell set is fixed over the entire signed interval. -/
def broadSumHessian (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (I : Finset ℕ) (hl : 1 ≤ l) {f : Amp} (hf : Amplitude f)
    (x : ValidAmp) : Amp :=
  let M := (I.filter fun i => r (w.d+i) < l^(102/100:ℝ)).filter
    fun i => l^(98/100:ℝ) ≤ r (w.d+i)
  let P := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
  (∑ i ∈ M, broadNearHessian C w δ a j hl hf i x) +
    ∑ i ∈ P, broadKernelDirection C w i hl hf x.2

theorem BroadJointSum.hessianAt {j : ℕ} {hl : 1 ≤ l} {hf : Amplitude (toAmp c p)}
    {Y : EndJ} (hY : BroadJointSum C w δ a j b hl hf Y) (hp : SmoothEnergy p)
    {I : Finset ℕ} (hI : ∀ i, i ∈ I ↔ newtonRawKeep w.d b j i ∧ r (w.d+i) ≤ l^32) :
    BroadHessianAt c (broadSumHessian C w δ a j I hl hf) Y := by
  obtain ⟨J,hJ,T,Q,hT,hQ,rfl⟩ := hY
  have he : I = J := Finset.ext fun i => (hI i).trans (hJ i).symm
  subst J
  intro x hx
  exact BroadHessian.add (c := c) x.2
    (BroadHessian.sum x.2 _ (fun i hi => (hT i hi).hessianAt hp x hx))
    (BroadHessian.sum x.2 _ (fun i hi => (hQ i hi).hessianAt hp x hx))

theorem broad_kernel_differential (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hl : 1 ≤ l) (i : ℕ) {I : Set ℝ} {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hc : ContinuousOn (fun s => ampLp (f s)) I) :
    BroadDifferential I (fun s x => broadKernelDirection C w i hl (hf s) x.2) := by
  obtain ⟨_,_,hd⟩ := broad_kernel_direction_bound C w
  refine ⟨?_,fun s _ x z => broad_kernel_direction_symmetry C w i hl (hf s) x.2 z.2⟩
  intro x hx
  obtain ⟨hr,hw⟩ := broad_kernel_direction_continuous C w hl i hf
    (x := fun s => (x s).1) (fun s => (x s).2) hc hx
  exact ⟨fun s _ => (hd hl i (hf s) (x s).2).1,
    fun s _ => (hd hl i (hf s) (x s).2).2.1,hr,hw⟩

theorem broad_sum_differential (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (hδ : 0 < δ) (ha : 0 < a) (j : ℕ) (I : Finset ℕ) (hl : 1 ≤ l)
    {S : Set ℝ} {f : ℝ → Amp} (hf : ∀ s, Amplitude (f s))
    (hc : ContinuousOn (fun s => ampLp (f s)) S) :
    BroadDifferential S (fun s => broadSumHessian C w δ a j I hl (hf s)) := by
  let M := (I.filter fun i => r (w.d+i) < l^(102/100:ℝ)).filter
    fun i => l^(98/100:ℝ) ≤ r (w.d+i)
  let P := I.filter fun i => l^(102/100:ℝ) ≤ r (w.d+i)
  have hK (i : ℕ) := broad_kernel_differential C w hl i hf hc
  exact (BroadDifferential.sum M (R := fun i s => broadNearHessian C w δ a j hl (hf s) i)
    (fun i _ => broad_near_differential C w hδ ha j i hl hf hc (hK i))).add
    (BroadDifferential.sum P (R := fun i s x => broadKernelDirection C w i hl (hf s) x.2)
      (fun i _ => hK i))

theorem BroadQuadraticLift.jointSum (hδ : 0 < δ) (ha : 0 < a) {j : ℕ}
    {p g : ℝ → Amp} {α : ℝ → ℝ} (hc : BroadColourCentre C w δ a j b l t p g α)
    (hl : 1 ≤ l) {s : ℝ} (hs : s ∈ uIcc 0 t) {Y : EndJ}
    (hY : BroadQuadraticLift C w δ a j b l (p s) (g s) (α s) Y) :
    BroadJointSum C w δ a j b hl (hc.regular s) Y := by
  obtain ⟨A,_,hA⟩ := broad_joint_family C w hδ ha j b hl hc
  obtain ⟨hSum,⟨_,_,Q,hQ,hR⟩,_⟩ := hA s hs
  obtain ⟨_,_,Q',hQ',hR'⟩ := hY
  obtain ⟨_,_,rfl⟩ := hQ.unique hQ'
  have he : Y = A s := LinearMap.ext fun v => Subtype.ext ((hR' v).trans (hR v).symm)
  exact he.symm ▸ hSum

end QG.Scalar.Dynamics.Radiation
