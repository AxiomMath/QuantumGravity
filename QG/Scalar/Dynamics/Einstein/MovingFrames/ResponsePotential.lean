import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLeading
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseKernelLinear

/-! Subtract the actual translated equations before estimating.
The installed Stone graphs identify the common unshifted term. -/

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

open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_add bound_enlarge bound_smul bound_sum)

variable {c : Constants} {N : ℕ} {W : Windows}

set_option quotPrecheck false in
local notation "Ec" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
set_option quotPrecheck false in
local notation "CoreJ" => movingEnergyCore Jc
set_option quotPrecheck false in
local notation "EndJ" => Module.End ℂ CoreJ
local notation "Auto" => Unitary completedHilbert completedHilbert


variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {I : Finset ℕ} {l t : ℝ} {G : QG.Scalar.Laboratory.NewtonLocalGroup c}

/-- The only varying term in the equation. Keep the label representative
used in the norm estimates separate from the canonical round trip. -/
def ResponsePotential (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) (l : ℝ) (y : Amp) (B : EndJ) : Prop :=
  ∃ (hl : 1 ≤ l) (f : Amp) (hf : Amplitude f) (A : EndJ),
    f =ᵐ[volume] y ∧
    Amplitude (weightAmp (softConcentrationWeight c 255) (dilate l (l • f))) ∧
    MiddleKernel C w I hl hf A ∧ B = (Complex.I * ((-1/c.hbar:ℝ) : ℂ)) • A

theorem MiddleEquation.delta {x y : ℝ → Amp} {T U : ℝ → EndJ}
    (h : MiddleEquation C w I l t G (fun s => toEnergy c (x s)) T)
    (g : MiddleEquation C w I l t G (fun s => toEnergy c (y s)) U)
    {s : ℝ} (hs : s ∈ uIcc 0 t) :
    ResponsePotential C w I l (y s - x s) (U s - T s) := by
  obtain ⟨hl,hx,R,A,hX,hR,hA,he⟩ := h s hs
  obtain ⟨_,hy,S,B,hY,hS,hB,hg⟩ := g s hs
  have hEq : S = R := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext ((completedSectors.scaling l).injective (graphUnique (hS v) (hR v)))
  have h₀ := broad_cubic_soft c hl hX hx
  have h₁ := broad_cubic_soft c hl hY hy
  refine ⟨hl,_,amplitude_sub hy hx,B-A,(toAmp_toEnergy c (y s)).sub (toAmp_toEnergy c (x s)),
    response_soft_sub h₁ h₀,hB.sub hA h₁ h₀,?_⟩
  simp only [he, hg, hEq, smul_add, smul_sub, add_sub_add_left_eq_sub]

theorem ResponsePotential.add {x y : Amp} {T U : EndJ}
    (h : ResponsePotential C w I l x T) (g : ResponsePotential C w I l y U) :
    ResponsePotential C w I l (x + y) (T + U) := by
  obtain ⟨hl,_,hx,A,hex,h₀,hA,he⟩ := h
  obtain ⟨_,_,hy,B,hey,h₁,hB,hg⟩ := g
  exact ⟨hl,_,amplitude_add hx hy,A+B,hex.add hey,response_soft_add h₀ h₁,
    hA.add hB h₀ h₁,by rw [he,hg,smul_add]⟩

end QG.Scalar.Dynamics.Einstein
