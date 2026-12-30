import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential

/-! Coefficients of the real differential in the ordered profile and cubic sandwich. -/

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

variable {l : ℝ} {f : Amp}

/-- Insert the direction in the quadratic coefficient of a single profile. -/
def broadFactorHessian (χ : ℝ → ℝ) (x : ℝ) (p : Amp) (A : ValidAmp → Amp)
    (v : ValidAmp) : Amp :=
  deriv χ x • A v + (iteratedDeriv 2 χ x / 2) • broadProductDirection p p v

def broadProfileHessian (χ ψ : ℝ → ℝ) (x z : ℝ) (p q : Amp)
    (A B : ValidAmp → Amp) (v : ValidAmp) : Amp :=
  χ x • broadFactorHessian ψ z q B v +
    (deriv χ x * deriv ψ z) • broadProductDirection p q v +
    ψ z • broadFactorHessian χ x p A v

def broadSandwichHessian (φ α : ℝ) (p q : Amp) (D K : ValidAmp → Amp)
    (v : ValidAmp) : Amp :=
  φ^2 • K v + φ • (broadProductDirection p q v + broadProductDirection q p v) +
    α • (broadProductDirection p p v + (2*φ) • D v)

/-- The same charges, centre and cubic as in the near row of the fitted symbol. -/
def broadNearHessian (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (hl : 1 ≤ l) (hf : Amplitude f) (i : ℕ) : ValidAmp → Amp :=
  let s := idealColourCutRadius w i
  let u := w.J i
  let χ := newtonColourLogFactor δ a u
  let ψ := newtonColourAffineFactor δ u
  let x := newtonProfileCentre c l (r j) (1/s) f
  let z := newtonProfileCentre c l (r j) (u^32/s) f
  let A := broadChargeDirection c l (r j) (1/s)
  let B := broadChargeDirection c l (r j) (u^32/s)
  let p := A ⟨f,hf⟩
  let q := B ⟨f,hf⟩
  broadSandwichHessian (χ x*ψ z) (newtonCubicScalar C w i l f/l^2)
    (broadProfileDirection χ ψ x z p q) ((-c.hbar/l) • newtonCubicVelocity C w i hl hf)
    (broadProfileHessian χ ψ x z p q A B)
    (fun v => broadKernelDirection C w i hl hf v.2)

variable {A B R S : Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))} {p q : Amp} {F G : ValidAmp → Amp}

theorem BroadHessianAt.add (hA : BroadHessianAt c F A) (hB : BroadHessianAt c G B) :
    BroadHessianAt c (fun v => F v + G v) (A + B) :=
  fun v hv => BroadHessian.add (c := c) v.2 (hA v hv) (hB v hv)

theorem BroadHessianAt.smul (hA : BroadHessianAt c F A) (b : ℝ) :
    BroadHessianAt c (fun v => b • F v) ((b : ℂ) • A) :=
  fun v hv => BroadHessian.smul (c := c) (hA v hv) b

theorem BroadLine.productAt (hR : BroadLine c p R) (hS : BroadLine c q S) :
    BroadHessianAt c (broadProductDirection p q) (R * S) :=
  fun v _ => hR.product hS v.2

theorem BroadHessianAt.factor (hA : BroadHessianAt c F A) (hR : BroadLine c p R)
    (χ : ℝ → ℝ) (x : ℝ) :
    BroadHessianAt c (broadFactorHessian χ x p F) (newtonProfileQuadraticCoefficient χ x A R) :=
  (hA.smul (deriv χ x)).add ((hR.productAt hR).smul (iteratedDeriv 2 χ x / 2))

theorem BroadHessianAt.profile (hA : BroadHessianAt c F A) (hB : BroadHessianAt c G B)
    (hR : BroadLine c p R) (hS : BroadLine c q S) (χ ψ : ℝ → ℝ) (x z : ℝ) :
    BroadLine c (broadProfileDirection χ ψ x z p q) (broadProfileFirst χ ψ x z R S) ∧
    BroadHessianAt c (broadProfileHessian χ ψ x z p q F G) (broadProfileSecond χ ψ x z A R B S) := by
  constructor
  · simp only [broadProfileFirst,newtonProfileConstantCoefficient,newtonProfileLinearCoefficient,
      smul_mul_smul_comm,one_mul,mul_one,← Complex.ofReal_mul]
    exact (hS.smul (χ x * deriv ψ z)).add (hR.smul (deriv χ x * ψ z))
  · simp only [broadProfileSecond,newtonProfileConstantCoefficient,newtonProfileLinearCoefficient,
      smul_mul_smul_comm,← Complex.ofReal_mul]
    simp only [smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    exact (((hB.factor hS ψ z).smul (χ x)).add
      ((hR.productAt hS).smul (deriv χ x * deriv ψ z))).add ((hA.factor hR χ x).smul (ψ z))

theorem BroadHessianAt.sandwich (hA : BroadHessianAt c F A) (hB : BroadHessianAt c G B)
    (hR : BroadLine c p R) (hS : BroadLine c q S) (φ α : ℝ) :
    BroadHessianAt c (broadSandwichHessian φ α p q F G) (newtonCubicSecond φ α R A S B) :=
  ((hB.smul (φ^2)).add (((hR.productAt hS).add (hS.productAt hR)).smul φ)).add
    (((hR.productAt hR).add (hA.smul (2*φ))).smul α)

end QG.Scalar.Dynamics.Radiation
