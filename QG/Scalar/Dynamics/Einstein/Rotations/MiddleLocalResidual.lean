import QG.Scalar.Dynamics.Einstein.Rotations.MiddleGenerator
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLabels

/-! `sp:II:dy:local` on arbitrary sequences of dates. Cancelling the constant and linear
terms in the translated generator leaves a bound relative to the norm price of the input
column. -/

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

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} {Z : Choice c cube 25 η j₀ W}
    (Y : NewtonRows Z visible Ec δ a)

set_option quotPrecheck false in
local notation "Ec₀" => (completedSectors.fock c.hbar).energy
set_option quotPrecheck false in
local notation "CoreE" => movingEnergyCore Ec₀
set_option quotPrecheck false in
local notation "EndE" => Module.End ℂ CoreE

variable {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}

/-- A single residual estimate can be used after the finite-count
input and its date on the leading orbit have been chosen. -/
def MiddleResidual (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (G : QG.Scalar.Laboratory.NewtonLocalGroup c) (I : Finset ℕ) (l : ℝ)
    (y : Amp) (u : CoreE) (ε : ℝ) : Prop :=
  u.1 ∈ ((base c).F.number.power 4).domain →
  ∀ (hl : 1 ≤ l) (hf : Amplitude (toAmp c y)) (B : ℕ → EndE) (Q : EndE)
    (α : ℝ) (g : Amp) (v' : completedHilbert.E),
    (∀ i, BroadLowRow C w i hl hf (B i)) →
    BroadLinearPart c (∑ i ∈ I, B i) Q α g →
    BroadColourDerivative G l Q u v' →
    let a := l • toAmp c y
    BroadColourResidual c G.generator l a g (α - (pairAmp a g).im) u.1 v' ε

theorem MiddleGenerator.residual {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {l ρ ε : ℝ} {v : CoreE} {y : Amp}
    (hGen : MiddleGenerator C w F l ρ y v ε) {z : Bool} {I : Finset ℕ}
    (hI : MiddleKeepTo w.d z ρ I) :
    MiddleResidual C w (F z) I l y v (|(-1/c.hbar:ℝ)| * (3*ε)) := by
  intro hN hl hf B Q α g v' hB hLin hd a
  obtain ⟨w,hz,hd⟩ := hd
  obtain ⟨u,w',hu,hw',hBound⟩ := hGen hN hl hf z I hI B hB
  rw [graphUnique hw' hz] at hBound
  let S := completedSectors.scaling l
  let U := (completedSectors.displacement a).trans S
  obtain ⟨A',p,hA',hp,hLine⟩ := hLin.2 v
  have hE := movingCorePower_graph (completedSectors.fock c.hbar).energy 1 v
  rw [Nat.cast_one] at hE
  refine ⟨A',_,p,U.symm u,hA',hE,hp,?_,broad_contact_drift S U hBound hd hLine rfl⟩
  change Graph (F z).generator.operator _ (U (U.symm u))
  rwa [U.apply_symm_apply]

variable {L R D b : ℕ → ℝ} {x : ℕ → Amp}

include Y in
theorem middle_residual (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z F)
    {v : ℕ → CoreE} (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hr : ∀ n, b n ≤ openingRadius W 1 (L n)) (hx : MiddleInput b x)
    (h : BroadInputs (base c) L R D (fun n => (v n).1)) :
    ∀ᶠ n in atTop, ∀ (z : Bool) (I : Finset ℕ), MiddleKept Z.window.d z (L n) I →
      MiddleResidual cube Z.window (F z) I (L n) (toEnergy c (x n)) (v n)
        (|(-1/c.hbar : ℝ)| * (3*(L n^(-3:ℝ)*D n))) := by
  obtain ⟨hy,hw,A,hA,hSmall⟩ := hx.labels (c := c) hL hb
  have hSize : ∀ᶠ n in atTop, xNorm 1 (toEnergy c (x n)) ≤ A * openingRadius W 1 (L n) :=
    hSmall.mono fun n hn => hn.trans (mul_le_mul_of_nonneg_left (hr n) hA)
  filter_upwards [middle_generator Y hF (v := v) hδ ha hL hy hw hA hSize h]
    with n hGen
  exact fun _ _ hI => MiddleGenerator.residual (ε := L n^(-3:ℝ)*D n)
    (C := cube) (w := Z.window) (ρ := L n^32) (F := F) (l := L n) (y := toEnergy c (x n)) (v := v n) hGen hI

end QG.Scalar.Dynamics.Einstein
