import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcPrices
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseInsertion

/-! Subtract the three installed equations at the moving base and
the two nearby strengths. All three use identical retained shells. -/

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


open QG.Scalar.Integration.RegisteredSplitting (Scheduled)

variable {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {j₀ : ℕ}
    {s : ResponseScale} {b u : ℕ → ℝ} {I : ℕ → Finset ℕ} {x : ℕ → ℝ → Amp}
    {f : ℕ → ℝ → ℝ → Amp} {t : ℝ} {G : QG.Scalar.Laboratory.NewtonLocalGroup c}
    {T U V : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}

theorem ResponseArc.insertions (h : ResponseArc C w W I s.L x f)
    (hw : Scheduled W j₀ w)
    (hI : ∀ n, ∀ i ∈ I n, r (w.d+i) ≤ s.L n^(W.stage (s.L n)))
    (ht : t ∈ Icc (-1:ℝ) 1)
    (hu : ∀ᶠ n in atTop, 0 ≤ u n ∧
      |b n| + |u n| < responseWidth (responseRoot W (s.L n)))
    (hT : ∀ᶠ n in atTop, MiddleEquation C w (I n) (s.L n) t G
      (fun a => toEnergy c (f n (b n) a)) (T n))
    (hU : ∀ᶠ n in atTop, MiddleEquation C w (I n) (s.L n) t G
      (fun a => toEnergy c (f n (b n + u n) a)) (U n))
    (hV : ∀ᶠ n in atTop, MiddleEquation C w (I n) (s.L n) t G
      (fun a => toEnergy c (f n (b n + -u n) a)) (V n)) :
    ResponseInsertion Ec Jc s t (u*s.R) (U-T) ∧
    ResponseInsertion Ec Jc s t (u*s.R) (V-T) ∧
    ResponseInsertion Ec Jc s t ((u*s.R)*(u*s.R)) ((U-T)+(V-T)) := by
  let d := fun n r a => f n (b n + r) a - f n (b n) a
  have hp := hu.mono fun _ hn => hn.1
  have hy (m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε) :=
    h.delta_prices hw s.large ht hu hm hε
  have hPlus : ∀ᶠ n in atTop, ∀ a ∈ uIcc 0 t,
      ResponsePotential C w (I n) (s.L n) (d n (u n) a) ((U-T) n a) :=
    (hT.and hU).mono fun _ hn _ ha => hn.1.delta hn.2 ha
  have hMinus : ∀ᶠ n in atTop, ∀ a ∈ uIcc 0 t,
      ResponsePotential C w (I n) (s.L n) (d n (-u n) a) ((V-T) n a) :=
    (hT.and hV).mono fun _ hn _ ha => hn.1.delta hn.2 ha
  refine ⟨response_insertion W hI hPlus hp (fun m hm ε hε =>
    (hy m hm ε hε).mono fun _ hn a ha => (hn a ha).1),
    response_insertion W hI hMinus hp (fun m hm ε hε =>
      (hy m hm ε hε).mono fun _ hn a ha => (hn a ha).2.1),?_⟩
  have hBoth : ∀ᶠ n in atTop, ∀ a ∈ uIcc 0 t,
      ResponsePotential C w (I n) (s.L n) (d n (u n) a + d n (-u n) a)
        (((U-T)+(V-T)) n a) :=
    (hPlus.and hMinus).mono fun _ hn a ha => (hn.1 a ha).add (hn.2 a ha)
  have hP : ∀ᶠ n in atTop, 0 ≤ (u*u) n := .of_forall fun _ => mul_self_nonneg _
  have hSum : ResponseInsertion Ec Jc s t ((u*u)*s.R) ((U-T)+(V-T)) :=
    response_insertion W hI hBoth hP (fun m hm ε hε =>
      (hy m hm ε hε).mono fun _ hn a ha => (hn a ha).2.2)
  intro q hq a v hv
  apply (hSum hq (v := v) hv).mono
  filter_upwards [s.range,hv.1] with n hn hA
  simp only [Pi.mul_apply]
  apply mul_le_mul_of_nonneg_right _ hA
  calc
    _ ≤ u n * u n * s.R n * s.R n :=
      le_mul_of_one_le_right (mul_nonneg (mul_self_nonneg _) (zero_le_one.trans hn.1)) hn.1
    _ = _ := by ring

end QG.Scalar.Dynamics.Einstein
