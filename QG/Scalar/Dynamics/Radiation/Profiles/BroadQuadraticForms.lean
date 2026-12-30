import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadSumForm

/-! Realize one time-dependent quadratic Hamiltonian on the joint core.
Both families of paired forms are o(log L) at every fixed positive order. -/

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

open private broad_sum_log from QG.Scalar.Dynamics.Radiation.JointGraphs.BroadSumForm

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {j₀ : ℕ} {W : Windows} {δ a t : ℝ} {b : Bool}
    {L : ℕ → ℝ} {j : ℕ → ℕ} {y g : ℕ → ℝ → Amp} {α : ℕ → ℝ → ℝ}

/-- Use exactly the same realization for the energy and joint comparisons.
The coefficient is chosen before the order, graph, loss and date. -/
theorem broad_quadratic_forms (hw : QG.Scalar.Integration.RegisteredSplitting.Scheduled W j₀ w)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (W.stage l) ≤ l)
    (hL : Tendsto L atTop atTop) (hδ : 0 < δ) (ha : 0 < a)
    (hc : ∀ᶠ n in atTop, BroadColourCentre C w δ a (j n) b (L n) t (y n) (g n) (α n))
    (hD : BroadExtra c L t y) :
    ∃ A : ℕ → ℝ → EndJ,
      (∀ᶠ n in atTop, BroadHamiltonian Jc (uIcc 0 t) (A n) ∧
        ∀ s ∈ uIcc 0 t, BroadQuadraticLift C w δ a (j n) b (L n) (y n s) (g n s)
          (α n s) (A n s)) ∧
      ∀ E : Spectrum completedHilbert, E = Jc ∨ E = Ec →
        ∀ p : ℕ, 1 ≤ p → ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
          BroadImaginary Jc E p (A n s) (ε * Real.log (L n)) := by
  have hy := hc.mono fun n h => fun s hs => And.intro (h.symbol s hs).1 (h.regular s)
  obtain ⟨B,hB,hPrice⟩ := broad_shell_bounds hw hL hPay hy hD
  let active (n : ℕ) := 1 ≤ L n ∧ BroadColourCentre C w δ a (j n) b (L n) t
    (y n) (g n) (α n)
  have hLate : ∀ᶠ n in atTop, active n := (hL.eventually_ge_atTop 1).and hc
  choose! A hA hSum using fun n (hn : active n) =>
    broad_joint_family C w hδ ha (j n) b hn.1 hn.2
  refine ⟨A,?_,?_⟩
  · filter_upwards [hLate,hPrice] with n hn hP
    have h := hSum n hn
    refine ⟨⟨fun s hs => (h s hs).2.2,(hA n hn).1,(hA n hn).2,?_⟩,fun s hs =>
      (h s hs).2.1⟩
    intro p hp
    obtain ⟨K,hK,hForm⟩ := broad_joint_sum_form C w hδ ha (.inl rfl) p hp
    have hPos := zero_le_one.trans (hP 0 left_mem_uIcc p).one
    exact ⟨K*B p n^131,by positivity,fun s hs =>
      hForm (hn.2.symbol s hs).1 (hP s hs p) (h s hs).1⟩
  · intro E hE p hp ε hε
    obtain ⟨K,hK,hForm⟩ := broad_joint_sum_form C w hδ ha hE p hp
    filter_upwards [hLate,hPrice,broad_sum_log hL (hB p) hK hε] with n hn hP hRate
    intro s hs
    exact (hForm (hn.2.symbol s hs).1 (hP s hs p) (hSum n hn s hs).1).mono hRate

end QG.Scalar.Dynamics.Radiation
