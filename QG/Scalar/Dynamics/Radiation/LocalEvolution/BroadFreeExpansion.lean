import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePath
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadJetRate
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
import QG.Scalar.Fields.Reconstruction.ReadingBasis

/-! Weighted linear and quadratic terms at a lower-clock entrance. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Recognition

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

variable {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {d : ℕ → ℝ} {j : ℕ → ℕ} {sign : Bool}

variable {A : Shear c} {u : Amp} {v : ℕ → Amp}

open private annular_zero from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private annularNeg from QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity
open private cancelFlight_annular from QG.Scalar.Fields.Returns.Laws.ClosingPulse
open private freeFlight_real_smul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private closingJet_flight_sub from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetCoefficient

/-- Cost of a single unprofiled quadratic velocity in a fixed label norm. -/
def broadJetCost (W : Windows) (L : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ)

theorem broad_jet_cost (W : Windows) (L : ℕ → ℝ) (n : ℕ) :
    1 ≤ broadJetCost W L n :=
  Real.one_le_rpow (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by norm_num)

theorem broad_jet_small
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n => (broadJetCost W L n)^2 * |b n|) atTop (𝓝 0) :=
  broad_jet_rate (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) hsmall

/-- Expansion on the same centre used to compare the installed operators.
The linear term is fixed. The quadratic term still depends on the scale. -/
structure BroadFreeExpansion (c : Constants) (W : Windows) (L b : ℕ → ℝ)
    (x : ℕ → Amp) (u : Amp) (v : ℕ → Amp) : Prop where
  entry : BroadEntry c L b x
  linear : Annular u
  quadratic : MiddleInput (broadJetCost W L) v
  error : MiddleInput (fun n => (b n)^2 * ((broadJetCost W L n)^2 * |b n|))
    (fun n => x n - (b n • u + (b n)^2 • v n))

theorem BroadFreeExpansion.first (h : BroadFreeExpansion c W L b x u v)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    MiddleInput (fun n => broadJetCost W L n * (b n)^2) (fun n => x n - b n • u) :=
  broad_jet_first (broad_jet_cost W L) (broad_jet_small hsmall) h.quadratic h.error

theorem BroadFreeExpansion.zero (c : Constants) (W : Windows) (L b : ℕ → ℝ) :
    BroadFreeExpansion c W L b 0 0 0 := by
  refine ⟨BroadEntry.zero c L b,annular_zero,broad_input_zero _,?_⟩
  simp only [Pi.zero_apply,smul_zero,zero_add,sub_zero]
  exact broad_input_zero _

theorem BroadFreeExpansion.flight (h : BroadFreeExpansion c W L b x u v) (T : ℝ) :
    BroadFreeExpansion c W L b (fun n => freeFlight T (x n)) (freeFlight T u)
      (fun n => freeFlight T (v n)) := by
  refine ⟨h.entry.flight T,?_,broad_input_flight h.quadratic T,?_⟩
  · simpa only [neg_neg] using annularNeg (cancelFlight_annular T h.linear)
  · simpa only [closingJet_flight_sub,freeFlight_add_amp,freeFlight_real_smul] using
      broad_input_flight h.error T

/-- Use the same positive extension of the scale as the translated impulse. -/
def broadFreeDrift (A : Shear c) (l : ℝ) (u : Amp) : Amp :=
  let hl : 0 < max 1 l := zero_lt_one.trans_le (le_max_left ..)
  responseLargeKickCenterLabel A hl u - u

end QG.Scalar.Dynamics.Radiation
