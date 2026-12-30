import QG.Scalar.Dynamics.Einstein.Response.ResponseBroadTrack
import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreeExpansion

/-! `sp:II:dy:shares`. Keep the linear label in the domain of every ordinary weight. A step
starts with an arbitrary Schwartz addition and ends in cut coordinates after the signed
physical wait. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)

set_option autoImplicit false

def ResponseStep {c : Constants} {x : Realized c} (w : Field x) (L b : ℕ → ℝ)
    (u : ℕ → Amp) (z : Label) (T : ℝ) (v : ℕ → Amp) : Prop :=
  ∃ V, BroadComparison x L (fun n => cutWait w (L n) T
    (toEnergy c (u n) + energyData c (b n • z)) (toEnergy c (v n))) V

structure ResponseEntryJet (c : Constants) (W : Windows) (L b : ℕ → ℝ)
    (x : ℕ → Amp) (u : Amp) (v : ℕ → Amp) : Prop where
  entry : BroadEntry c L b x
  linear : Amplitude u ∧ ∀ m, Amplitude (weightAmp (labelWeight m) u)
  quadratic : MiddleInput (broadJetCost W L) v
  error : MiddleInput (fun n => (b n)^2 * ((broadJetCost W L n)^2 * |b n|))
    (fun n => x n - (b n • u + (b n)^2 • v n))

theorem ResponseEntryJet.first {c : Constants} {W : Windows} {L b : ℕ → ℝ}
    {x v : ℕ → Amp} {u : Amp} (h : ResponseEntryJet c W L b x u v)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0)) :
    MiddleInput (fun n => broadJetCost W L n * (b n)^2) (fun n => x n - b n • u) :=
  broad_jet_first (broad_jet_cost W L) (broad_jet_small hsmall) h.quadratic h.error

end QG.Scalar.Fields
