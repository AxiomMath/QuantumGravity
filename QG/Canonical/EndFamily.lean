import QG.Canonical.Slab

/-! Uniform regularity at the spatial end of a marked family. -/

noncomputable section

namespace QG.Canonical.EndFamily
open ScalarModel

/-- Spatial decay of a field and its parameter derivative on one exterior.
The constants can depend on the profile and the spatial order. -/
structure Profile (I : Set ℝ) (R : ℝ) (k : ℕ) (u : ℝ → Function3) : Prop where
  parameter : ∀ a ∈ I, ∀ r, R < ‖r‖ → DifferentiableAt ℝ (fun b => u b r) a
  smooth : ∀ a ∈ I, ∀ r, R < ‖r‖ → ∀ n : ℕ,
    ContDiffAt ℝ n (u a) r ∧ ContDiffAt ℝ n (fun x => deriv (fun b => u b x) a) r
  decay : ∀ n : ℕ, ∃ C : ℝ, ∀ a ∈ I, ∀ r, R < ‖r‖ →
    bracket r ^ (n + k) * ‖iteratedFDeriv ℝ n (u a) r‖ ≤ C ∧
    bracket r ^ (n + k) * ‖iteratedFDeriv ℝ n (fun x => deriv (fun b => u b x) a) r‖ ≤ C

/-- The parameter derivative is taken after restriction to the varying
marked time. Every restricted exterior slice is contained in the chart. -/
structure Regular (c : Constants) (Z : ℝ → Development) (mark : ℝ → Four)
    (O : Set Four) (I : Set ℝ) (R : ℝ) : Prop where
  covers : ∀ a ∈ I, ∀ r : Space3, R < ‖r‖ → ((mark a).1, r) ∈ O
  metric : ∀ i j, Profile I R 1 (fun a r => (Z a).1 ((mark a).1, r) i j - flat4 i j)
  scalar : Profile I R 1 (fun a r => (Z a).2 ((mark a).1, r))
  momentum : ∀ i j, Profile I R 2 (fun a r => Lab.sliceMomentum c (Z a) (mark a).1 r i j)
  scalarMomentum : Profile I R 2 (fun a r => scalarPi (Z a) ((mark a).1, r))

end QG.Canonical.EndFamily
