import QG.Scalar.Scattering.Collision.Angular.PairHard
import QG.Scalar.Scattering.PhaseSpace.ShellMarginals

/-! Convert the auxiliary stationary quartic estimate to the undated
error used by the marked scattering statements. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c} {p : Packets x}
  {f : Factors x} {w : Field x} {z : Residues p f w}

/-- The undated quartic error uses the same two trials and tree pairing
as the auxiliary stationary estimate. -/
theorem hardError_quartic_undated (m : Ends z) (i j : EndKind 2) (u v : Sector 2) (a : ℝ) :
    hardError m i j u v a none =
      ‖⟪p.trial a v, (collision x 1 - 1) (p.trial a u)⟫_ℂ / Complex.I -
        a ^ 2 * bracketTree p u v‖ := by
  simp only [hardError, transition, tested, Packets.trial, sub_apply,
    one_apply_eq_self, inner_sub_right, show (2 + 2 - 2 : ℕ) = 2 by decide,
    Complex.ofReal_pow]

variable (p : Packets x) {A : CollisionData} {strength : ℝ} {hs : 0 < strength}
  (s : ChargeSeed c A hs) (hA : A.ratio = ratio)

local notation "Y" => pairComparisonRealization p s.data hA
local notation "Q" => pairComparisonPackets p s.data hA

/-- The undated valence-four conjunct has logarithm exponent twelve for all
hard supports and supplies integrability for the auxiliary conserving measure. -/
theorem pairComparison_hardError {f : Factors Y} {w : Field Y} {z : Residues Q f w}
    (m : Ends z) {U V : Set (Shell 2)} (h : Hard U V) :
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      Integrable (contraction (treeEntry c) (symmetrize u) (symmetrize v)) ((Q).measure 2 2) ∧
      hardError m none none u v a none ≤ B * a ^ 4 * (1 + |Real.log a|) ^ (12 : ℝ) *
        normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨B, hB⟩ := pairComparison_hard_fixed p s hA h
  refine ⟨B, ?_⟩
  filter_upwards [hB] with a ha u v hu hv
  exact ⟨(hard_integrable ((Q).coarea 2 2 le_rfl le_rfl) c h hu hv).1,
    (hardError_quartic_undated m none none u v a).le.trans (ha u v hu hv)⟩

end QG.Scalar.Scattering
