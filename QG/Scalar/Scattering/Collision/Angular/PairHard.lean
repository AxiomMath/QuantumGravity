import QG.Scalar.Scattering.Collision.Angular.PairHardPacket
import QG.Scalar.Scattering.Collision.Angular.PairHardCharge
import QG.Scalar.Scattering.PairComparison.PairComparisonData
import QG.Scalar.Scattering.PairComparison.PairGraphSmall

/-! The hard stationary quartic estimate for the constructed auxiliary spectrum. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {c : Constants} {x : Realized c}

/-- The hard stationary comparison uses the actual auxiliary spectrum
for every ordered pair of packets on conserving compact hard supports. -/
theorem pairComparison_hard_of_charge_fixed (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {U V : Set (Shell 2)} (h : Hard U V) :
    let y := pairComparisonRealization p A hA
    let q := pairComparisonPackets p A hA
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖⟪q.trial a v, (collision y 1 - 1) (q.trial a u)⟫_ℂ / Complex.I -
        a^2 * bracketTree q u v‖ ≤ B * a^4 * (1 + |Real.log a|) ^ (12 : ℝ) *
        normSector (cartesian c u) * normSector (cartesian c v) := by
  dsimp only
  let q := pairComparisonPackets p A hA
  have g := pairComparisonRealization_generator p A hA
  obtain ⟨B, hB, hlift⟩ := pair_lifted_hard q A hcharge h
  have hsmall := exists_pairGenerator_small_graph_bound g hA
  apply pair_stationary_hard_of_lifted_fixed g hsmall h (B := B)
  filter_upwards [hlift] with a ha u v hu hv
  refine (ha u v hu hv).trans ?_
  have hlog : 1 ≤ 1+|Real.log a| := le_add_of_nonneg_right (abs_nonneg _)
  have hpow := pow_le_pow_right₀ hlog (show (2 : ℕ) ≤ 12 by decide)
  gcongr <;> exact Real.sqrt_nonneg _

theorem pairComparison_hard_of_charge (p : Packets x) (A : CollisionData) (hA : A.ratio = ratio)
    (hcharge : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ B * y * (1 + |Real.log y|))
    {U V : Set (Shell 2)} (h : Hard U V) :
    let y := pairComparisonRealization p A hA
    let q := pairComparisonPackets p A hA
    ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖⟪q.trial a v, (collision y 1 - 1) (q.trial a u)⟫_ℂ / Complex.I -
        a^2 * bracketTree q u v‖ ≤ B * a^4 * (1 + |Real.log a|)^b *
        normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨B, hB⟩ := pairComparison_hard_of_charge_fixed p A hA hcharge h
  exact ⟨B, 12, hB⟩

/-- The canonical solved trial charge supplies the hard comparison clause
with the original mark and the actual auxiliary Stone generator. -/
theorem pairComparison_hard_fixed (p : Packets x) {A : CollisionData} {strength : ℝ}
    {hs : 0 < strength} (s : ChargeSeed c A hs) (hA : A.ratio = ratio)
    {U V : Set (Shell 2)} (h : Hard U V) :
    let y := pairComparisonRealization p s.data hA
    let q := pairComparisonPackets p s.data hA
    ∃ B : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖⟪q.trial a v, (collision y 1 - 1) (q.trial a u)⟫_ℂ / Complex.I -
        a^2 * bracketTree q u v‖ ≤ B * a^4 * (1 + |Real.log a|) ^ (12 : ℝ) *
        normSector (cartesian c u) * normSector (cartesian c v) :=
  pairComparison_hard_of_charge_fixed p s.data hA
    (orderedCharge_ratio_log c (withSpectralStrength A hs) s.trial s.equation) h

theorem pairComparison_hard (p : Packets x) {A : CollisionData} {strength : ℝ}
    {hs : 0 < strength} (s : ChargeSeed c A hs) (hA : A.ratio = ratio)
    {U V : Set (Shell 2)} (h : Hard U V) :
    let y := pairComparisonRealization p s.data hA
    let q := pairComparisonPackets p s.data hA
    ∃ B b : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported U u → supported V v →
      ‖⟪q.trial a v, (collision y 1 - 1) (q.trial a u)⟫_ℂ / Complex.I -
        a^2 * bracketTree q u v‖ ≤ B * a^4 * (1 + |Real.log a|)^b *
        normSector (cartesian c u) * normSector (cartesian c v) :=
  pairComparison_hard_of_charge p s.data hA
    (orderedCharge_ratio_log c (withSpectralStrength A hs) s.trial s.equation) h

end QG.Scalar.Scattering
