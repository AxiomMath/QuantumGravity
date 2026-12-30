import QG.Scalar.Scattering.DatedPackets.FieldJoinDerivation

/-! A total-count window for the slow generator's binary join rule. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open private fieldJoinError_bound from QG.Scalar.Scattering.DatedPackets.FieldJoinDerivation

set_option autoImplicit false

/-- An arbitrary bounded test may track the binary defect. The count windows
leave three places for the generator and one for the outer removal. -/
def SlowJoinRule {c : Constants} (x : Realized c) (S : Sectors x.H)
    (L : ℕ) (A : Op x.H) : Prop :=
  ∀ r s R : ℕ, r+s+3 ≤ L → r+s+4 ≤ R → ∀ u v z : ℝ → x.H.E,
    FieldFlightProduct x S r u → FieldFlightProduct x S s v →
    (∃ B : ℝ, ∀ t, ‖z t‖ ≤ B) →
    Tendsto (fun t => ⟪z t, fieldJoinError S R A (u t) (v t)⟫_ℂ) (cocompact ℝ) (𝓝 0)

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {L : ℕ} {A : Op x.H}

/-- The bounded dual can track the error itself. The two generator images
fit in the factor windows used for the multiplication. -/
theorem SlowJoinRule.norm_rule (h : SlowJoinRule x S L A) (hF : x.F = S.fock c.hbar)
    {r s R : ℕ} (hL : r+s+3 ≤ L) (hR : r+s+4 ≤ R) {u v : ℝ → x.H.E}
    (hu : FieldFlightProduct x S r u) (hv : FieldFlightProduct x S s v)
    (hAu : ∀ t, A (u t) ∈ orderedLow S r) (hAv : ∀ t, A (v t) ∈ orderedLow S s) :
    Tendsto (fun t => A (fieldMultiply S r s (u t) (v t)) -
      fieldMultiply S r s (A (u t)) (v t) - fieldMultiply S r s (u t) (A (v t)))
      (cocompact ℝ) (𝓝 0) := by
  let z (t : ℝ) := fieldJoinError S R A (u t) (v t)
  have hr : r ≤ R := by omega
  have hs : s ≤ R := by omega
  have hz (t : ℝ) :
      z t = A (fieldMultiply S r s (u t) (v t)) -
        fieldMultiply S r s (A (u t)) (v t) - fieldMultiply S r s (u t) (A (v t)) := by
    dsimp only [z, fieldJoinError]
    rw [fieldAttach_eq S (hv.low hF t) (hu.low hF t) hs hr,
      fieldJoin_comm S (hv.low hF t) (hu.low hF t),
      fieldAttach_eq S (hv.low hF t) (hAu t) hs hr,
      fieldJoin_comm S (hv.low hF t) (hAu t),
      fieldAttach_eq S (hu.low hF t) (hAv t) hr hs]
    rfl
  have ht : Tendsto (fun t => ⟪z t,z t⟫_ℂ) (cocompact ℝ) (𝓝 0) :=
    h r s R hL hR u v z hu hv (fieldJoinError_bound R hu.bounded hv.bounded)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    norm_zero, Real.sqrt_zero, hz] using ht.norm.sqrt

end QG.Scalar.Integration.RegisteredSplitting
