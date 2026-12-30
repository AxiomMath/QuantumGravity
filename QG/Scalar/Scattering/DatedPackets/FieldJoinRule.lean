import QG.Scalar.Scattering.DatedPackets.FieldAttach
import QG.Scalar.Scattering.DatedPackets.FieldJoinCalculus

/-! Localized product rule for a single generator. Restricting both
the input and the test to the energy window permits projection before
any passage to unbounded energies. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {c : Constants} {x : Realized c}

/-- Products of independently flying labels, with the indicated count ceiling. -/
inductive FieldFlightProduct (x : Realized c) (S : Sectors x.H) :
    ℕ → (ℝ → x.H.E) → Prop
  | flight {r : ℕ} (v : x.H.E) (hv : v ∈ orderedLow S r) :
      FieldFlightProduct x S r (fun t => fieldFlight x t v)
  | join {r s : ℕ} {u v : ℝ → x.H.E}
      (hu : FieldFlightProduct x S r u) (hv : FieldFlightProduct x S s v) :
      FieldFlightProduct x S (r+s) (fun t => fieldJoin S r s (orderedPure (u t) (v t)))

theorem FieldFlightProduct.bounded {S : Sectors x.H} {r : ℕ} {u : ℝ → x.H.E}
    (h : FieldFlightProduct x S r u) : ∃ C : ℝ, ∀ t, ‖u t‖ ≤ C := by
  induction h with
  | flight v _ => exact ⟨‖v‖, fun t => fieldFlight_norm_le x t v⟩
  | @join r s u v _ _ ihu ihv =>
    obtain ⟨C,hC⟩ := ihu
    obtain ⟨D,hD⟩ := ihv
    exact ⟨4^(r+s) * (C*D), fun t => (fieldMultiply_bound _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul (hC t) (hD t) (norm_nonneg _)
        ((norm_nonneg _).trans (hC t))) (by positivity))⟩

theorem FieldFlightProduct.low {S : Sectors x.H} (hF : x.F = S.fock c.hbar)
    {r : ℕ} {u : ℝ → x.H.E} (h : FieldFlightProduct x S r u) (t : ℝ) :
    u t ∈ orderedLow S r := by
  cases h with
  | flight v hv => exact fieldFlight_low S hF t hv
  | join => exact fieldJoin_low _ _ _ _

def fieldJoinError (S : Sectors H) (R : ℕ) (A : Op H) (u v : H.E) : H.E :=
  A (fieldAttach S R v u) - fieldAttach S R v (A u) - fieldAttach S R u (A v)

/-- A bounded test can track the error vector at each date. This
formulation passes through weak operator integrals and implies norm
convergence on the projected output. -/
def FieldJoinRule (x : Realized c) (S : Sectors x.H) (D : ℝ) (A : Op x.H) : Prop :=
  let P := x.F.energy.P (Iic D)
  ∀ (r s R : ℕ), r+s+2 ≤ R → ∀ (u v z : ℝ → x.H.E),
    FieldFlightProduct x S r u → FieldFlightProduct x S s v →
    (∀ t, P (u t) = u t) → (∀ t, P (v t) = v t) →
    (∀ t, P (fieldAttach S R (v t) (u t)) = fieldAttach S R (v t) (u t)) →
    (∀ t, P (z t) = z t) → (∃ B : ℝ, ∀ t, ‖z t‖ ≤ B) →
    Tendsto (fun t => ⟪z t, fieldJoinError S R A (u t) (v t)⟫_ℂ) (cocompact ℝ) (𝓝 0)

end QG.Scalar.Scattering
