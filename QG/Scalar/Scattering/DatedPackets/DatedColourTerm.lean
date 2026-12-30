import QG.Scalar.Scattering.DatedPackets.DatedColourIterate
import QG.Scalar.Scattering.DatedPackets.DatedColourTaylor

/-! Taylor coefficients at the physical time and their occupation test. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

/-- The counts accessible from n after k cubic operations. -/
def DatedDegree {H : Hilbert} (S : Sectors H) (n k : ℕ) (v : H.E) : Prop :=
  ∀ m, orderedCount S m v ≠ 0 →
    (n ≠ 0 → 0 < m) ∧ m ≤ n+k ∧ n ≤ m+k ∧ (m+k)%2 = n%2

theorem DatedDegree.low {H : Hilbert} {S : Sectors H} {n k : ℕ} {v : H.E}
    (h : DatedDegree S n k v) : v ∈ orderedLow S (n+k) :=
  fun m hm => by_contra fun hne => hm.not_ge (h m hne).2.1

/-- The physical rotation uses Stone time −1/ℏ. -/
def datedColourTerm {H : Hilbert} (c : Constants) (G : Spectrum H) (k : ℕ) (v : H.E) : H.E :=
  (((((-1 : ℝ)/c.hbar : ℝ) : ℂ)*Complex.I)^k / (k.factorial : ℂ)) •
    (datedColourApply G)^[k] v

theorem datedColourTerm_zero {H : Hilbert} (c : Constants) (G : Spectrum H) (v : H.E) :
    datedColourTerm c G 0 v = v := by
  simp [datedColourTerm]

theorem datedColourTerm_one {H : Hilbert} (c : Constants) (G : Spectrum H) (v : H.E) :
    datedColourTerm c G 1 v = (-Complex.I / (c.hbar : ℂ)) • datedColourApply G v := by
  simp only [datedColourTerm, Function.iterate_one, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
  rw [div_mul_eq_mul_div, neg_one_mul]

end QG.Scalar.Scattering
