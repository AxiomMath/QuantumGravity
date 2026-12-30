import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns

/-! Feed the literal differentiated Einstein Taylor list to the normalized
dyadic Wick operator and its physical dilation. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame

variable {c : Constants} {M : UpperMesh} (d : Design c M) (i : ℕ)
variable (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)

local notation "j" => d.windows.stage (scale i)
local notation "R" => 2 * bandScale j ^ 16 / c.length

/-- The manuscript truncates the selected localized stationary remainder
through degree `j^4` at the unit-frequency stage before Fock dilation. -/
def trialDyadicEinsteinTaylorTerms : List TrialRealTaylorTerm :=
  trialEinsteinTaylorTerms c S (trialStrongCoordinates R) (j ^ 4)

theorem trialDyadicEinsteinTaylorTerms_degree (p : TrialRealTaylorTerm)
    (hp : p ∈ trialDyadicEinsteinTaylorTerms d i S) : p.degree ≤ j ^ 4 := by
  unfold trialDyadicEinsteinTaylorTerms trialEinsteinTaylorTerms at hp
  obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hp
  exact Nat.le_of_lt_succ n.isLt

variable (x : Realized c) {a : ℝ} {m : ℕ} (A : Data x d.windows a m)

/-- The dyadic interaction using the actual differentiated Taylor list,
with the bounded bilinear inverse shear supplied on the strong phase. -/
def trialDyadicEinsteinTaylorWick (L : ℝ) (hL : 0 < L) : Op x.H :=
  trialDyadicTaylorWick x d A i L hL (trialDyadicEinsteinTaylorTerms d i S)

theorem trialDyadicEinsteinTaylorWick_spec (L : ℝ) (hL : 0 < L)
    (ϑ : Canonical.LogMass.Cutoff) :
    IsSelfAdjoint (trialDyadicEinsteinTaylorWick d i S x A L hL) ∧
    (∀ B : Set Space3, MeasurableSet B →
      Commute (trialDyadicEinsteinTaylorWick d i S x A L hL)
        (x.F.charge.P (Prod.snd ⁻¹' B))) ∧
    decaysOnFree x (trialDyadicEinsteinTaylorWick d i S x A L hL) :=
  trialDyadicTaylorWick_spec x d A i L hL (trialDyadicEinsteinTaylorTerms d i S) ϑ

end QG.Scalar.Scattering
