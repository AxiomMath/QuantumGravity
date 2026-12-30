import QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal

/-! Enumerate the same two real quadratures used for the paired free trace. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson
open private whitePair whitePair_total from QG.Scalar.Fields.Energy.Traces.RegularEnergyPhysicalTraceNormal

/-- Flatten the two real quadratures with false first in each pair. -/
def physicalTraceWhiteIndex : ℕ ≃ ℕ × Bool where
  toFun n := (n / 2, decide (n % 2 = 1))
  invFun a := 2 * a.1 + if a.2 then 1 else 0
  left_inv n := by
    dsimp only
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega
  right_inv := by
    rintro ⟨n, a⟩
    cases a <;> apply Prod.ext <;> simp
    omega

/-- The deterministic translated trace uses the two quadratures of the
same installed white basis as the native free trace. -/
def physicalTracePairedWhite (B : WhiteBasis) : HilbertBasis ℕ ℝ screenSpace :=
  HilbertBasis.mkOfOrthogonalEqBot
    ((normalTraceWhiteBasis B).orthonormal.comp physicalTraceWhiteIndex physicalTraceWhiteIndex.injective)
    (by
      rw [Set.range_comp, physicalTraceWhiteIndex.surjective.range_eq, Set.image_univ]
      simpa only [normalTraceWhiteBasis, HilbertBasis.coe_mkOfOrthogonalEqBot] using whitePair_total B)

theorem physicalTracePairedWhite_apply (B : WhiteBasis) (n : ℕ) :
    physicalTracePairedWhite B n = normalTraceWhiteBasis B (physicalTraceWhiteIndex n) := by
  simp [physicalTracePairedWhite]

end QG.Scalar.Fields
