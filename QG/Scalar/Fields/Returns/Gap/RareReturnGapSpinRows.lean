import QG.Scalar.Fields.Returns.Gap.RareReturnGapFirstColumn

/-! Spin rows of the two-creation splitting term on the opening sectors. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson

open private PairAmplitude tensorScalarSector tensorScalarValue
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters

/-- The ordered mixed kernel used in the Wick symbol, written with the
tensor first and zero on the reverse ordering. The reverse placement is
provided by symmetrization of the two created particles. -/
private def orderedMixedRow (u : PairAmplitude) (z : Space3 × Space3) (a b : Component) : ℂ :=
  match a, b with
  | .inl (i, j), .inr _ => u z i j
  | _, _ => 0

/-- The single-to-pair Wick factor is `√2` times the symmetric projection.
For the mixed row, this gives exactly the two `1/√2` placements used by
the canonical pair sector. -/
theorem rareReturn_mixedWick_single_normalization (u : PairAmplitude)
    (k : Shell 2) (s : Spins 2) :
    (Real.sqrt 2 : ℂ) *
      ((orderedMixedRow u (k 0, k 1) (s 0) (s 1) +
        orderedMixedRow u (k 1, k 0) (s 1) (s 0)) / 2) = tensorScalarSector u k s := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by norm_num)).ne'
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have he (x : ℂ) : (Real.sqrt 2 : ℂ) * (x / 2) = x / (Real.sqrt 2 : ℂ) := by
    field_simp [hs]
    rw [h2, mul_comm]
  rcases h₀ : s 0 with ⟨i, j⟩ | a <;> rcases h₁ : s 1 with ⟨l, m⟩ | b <;>
    simp [orderedMixedRow, tensorScalarSector, tensorScalarValue, h₀, h₁, he]

/-- The signed mixed multiplier with both scalar legs outgoing and the
tensor leg incoming. Its gap is the sum of the scalar frequencies
minus the tensor frequency. -/
theorem rareReturn_tensorSplit_signed (z : Space3 × Space3) :
    let a := ‖z.1‖
    let b := ‖z.2‖
    let w := ‖z.1 + z.2‖
    let S := a + b + w
    1 - w / S + (a + b) / S = 1 + rareSplitGap z / S := by
  intro a b w S
  change 1 - w / S + (a + b) / S = 1 + (a + b - w) / S
  rw [sub_div]
  ring

/-- Permuting the mixed configuration vertex to the tensor-incoming
ordering puts the tensor screen at the input momentum. The tensor
contraction uses the first scalar daughter and the scalar creators
share the original factor of one half. This is the energy vertex prefactor before the signed free-bracket multiplier. -/
def rareReturn_tensorSplitPrefactor (c : Constants) (z : Space3 × Space3) (i j : Axis) : ℂ :=
  (c.hbar : ℂ) * rarePairPrefactor c (z.1 + z.2, -z.2) i j / 2

/-- The tensor-incoming mixed configuration prefactor on the physical
splitting plane, with the incoming tensor projected at `k+p`. -/
theorem rareReturn_tensorSplitPrefactor_formula (c : Constants) (z : Space3 × Space3)
    (i j : Axis) :
    rareReturn_tensorSplitPrefactor c z i j =
      (c.hbar : ℂ) * ((-c.kappa * Real.sqrt c.hbar *
        TTproject (z.1+z.2) (Matrix.of fun a b => z.1 a * z.1 b) i j /
        (2 ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) *
          Real.sqrt (‖z.1‖ * ‖z.2‖ * ‖z.1+z.2‖)) : ℝ) : ℂ) / 2 := by
  have h : (z.1 + z.2) + -z.2 = z.1 := by abel
  simp only [rareReturn_tensorSplitPrefactor, rarePairPrefactor, h, norm_neg]
  rw [show ‖z.1 + z.2‖ * ‖z.2‖ * ‖z.1‖ = ‖z.1‖ * ‖z.2‖ * ‖z.1 + z.2‖ by ring]

/-- The real spin selection rule of the cubic and its shear bracket. The pure tensor
monomial has zero scalar legs and the mixed monomial has two scalar legs. The free bracket
preserves each leg's spin. -/
def rareReturn_scalarSpin : Component → ℕ
  | .inl _ => 0
  | .inr _ => 1

def rareReturn_splitSpinAllowed (a b incoming : Component) : Prop :=
  rareReturn_scalarSpin a + rareReturn_scalarSpin b + rareReturn_scalarSpin incoming = 0 ∨
  rareReturn_scalarSpin a + rareReturn_scalarSpin b + rareReturn_scalarSpin incoming = 2

/-- A scalar incident leg produces one tensor and one scalar. -/
theorem rareReturn_scalarSplit_spin (a b : Component) :
    rareReturn_splitSpinAllowed a b sc ↔
      (rareReturn_scalarSpin a = 0 ∧ rareReturn_scalarSpin b = 1) ∨
      (rareReturn_scalarSpin a = 1 ∧ rareReturn_scalarSpin b = 0) := by
  rcases a with a | a <;> rcases b with b | b <;>
    norm_num [rareReturn_splitSpinAllowed, rareReturn_scalarSpin, sc]

/-- A tensor incident leg may produce two tensors or two scalars.
The statement treats the outgoing slots in their unprojected order. -/
theorem rareReturn_tensorSplit_spin (a b : Component) (i j : Axis) :
    rareReturn_splitSpinAllowed a b (tt i j) ↔
      (rareReturn_scalarSpin a = 0 ∧ rareReturn_scalarSpin b = 0) ∨
      (rareReturn_scalarSpin a = 1 ∧ rareReturn_scalarSpin b = 1) := by
  rcases a with a | a <;> rcases b with b | b <;>
    norm_num [rareReturn_splitSpinAllowed, rareReturn_scalarSpin, tt]

/-- Merging a tensor and a scalar can return only a scalar. This is
the only downward path from the first mixed opening pair. -/
theorem rareReturn_mixedMerge_spin (i j : Axis) (incoming : Component) :
    rareReturn_splitSpinAllowed (tt i j) sc incoming ↔ incoming = sc := by
  rcases incoming with a | ⟨⟩ <;>
    norm_num [rareReturn_splitSpinAllowed, rareReturn_scalarSpin, tt, sc]

end QG.Scalar.Fields
