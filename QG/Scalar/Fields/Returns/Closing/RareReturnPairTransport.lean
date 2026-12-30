import QG.Scalar.Fields.Returns.Gap.RareReturnGapColumn

/-! Exact transport of the two filtered opening kernels on the ordinary carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private tensorScalarSector tensorScalarValue from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn

/-- The mixed tensor--scalar coefficient at a single impulse, with the shear
and splitting multipliers evaluated on the same ordered momentum pair. -/
def rareReturn_openingPairKernel (c : Constants) (A G : Space3 × Space3 → ℝ)
    (f : Amp) (z : Space3 × Space3) (i j : Axis) : ℂ :=
  let l := z.1 + z.2
  let a := ‖z.1‖ + ‖z.2‖
  let s := ((a + ‖l‖ : ℝ) : ℂ)
  let δ := ((a - ‖l‖ : ℝ) : ℂ)
  rarePairPrefactor c z i j *
    ((A z : ℂ) * ((f l sc + conj (f (-l) sc)) / s) +
      (G z : ℂ) * ((1 / δ - 1 / s) * f l sc))

def rareReturn_openingPairSector (c : Constants) (A G : Space3 × Space3 → ℝ)
    (f : Amp) : Sector 2 :=
  tensorScalarSector (rareReturn_openingPairKernel c A G f)

private theorem freeFlight_cis (T : ℝ) (f : Amp) (l : Space3) (i : Component) :
    freeFlight T f l i = cis (-T * ‖l‖) * f l i := by
  simp only [freeFlight, cis, neg_mul, Complex.ofReal_neg, mul_neg]

private theorem conj_cis_neg (t : ℝ) : conj (cis (-t)) = cis t := by
  unfold cis
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_mul_neg]

/-- The creation-annihilation gap term receives only the positive open leg,
while the shear term receives both open legs with their own signs. -/
theorem rareReturn_openingPairKernel_close (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (A G : Space3 × Space3 → ℝ)
    (k : Space3 × Space3) (i j : Axis) :
    cis (-T * (‖k.1‖ + ‖k.2‖)) * rareReturn_openingPairKernel c A G
        (amplitude c.hbar z) k i j +
      rareReturn_openingPairKernel c A G (-freeFlight T (amplitude c.hbar z)) k i j =
      filteredRarePair c (closingPulse c T z hz) A G k i j := by
  simp only [rareReturn_openingPairKernel, filteredRarePair,
    closingPulse_openLeg_positive, closingPulse_openLeg_negative,
    Pi.neg_apply, freeFlight_cis, norm_neg, map_neg, map_mul, div_eq_mul_inv]
  rw [show conj (cis (-T * ‖k.1 + k.2‖)) = cis (T * ‖k.1 + k.2‖) by
    rw [neg_mul, conj_cis_neg]]
  ring

private theorem pair_character (c : Constants) (T : ℝ) (k : Shell 2) :
    character c.hbar (-T, 0) (freeTotal c.hbar k) = cis (-T * (‖k 0‖ + ‖k 1‖)) := by
  unfold character cis
  congr 2
  simp only [freeTotal, Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
    inner_zero_left, sub_zero]
  field_simp [c.quantum.ne']

/-- The seeded carriers of the two opening kernels give exactly the
canonical filtered pair after signed free transport. The statement uses
Lebesgue measure and includes vanishing of every other occupation sector. -/
theorem rareReturn_openingPairSector_close {H : Hilbert} (S : Sectors H)
    (c : Constants) (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (A G : Space3 × Space3 → ℝ) {p₁ p₂ : H.E}
    (h₁ : S.wave 2 p₁ =ᵐ[volume] rareReturn_openingPairSector c A G (amplitude c.hbar z))
    (h₂ : S.wave 2 p₂ =ᵐ[volume]
      rareReturn_openingPairSector c A G (-freeFlight T (amplitude c.hbar z)))
    (h₁₀ : ∀ n, n ≠ 2 → S.wave n p₁ =ᵐ[volume] 0)
    (h₂₀ : ∀ n, n ≠ 2 → S.wave n p₂ =ᵐ[volume] 0) :
    let q := (S.fock c.hbar).free T p₁ + p₂
    (S.wave 2 q =ᵐ[volume] filteredRarePairSector c (closingPulse c T z hz) A G) ∧
      ∀ n, n ≠ 2 → S.wave n q =ᵐ[volume] 0 := by
  constructor
  · filter_upwards [S.wave_add 2 ((S.fock c.hbar).free T p₁) p₂,
      free_wave S c.hbar T 2 p₁, h₁, h₂] with k hAdd hFree hLeft hRight
    rw [hAdd, Pi.add_apply, hFree, hLeft, hRight, pair_character]
    funext s
    change cis (-T * (‖k 0‖ + ‖k 1‖)) *
        tensorScalarValue (rareReturn_openingPairKernel c A G (amplitude c.hbar z))
          (k 0, k 1) (s 0) (s 1) +
        tensorScalarValue (rareReturn_openingPairKernel c A G (-freeFlight T (amplitude c.hbar z)))
          (k 0, k 1) (s 0) (s 1) =
        tensorScalarValue (filteredRarePair c (closingPulse c T z hz) A G)
          (k 0, k 1) (s 0) (s 1)
    rcases s 0 with ⟨i, j⟩ | a <;> rcases s 1 with ⟨m, n⟩ | b
    · simp [tensorScalarValue]
    · simp only [tensorScalarValue, ← mul_div_assoc, ← add_div]
      rw [rareReturn_openingPairKernel_close c T z hz A G (k 0, k 1) i j]
    · simp only [tensorScalarValue, Prod.swap_prod_mk, ← mul_div_assoc, ← add_div]
      rw [add_comm ‖k 0‖ ‖k 1‖,
        rareReturn_openingPairKernel_close c T z hz A G (k 1, k 0) m n]
    · simp [tensorScalarValue]
  · intro n hn
    filter_upwards [S.wave_add n ((S.fock c.hbar).free T p₁) p₂,
      free_wave S c.hbar T n p₁, h₁₀ n hn, h₂₀ n hn] with k hAdd hFree hLeft hRight
    simp only [hAdd, hFree, hLeft, hRight, Pi.add_apply, Pi.zero_apply, smul_zero, add_zero]

end QG.Scalar.Fields
