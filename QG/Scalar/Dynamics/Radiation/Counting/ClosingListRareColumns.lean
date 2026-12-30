import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
import QG.Scalar.Fields.Returns.Laws.RareLeading
import QG.Scalar.Fields.Returns.Closing.RareReturnColumn

/-! Dated Fock columns of the single return and the interfering rare pair. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Spectral QG.Scalar.Fields
open private free_wave from QG.Scalar.Fields.Returns.Closing.RareReturnColumn
open private momentum momentum_preserving momentum_apply from QG.Scalar.Fields.Returns.Laws.RareSingle
open private rarePairValue from QG.Scalar.Fields.Returns.Laws.RareSector

variable {c : Constants} {x : Realized c}

/-- The two leading vectors retain their actual one- and two-particle
coefficients and have no occupations in other sectors. -/
structure ClosingListRareColumns (S : Sectors x.H) (d : History) (r : Amp)
    (v u : x.H.E) : Prop where
  single : S.wave 1 v =ᵐ[volume] rareSingleSector r
  single_only : ∀ n, n ≠ 1 → S.wave n v =ᵐ[volume] 0
  pair : S.wave 2 u =ᵐ[volume] rarePairSector c d
  pair_only : ∀ n, n ≠ 2 → S.wave n u =ᵐ[volume] 0

private theorem free_single_character (c : Constants) (t : ℝ) (k : Shell 1) :
    character c.hbar (-t, 0) (freeTotal c.hbar k) = cis (-t * ‖k 0‖) := by
  unfold character cis
  congr 2
  simp only [freeTotal, Fin.sum_univ_one, Prod.smul_fst, smul_eq_mul,
    inner_zero_left, sub_zero]
  field_simp [c.quantum.ne']

private theorem free_pair_character (c : Constants) (t : ℝ) (k : Shell 2) :
    character c.hbar (-t, 0) (freeTotal c.hbar k) = cis (-t * (‖k 0‖ + ‖k 1‖)) := by
  unfold character cis
  congr 2
  simp only [freeTotal, Fin.sum_univ_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
    inner_zero_left, sub_zero]
  field_simp [c.quantum.ne']

private theorem rareSingleSector_flight (t : ℝ) (a : Amp) (k : Shell 1) (s : Spins 1) :
    rareSingleSector (freeFlight t a) k s = cis (-t * ‖k 0‖) * rareSingleSector a k s := by
  simp only [rareSingleSector, freeFlight, cis, neg_mul, Complex.ofReal_neg, mul_neg]

private theorem rarePairSector_peel (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    (k : Shell 2) (s : Spins 2) :
    let d := closingRest c T z hz u t tail
    rarePairSector c ((z, T) :: (u, t) :: tail) k s =
      cis (-duration d * (‖k 0‖ + ‖k 1‖)) * rarePairSector c (closingPulse c T z hz) k s +
        rarePairSector c d k s := by
  rcases h₀ : s 0 with ⟨i, j⟩ | a <;> rcases h₁ : s 1 with ⟨i', j'⟩ | b
  · simp [rarePairSector, rarePairValue, h₀, h₁]
  · simp only [rarePairSector, rarePairValue, h₀, h₁, ← mul_div_assoc, ← add_div]
    rw [closingList_rarePair c T z hz u t tail (k 0, k 1)]
  · simp only [rarePairSector, rarePairValue, h₀, h₁, ← mul_div_assoc, ← add_div, Prod.swap_prod_mk]
    rw [closingList_rarePair c T z hz u t tail (k 1, k 0), add_comm ‖k 0‖ ‖k 1‖]
  · simp [rarePairSector, rarePairValue, h₀, h₁]

private theorem wave_free_add_zero (S : Sectors x.H) (t : ℝ) (n : ℕ) {v u : x.H.E}
    (hF : x.F = S.fock c.hbar) (hv : S.wave n v =ᵐ[volume] 0) (hu : S.wave n u =ᵐ[volume] 0) :
    S.wave n (x.F.free t v + u) =ᵐ[volume] 0 := by
  rw [hF]
  filter_upwards [S.wave_add n ((S.fock c.hbar).free t v) u, free_wave S c.hbar t n v, hv, hu] with k hAdd hFree hLeft hRight
  simp only [hAdd, Pi.add_apply, hFree, hLeft, hRight, Pi.zero_apply, smul_zero, add_zero]

/-- The exact leading vectors from a peeled pulse travel through the
suffix time and add to the suffix columns in their own occupations. -/
theorem closingList_rareColumns_peel (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z)) (u : Label) (t : ℝ) (tail : History)
    {r r₁ r₂ : Amp} {v₁ v₂ u₁ u₂ : x.H.E}
    (h₁ : ClosingListRareColumns S (closingPulse c T z hz) r₁ v₁ u₁)
    (h₂ : ClosingListRareColumns S (closingRest c T z hz u t tail) r₂ v₂ u₂)
    (hr : r =ᵐ[volume] freeFlight (duration (closingRest c T z hz u t tail)) r₁ + r₂) :
    let d := closingRest c T z hz u t tail
    ClosingListRareColumns S ((z, T) :: (u, t) :: tail) r
      (x.F.free (duration d) v₁ + v₂) (x.F.free (duration d) u₁ + u₂) := by
  let d := closingRest c T z hz u t tail
  let D := duration d
  refine ⟨?_, fun n hn => wave_free_add_zero S D n hF (h₁.single_only n hn) (h₂.single_only n hn),
    ?_, fun n hn => wave_free_add_zero S D n hF (h₁.pair_only n hn) (h₂.pair_only n hn)⟩
  · rw [hF]
    have hR := momentum_preserving.quasiMeasurePreserving.ae_eq_comp hr
    filter_upwards [S.wave_add 1 _ v₂, free_wave S c.hbar D 1 v₁, h₁.single, h₂.single, hR]
      with k hAdd hFree hLeft hRight hAmp
    rw [hAdd, Pi.add_apply, hFree, hLeft, hRight, free_single_character c D k]
    funext s
    change cis (-D * ‖k 0‖) * rareSingleSector r₁ k s + rareSingleSector r₂ k s =
      r (k 0) (s 0)
    rw [← rareSingleSector_flight]
    change _ = r (momentum k) (s 0)
    rw [show r (momentum k) = (freeFlight D r₁ + r₂) (momentum k) from hAmp]
    rfl
  · rw [hF]
    filter_upwards [S.wave_add 2 _ u₂, free_wave S c.hbar D 2 u₁, h₁.pair, h₂.pair]
      with k hAdd hFree hLeft hRight
    rw [hAdd, Pi.add_apply, hFree, hLeft, hRight, free_pair_character c D k]
    funext s
    exact (rarePairSector_peel c T z hz u t tail k s).symm

private theorem rarePairSector_eq_zero {d : History}
    (h : ∀ l A neg, openLeg c d l A neg = 0) : rarePairSector c d = 0 := by
  have hz (z : Space3 × Space3) (i j : Axis) : rarePair c d z i j = 0 := by
    simp [rarePair, h]
  funext k s
  rcases h₀ : s 0 with ⟨i, j⟩ | a <;> rcases h₁ : s 1 with ⟨i', j'⟩ | b <;>
    simp [rarePairSector, rarePairValue, h₀, h₁, hz]

theorem closingList_rareColumns_zero (S : Sectors x.H) {d : History} {r : Amp}
    (hr : r =ᵐ[volume] 0) (hd : ∀ l A neg, openLeg c d l A neg = 0) :
    ClosingListRareColumns S d r 0 0 := by
  refine ⟨?_, fun n _ => wave_zero S n, ?_, fun n _ => wave_zero S n⟩
  · have hR := momentum_preserving.quasiMeasurePreserving.ae_eq_comp hr
    filter_upwards [wave_zero S 1, hR] with k hk hr
    rw [hk]
    funext s
    change 0 = r (momentum k) (s 0)
    rw [show r (momentum k) = 0 from hr]
    rfl
  · rw [rarePairSector_eq_zero hd]
    exact wave_zero S 2

end QG.Scalar.Dynamics.Radiation
