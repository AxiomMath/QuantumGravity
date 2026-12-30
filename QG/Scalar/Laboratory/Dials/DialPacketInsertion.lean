import QG.Scalar.Laboratory.Dials.DialPacketAllocation

/-! Physical insertion of one dial mode into a single coherent sector. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition

variable {c : Constants} {x : Realized c}

private def dialInsertLeg {n : ℕ} (e f : Amp) (j : Fin (n+1)) (i : Fin (n+1)) : Amp :=
  if i = j then e else f

/-- Unnormalized insertion on the ordinary coherent coefficient of a single
occupation, with the same normalized wave conventions as `excite`. -/
def dialInsertSector (e f : Amp) (n : ℕ) : Sector (n+1) :=
  (Real.sqrt (n+1).factorial : ℂ)⁻¹ •
    ∑ j : Fin (n+1), productSector (dialInsertLeg e f j)

private theorem dialInsertLeg_valid {n : ℕ} {e f : Amp} (he : Amplitude e) (hf : Amplitude f)
    (j i : Fin (n+1)) : Amplitude (dialInsertLeg e f j i) := by
  unfold dialInsertLeg
  split_ifs
  · exact he
  · exact hf

theorem dialInsertSector_valid {e f : Amp} (he : Amplitude e) (hf : Amplitude f) (n : ℕ) :
    SymmetricSector (dialInsertSector e f n) := by
  let d := (Real.sqrt (n+1).factorial : ℂ)⁻¹
  let q := fun j : Fin (n+1) => productSector (dialInsertLeg e f j)
  have hScreen : ∀ᵐ k : Shell (n+1) ∂volume, ∀ j a i,
      Screen (k i) (fun b => q j k (Function.update a i b)) :=
    ae_all_iff.mpr (fun j => product_screen (dialInsertLeg_valid he hf j))
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have h (j : Fin (n+1)) := product_mem (dialInsertLeg_valid he hf j) a
    simpa only [dialInsertSector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using
      (memLp_finsetSum' _ fun j _ => h j).const_mul d
  · intro σ
    apply Eventually.of_forall
    intro k a
    simp only [dialInsertSector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    change d * ∑ j, q j (k ∘ σ) (a ∘ σ) = d * ∑ j, q j k a
    congr 1
    have h (j : Fin (n+1)) : q j (k ∘ σ) (a ∘ σ) = q (σ j) k a := by
      change (∏ i, dialInsertLeg e f j i (k (σ i)) (a (σ i))) =
        ∏ i, dialInsertLeg e f (σ j) i (k i) (a i)
      rw [← Equiv.prod_comp σ (fun i => dialInsertLeg e f (σ j) i (k i) (a i))]
      simp [dialInsertLeg, σ.injective.eq_iff]
    simp_rw [h]
    exact Equiv.sum_comp σ (fun j => q j k a)
  · filter_upwards [hScreen] with k hk a i
    let Q (j : Fin (n+1)) : Fibre := fun b => q j k (Function.update a i b)
    have hSum (s : Finset (Fin (n+1))) : Screen (k i) (∑ j ∈ s, Q j) := by
      induction s using Finset.induction_on with
      | empty => simpa using screen_zero (k i)
      | insert j s hj hs => rw [Finset.sum_insert hj]; exact screen_add (hk j a i) hs
    convert screen_smul d (hSum Finset.univ) using 1
    funext b
    simp only [dialInsertSector, Pi.smul_apply, Finset.sum_apply, d, q, Q]

theorem dialInsertSector_formula (e f : Amp) (n : ℕ) (k : Shell (n+1)) (a : Spins (n+1)) :
    dialInsertSector e f n k a = (Real.sqrt (n+1 : ℝ) : ℂ)⁻¹ *
      ∑ i : Fin (n+1), e (k i) (a i) *
        exponentialSector f n (k ∘ i.succAbove) (a ∘ i.succAbove) := by
  have hProd (i : Fin (n+1)) :
      productSector (dialInsertLeg e f i) k a =
        e (k i) (a i) * ∏ j : Fin n, f (k (i.succAbove j)) (a (i.succAbove j)) := by
    unfold productSector
    rw [Fin.prod_univ_succAbove _ i]
    simp [dialInsertLeg, Fin.succAbove_ne]
  have hFactor :
      (Real.sqrt (n+1).factorial : ℂ) =
        (Real.sqrt (n+1 : ℝ) : ℂ) * (Real.sqrt n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  simp only [dialInsertSector, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hProd,
    hFactor, mul_inv, exponentialSector, Function.comp_apply, div_eq_mul_inv]
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  ring

/-- Pairing the inserted sector with a coherent test removes the inserted
one-body mode and keeps the lower coherent sector pairing. -/
theorem dialInsertSector_pair {e f g : Amp} (he : Amplitude e) (hf : Amplitude f)
    (hg : Amplitude g) (n : ℕ) :
    sectorInner (exponentialSector g (n+1)) (dialInsertSector e f n) =
      pairAmp g e * sectorInner (exponentialSector g n) (exponentialSector f n) := by
  let q := fun j : Fin (n+1) => productSector (dialInsertLeg e f j)
  have hSum : sectorInner (productSector (fun _ : Fin (n+1) => g)) (∑ j, q j) =
      ∑ j, sectorInner (productSector (fun _ : Fin (n+1) => g)) (q j) := by
    unfold sectorInner
    simp only [Finset.sum_apply, Finset.mul_sum]
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      exact Eventually.of_forall fun k => Finset.sum_comm
    · intro j _
      exact sector_integrable (product_mem (fun _ => hg))
        (product_mem (dialInsertLeg_valid he hf j))
  have hTerm (j : Fin (n+1)) :
      sectorInner (productSector (fun _ : Fin (n+1) => g)) (q j) =
        pairAmp g e * pairAmp g f ^ n := by
    dsimp only [q]
    rw [product_inner, Fin.prod_univ_succAbove _ j]
    simp [dialInsertLeg, Fin.succAbove_ne]
  rw [exponential_factor, dialInsertSector, sector_smul_left, sector_smul_right]
  change conj (Real.sqrt (n+1).factorial : ℂ)⁻¹ *
    ((Real.sqrt (n+1).factorial : ℂ)⁻¹ *
      sectorInner (productSector (fun _ : Fin (n+1) => g)) (∑ j, q j)) = _
  rw [hSum]
  simp only [hTerm, map_inv₀, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, exponential_inner, ← mul_assoc, ← mul_inv]
  have hSq : (Real.sqrt (n+1).factorial : ℂ) * (Real.sqrt (n+1).factorial : ℂ) =
      (n+1).factorial := by exact_mod_cast (Real.mul_self_sqrt (by positivity : 0 ≤ ((n+1).factorial : ℝ)))
  rw [hSq, Nat.factorial_succ, Nat.cast_mul]
  have hN : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hFact : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

end QG.Scalar.Laboratory
