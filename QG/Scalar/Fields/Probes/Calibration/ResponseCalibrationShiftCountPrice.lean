import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPermutedMeasuredBound
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMeasuredBudget

/-! Finite-rank enlargement and bounded changes of endpoint counts. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Fields

private theorem shifted_product_le {ι : Type*} (A : Finset ι) (p q : ι → ℝ) {H e : ℝ}
    (hH : 1 ≤ H) (he : 0 ≤ e) (hp : ∀ i ∈ A, 0 ≤ p i ∧ p i ≤ H)
    (hq : ∀ i ∈ A, 0 ≤ q i ∧ q i ≤ H)
    (hShift : ∀ i ∈ A, p i ≤ q i + e) :
    (∏ i ∈ A, p i) ≤ (∏ i ∈ A, q i) + A.card * e * H^A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    have hmem : a ∈ insert a A := Finset.mem_insert_self _ _
    have hp' (i) (hi : i ∈ A) := hp i (Finset.mem_insert_of_mem hi)
    have hq' (i) (hi : i ∈ A) := hq i (Finset.mem_insert_of_mem hi)
    have hShift' (i) (hi : i ∈ A) := hShift i (Finset.mem_insert_of_mem hi)
    have hProdNonneg : 0 ≤ ∏ i ∈ A, p i := Finset.prod_nonneg fun i hi => (hp' i hi).1
    have hProd : (∏ i ∈ A, p i) ≤ H^A.card :=
      (Finset.prod_le_prod₀ (fun i hi => (hp' i hi).1) (fun i hi => (hp' i hi).2)).trans_eq
        (Finset.prod_const H)
    have hE : 0 ≤ A.card * e * H^A.card :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he) (pow_nonneg (zero_le_one.trans hH) _)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, pow_succ]
    calc
      _ ≤ (q a + e) * ∏ i ∈ A, p i := mul_le_mul_of_nonneg_right (hShift _ hmem) hProdNonneg
      _ = q a * (∏ i ∈ A, p i) + e * (∏ i ∈ A, p i) := add_mul _ _ _
      _ ≤ q a * ((∏ i ∈ A, q i) + A.card * e * H^A.card) + e * H^A.card :=
        add_le_add (mul_le_mul_of_nonneg_left (ih hp' hq' hShift') (hq _ hmem).1)
          (mul_le_mul_of_nonneg_left hProd he)
      _ = q a * (∏ i ∈ A, q i) + q a * (A.card * e * H^A.card) + e * H^A.card := by ring
      _ ≤ q a * (∏ i ∈ A, q i) + H * (A.card * e * H^A.card) + H * (e * H^A.card) :=
        add_le_add (add_le_add_right (mul_le_mul_of_nonneg_right (hq _ hmem).2 hE) _)
          (le_mul_of_one_le_left (mul_nonneg he (pow_nonneg (zero_le_one.trans hH) _)) hH)
      _ = _ := by ring

private theorem sqrt_count_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a+b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- Turn the coherent annular multiplicities back into one factor for
each ordered slot. This keeps repeated annuli in the price. -/
theorem responseCalibration_coherent_count_product {J : Type*} [Fintype J]
    (slot : Fin 5 → J) (s : J → ℝ) (hs : ∀ a, 0 ≤ s a) (n : J → ℕ) {r : ℝ} (hr : 0 < r) :
    let mult (a : J) := (Finset.univ.filter (fun i => slot i = a)).card
    Real.sqrt (∏ a, ((s a / r^2) * (n a : ℝ))^mult a) =
      (∏ i, Real.sqrt (s (slot i))) * ∏ i, Real.sqrt (n (slot i)) / r := by
  classical
  intro mult
  have h (a : J) : (s a / r^2) * (n a : ℝ) = s a * ((n a : ℝ) / r^2) := by ring
  have hGroup :
      (∏ a, ((s a / r^2) * (n a : ℝ))^mult a) =
        ∏ i, (s (slot i) / r^2) * (n (slot i) : ℝ) := by
    rw [← Finset.prod_fiberwise' Finset.univ slot (fun a => (s a / r^2) * (n a : ℝ))]
    exact Finset.prod_congr rfl fun a _ => (Finset.prod_const _).symm
  rw [hGroup, Real.sqrt_prod _ (fun i _ => by positivity [hs (slot i)])]
  simp_rw [h, Real.sqrt_mul (hs (slot _)), Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hr.le]
  rw [Finset.prod_mul_distrib]

/-- A finite rank allowance or a bounded shift of counts contributes a
uniform inverse-divisor error to the original five divided factors. -/
theorem responseCalibration_shifted_count_product_le {J : Type*} (slot : Fin 5 → J)
    (n n' : J → ℕ) {r M Δ : ℝ} (hr : 1 ≤ r) (hM : 1 ≤ M) (hΔ : 0 ≤ Δ)
    (hn : ∀ a, (n a : ℝ) ≤ (M*r)^2)
    (hShift : ∀ a, (n' a : ℝ) ≤ n a + Δ) :
    (∏ i, Real.sqrt (n' (slot i)) / r) ≤ (∏ i, Real.sqrt (n (slot i)) / r) +
      (5 * Real.sqrt Δ * (M + Real.sqrt Δ)^5) / r := by
  let p (i : Fin 5) := Real.sqrt (n' (slot i)) / r
  let q (i : Fin 5) := Real.sqrt (n (slot i)) / r
  let H := M + Real.sqrt Δ
  let e := Real.sqrt Δ / r
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hH : 1 ≤ H := hM.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have he : 0 ≤ e := div_nonneg (Real.sqrt_nonneg _) hr₀.le
  have hq (i : Fin 5) : 0 ≤ q i ∧ q i ≤ M := by
    refine ⟨div_nonneg (Real.sqrt_nonneg _) hr₀.le, (div_le_iff₀ hr₀).2 ?_⟩
    exact (Real.sqrt_le_sqrt (hn (slot i))).trans_eq (Real.sqrt_sq (mul_nonneg hM₀ hr₀.le))
  have hAdd (i : Fin 5) : p i ≤ q i + e := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((Real.sqrt_le_sqrt (hShift (slot i))).trans
      (sqrt_count_add_le _ _ (Nat.cast_nonneg _) hΔ)) hr₀.le
  have hp (i : Fin 5) : 0 ≤ p i ∧ p i ≤ H :=
    ⟨div_nonneg (Real.sqrt_nonneg _) hr₀.le, (hAdd i).trans
      (add_le_add (hq i).2 (div_le_self (Real.sqrt_nonneg _) hr))⟩
  have hProd := shifted_product_le Finset.univ p q hH he (fun i _ => hp i)
    (fun i _ => ⟨(hq i).1, (hq i).2.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩)
    (fun i _ => hAdd i)
  simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, p, q, H, e,
    ← mul_div_assoc, div_mul_eq_mul_div] using hProd

end QG.Scalar.Fields
