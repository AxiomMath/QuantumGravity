import QG.Scalar.Scattering.Products.OrderedColumns
import QG.Scalar.Scattering.Products.OrderedProductPair

/-! Uniform continuity of an ordered end on finite products of amplitudes. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson

private theorem lateProductChange_norm (c : Constants) {n : ℕ} (a : Fin n → Amp)
    (ha : ∀ i, Amplitude (a i)) :
    normSector (cartesian c (invariant c (productLabel a))) = ∏ i, normAmp (a i) := by
  have hEq := ae_cartesian_invariant c (productLabel a)
  have hProd : (∏ i, pairAmp (a i) (a i)) = (((∏ i, normAmp (a i)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.ofReal_prod, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => pair_norm_sq (ha i)
  rw [normSector, sectorInner_congr hEq hEq, show productLabel a = productSector a from rfl,
    product_inner, hProd, Complex.ofReal_re]
  exact Real.sqrt_sq (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)

private theorem lateProductChange_update (c : Constants) {n : ℕ} (a : Fin n → Amp)
    (i : Fin n) (g h : Amp) :
    invariant c (productLabel (Function.update a i g)) -
      invariant c (productLabel (Function.update a i h)) =
      invariant c (productLabel (Function.update a i (g-h))) := by
  classical
  funext p s
  let k := c.hbar⁻¹ • p
  have hEval (b : Amp) :
      (fun l => Function.update a i b l (k l) (s l)) =
        Function.update (fun l => a l (k l) (s l)) i (b (k i) (s i)) := by
    funext l
    by_cases hl : l = i
    · subst l
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hl]
  change jac c p * (∏ l, Function.update a i g l (k l) (s l)) -
      jac c p * (∏ l, Function.update a i h l (k l) (s l)) =
      jac c p * (∏ l, Function.update a i (g-h) l (k l) (s l))
  simp only [hEval, Finset.prod_update_of_mem (Finset.mem_univ i), Pi.sub_apply]
  ring

variable {c : Constants} {x : Realized c} {p : Packets x} {S : Sectors x.H}
  {T : Op x.H} {f : Factors x} {w : Field x} {z : Residues p f w} {M : Ends z}

/-- A uniform estimate on all marked end columns for perturbations of their
product inputs. The constant is chosen before the mark sequence and date. -/
theorem OrderedColumns.late_product_change (hm : OrderedColumns S T M)
    (n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ (j : Fin n → MarkKind) (t : ℝ) (g h : Fin n → Amp),
      (∀ i, Amplitude (g i)) → (∀ i, Amplitude (h i)) →
      (∀ i, normAmp (g i) ≤ K) → (∀ i, normAmp (h i) ≤ K) →
      ∀ e : ℝ, 0 ≤ e → (∀ i, normAmp (g i - h i) ≤ e) →
      ‖M.C n j t (invariant c (productLabel g)) -
        M.C n j t (invariant c (productLabel h))‖ ≤ C*e := by
  classical
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real,.imaginary,.both] (by intro i; cases i <;> simp)
  choose b hb hBound using hm.uniform n
  let B := ∑ j : Fin n → MarkKind, b j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hb j
  have hbB (j : Fin n → MarkKind) : b j ≤ B :=
    Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j)
  refine ⟨(n : ℝ)*B*K^(n-1), by positivity, ?_⟩
  intro j t g h hg hh hgn hhn e he hDiff
  let a (A : Finset (Fin n)) (i : Fin n) := if i ∈ A then g i else h i
  let col (v : Fin n → Amp) := M.C n j t (invariant c (productLabel v))
  have ha (A : Finset (Fin n)) (i : Fin n) : Amplitude (a A i) := by
    by_cases hi : i ∈ A
    · simpa only [a, ite_eq_left hi] using hg i
    · simpa only [a, ite_eq_right hi] using hh i
  have haBound (A : Finset (Fin n)) (i : Fin n) : normAmp (a A i) ≤ K := by
    by_cases hi : i ∈ A
    · simpa only [a, ite_eq_left hi] using hgn i
    · simpa only [a, ite_eq_right hi] using hhn i
  obtain ⟨_, hLinear⟩ := M.extendsBy n j t
  have hStep (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A) :
      ‖col (a (insert i A)) - col (a A)‖ ≤ B*(e*K^(n-1)) := by
    let d := Function.update (a A) i (g i-h i)
    have hd (k : Fin n) : Amplitude (d k) := by
      by_cases hk : k = i
      · subst k
        simpa only [d, Function.update_self] using amplitude_sub (hg i) (hh i)
      · simpa only [d, Function.update_of_ne hk] using ha A k
    have hPrev : Function.update (a A) i (h i) = a A := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self, a, ite_eq_right hi]
      · exact Function.update_of_ne hk _ _
    have hNext : Function.update (a A) i (g i) = a (insert i A) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp only [Function.update_self, a, Finset.mem_insert_self, ite_true]
      · simp only [Function.update_of_ne hk, a, Finset.mem_insert, hk, false_or]
    have hInput : invariant c (productLabel (a (insert i A))) =
        invariant c (productLabel d) + invariant c (productLabel (a A)) := by
      have h := lateProductChange_update c (a A) i (g i) (h i)
      rw [hPrev, hNext] at h
      exact eq_add_of_sub_eq h
    have hCol : col (a (insert i A)) = col d + col (a A) := by
      change M.C n j t (invariant c (productLabel (a (insert i A)))) = _
      rw [hInput]
      simpa only [col, one_smul] using
        (hLinear _ (ordered_productPacket c hd)).2 _ (ordered_productPacket c (ha A)) (1 : ℂ)
    have hdNorm : ∏ k, normAmp (d k) ≤ e*K^(n-1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hiBound : normAmp (d i) ≤ e := by simpa only [d, Function.update_self] using hDiff i
      refine mul_le_mul hiBound ?_ (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) he
      calc
        _ ≤ ∏ _k ∈ Finset.univ.erase i, K := by
          refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) fun k hk => ?_
          simpa only [d, Function.update_of_ne (Finset.ne_of_mem_erase hk)] using haBound A k
        _ = _ := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
    rw [hCol, add_sub_cancel_right]
    calc
      _ ≤ b j * normSector (cartesian c (invariant c (productLabel d))) :=
        hBound j t _ (ordered_productPacket c hd)
      _ ≤ _ := by
        rw [lateProductChange_norm c d hd]
        exact mul_le_mul (hbB j) hdNorm (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) hB
  have hWalk (A : Finset (Fin n)) :
      ‖col (a A) - col (a ∅)‖ ≤ (A.card : ℝ)*(B*(e*K^(n-1))) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      calc
        _ ≤ ‖col (a (insert i A)) - col (a A)‖ + ‖col (a A) - col (a ∅)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B*(e*K^(n-1)) + (A.card : ℝ)*(B*(e*K^(n-1))) :=
          add_le_add (hStep A i hi) ih
        _ = _ := by rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]; ring
  have hAll : a Finset.univ = g := by funext i; simp only [a, Finset.mem_univ, ite_true]
  have hNone : a ∅ = h := by funext i; simp only [a, Finset.notMem_empty, ite_false]
  have hFinal := hWalk Finset.univ
  rw [hAll, hNone, Finset.card_univ, Fintype.card_fin] at hFinal
  exact hFinal.trans_eq (by ring)

end QG.Scalar.Scattering
