import QG.Scalar.Scattering.Products.FieldCreateLimit
import QG.Scalar.Scattering.Products.FieldCreate

/-! A quantitative comparison of the full and creation-only field recurrences. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private fieldCreate_crossing_difference from QG.Scalar.Scattering.Products.FieldCreateLimit
open private fieldCreate_pure_zero_left from QG.Scalar.Scattering.Products.FieldCreate
open private crossingSplit from QG.Scalar.Scattering.Products.OrderedCrossing

variable {H : Hilbert}
local notation "E" => H.E
local notation "K" => OrderedTensor H.E H.E

private theorem lateFieldCreate_sum_norm {n : ℕ} {X : Type*} [SeminormedAddCommGroup X]
    (A : Finset (Fin n)) (f : Fin n → X) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ A, ‖f i‖ ≤ B) : ‖∑ i ∈ A, f i‖ ≤ (n : ℝ)*B := by
  have hcard : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  calc
    _ ≤ ∑ i ∈ A, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ A, B := Finset.sum_le_sum h
    _ = (A.card : ℝ)*B := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB

private theorem lateFieldCreate_single_norm (F : K →L[ℂ] K) (u r x : E) {B V : ℝ}
    (hB : 0 ≤ B) (hu : ‖u‖ ≤ B) (hr : ‖r‖ ≤ B) (hx : ‖x‖ ≤ V) :
    ‖orderedPure u x + F (orderedPure r x)‖ ≤ (B + ‖F‖*B)*V := by
  have hPure (a : E) (ha : ‖a‖ ≤ B) : ‖orderedPure a x‖ ≤ B*V := by
    rw [orderedPure_norm]
    exact mul_le_mul ha hx (norm_nonneg _) hB
  calc
    _ ≤ ‖orderedPure u x‖ + ‖F (orderedPure r x)‖ := norm_add_le _ _
    _ ≤ B*V + ‖F‖*(B*V) := add_le_add (hPure u hu)
      ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hPure r hr) (norm_nonneg _)))
    _ = _ := by ring

/-- Each error in the adjoint opening enters linearly in the recovered finite
field product. The constant is uniform over all bounded leg inputs and subsets. -/
theorem late_field_create (S : Sectors H) (T : Op H) (n N : ℕ) (hn : 2*n ≤ N)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (u r : Fin n → E) (b : Finset (Fin n) → E) (ε : ℝ),
      0 ≤ ε → (∀ i, orderedCount S 1 (u i) = u i) →
      (∀ i, ‖u i‖ ≤ B) → (∀ i, ‖r i‖ ≤ B) →
      (∀ i, ‖(orderedOpening S T).adjoint ∘L orderedInsert (r i)‖ ≤ ε) →
      b ∅ = S.vac →
      (∀ A, A ≠ ∅ → b A = orderedRecover S N
        (orderedTensorResponse (H := H) (Complex.I • orderedCrossing S T N)
          (-(orderedOpening S T).adjoint) u r b A)) →
      ∀ A, ‖b A - fieldProduct S 2
        (fun i => u i + Complex.I • orderedCount S 2 (T (r i))) A‖ ≤ C*ε := by
  classical
  let F : K →L[ℂ] K := Complex.I • orderedCrossing S T N
  let F₀ : K →L[ℂ] K := Complex.I • fieldCreate S T N
  let G : K →L[ℂ] E := -(orderedOpening S T).adjoint
  let R := orderedRecover S N
  let I := ContinuousLinearMap.id ℂ E
  let crossingPrice := ‖I‖ * ‖crossingSplit S N‖
  let singlePrice := B + max ‖F‖ ‖F₀‖ * B
  let pairPrice := ‖G‖ * (B*B) + B
  let responsePrice := singlePrice + crossingPrice + (n : ℝ)*pairPrice
  let L := max 1 ‖S.vac‖
  let M := max 1 (‖R‖ * ((n : ℝ)*responsePrice))
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hCrossPrice : 0 ≤ crossingPrice := by dsimp [crossingPrice]; positivity
  have hSinglePrice : 0 ≤ singlePrice := by dsimp [singlePrice]; positivity
  have hPairPrice : 0 ≤ pairPrice := by dsimp [pairPrice]; positivity
  have hResponsePrice : 0 ≤ responsePrice := by dsimp [responsePrice]; positivity
  refine ⟨L*M^n, by positivity, ?_⟩
  intro u r b ε hε hu huB hrB hOpen hb₀ hb
  let d := fieldProduct S 2 (fun i => u i + Complex.I • orderedCount S 2 (T (r i)))
  have hFree (A : Finset (Fin n)) (hA : A ≠ ∅) :
      d A = R (∑ i ∈ A, (orderedPure (u i) (d (A.erase i)) +
        F₀ (orderedPure (r i) (d (A.erase i))))) := by
    have hcard : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
    have hN : 2*A.card ≤ N := (Nat.mul_le_mul_left 2 hcard).trans hn
    simpa only [orderedTensorResponse, zero_apply, fieldCreate_pure_zero_left,
      Finset.sum_const_zero, add_zero] using fieldProduct_create S T u r hu A hA hN
  have hCross (i : Fin n) : ‖(F-F₀) ∘L orderedInsert (r i)‖ ≤ ε*crossingPrice := by
    change ‖(Complex.I • orderedCrossing S T N - Complex.I • fieldCreate S T N) ∘L
      orderedInsert (r i)‖ ≤ _
    rw [fieldCreate_crossing_difference]
    let C : E →L[ℂ] K :=
      orderedTensorMap ((orderedOpening S T).adjoint ∘L orderedInsert (r i)) I ∘L crossingSplit S N
    change ‖-(Complex.I • C)‖ ≤ _
    calc
      _ ≤ ‖C‖ := by
        refine ContinuousLinearMap.opNorm_le_bound (-(Complex.I • C)) (norm_nonneg C) ?_
        intro x
        rw [neg_apply, smul_apply, norm_neg, norm_smul, Complex.norm_I, one_mul]
        exact C.le_opNorm x
      _ ≤ ‖orderedTensorMap ((orderedOpening S T).adjoint ∘L orderedInsert (r i)) I‖ *
          ‖crossingSplit S N‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (ε*‖I‖)*‖crossingSplit S N‖ := mul_le_mul_of_nonneg_right
        ((orderedTensorMap_norm_le _ _).trans
          (mul_le_mul_of_nonneg_right (hOpen i) (norm_nonneg I))) (norm_nonneg (crossingSplit S N))
      _ = _ := by unfold crossingPrice; ring
  have hPairFull (j i : Fin n) :
      ‖G (orderedPure (r j) (r i))‖ ≤ ‖G‖ * (B*B) := by
    refine (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [orderedPure_norm]
    exact mul_le_mul (hrB j) (hrB i) (norm_nonneg _) hB
  have hPairSmall (j i : Fin n) :
      ‖G (orderedPure (r j) (r i))‖ ≤ ε*B := by
    change ‖-((orderedOpening S T).adjoint ∘L orderedInsert (r j)) (r i)‖ ≤ _
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hOpen j) (hrB i) (norm_nonneg _) hε)
  have hAll (A : Finset (Fin n)) :
      ‖d A‖ ≤ L*M^A.card ∧ ‖b A - d A‖ ≤ (L*M^A.card)*ε := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases hA : A = ∅
      · subst A
        have hd₀ : d ∅ = S.vac := fieldProduct_empty _ _ _
        rw [hd₀, hb₀, sub_self, Finset.card_empty, pow_zero, mul_one, norm_zero]
        exact ⟨le_max_right _ _, mul_nonneg hL hε⟩
      · let V := L*M^(A.card-1)
        have hV : 0 ≤ V := by dsimp [V]; positivity
        have hVε : 0 ≤ V*ε := mul_nonneg hV hε
        have hcard : A.card-1+1 = A.card := by
          have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
          omega
        have hSub (A' : Finset (Fin n)) (hA' : A' ⊂ A) :
            ‖d A'‖ ≤ V ∧ ‖b A' - d A'‖ ≤ V*ε := by
          have hc := Finset.card_lt_card hA'
          have hpow : L*M^A'.card ≤ V :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (by omega : A'.card ≤ A.card-1)) hL
          exact ⟨(ih A' hA').1.trans hpow,
            (ih A' hA').2.trans (mul_le_mul_of_nonneg_right hpow hε)⟩
        have hStep (t : ℝ) (ht : 0 ≤ t) :
            ‖R‖ * ((n : ℝ) * (responsePrice * (V*t))) ≤ (L*M^A.card)*t := by
          calc
            _ = (‖R‖ * ((n : ℝ)*responsePrice)) * (V*t) := by ring
            _ ≤ M*(V*t) := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hV ht)
            _ = L*(M^(A.card-1)*M)*t := by dsimp [V]; ring
            _ = _ := by rw [← pow_succ, hcard]
        have hSingle {F' : K →L[ℂ] K} (hF' : ‖F'‖ ≤ max ‖F‖ ‖F₀‖)
            (i : Fin n) (x : E) {v : ℝ} (hv : 0 ≤ v) (hx : ‖x‖ ≤ v) :
            ‖orderedPure (u i) x + F' (orderedPure (r i) x)‖ ≤ singlePrice*v :=
          (lateFieldCreate_single_norm F' (u i) (r i) x hB (huB i) (hrB i) hx).trans
            (mul_le_mul_of_nonneg_right
              (add_le_add le_rfl (mul_le_mul_of_nonneg_right hF' hB)) hv)
        have hSingleLe : singlePrice ≤ responsePrice :=
          (le_add_of_nonneg_right hCrossPrice).trans
            (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hPairPrice))
        have hdBound : ‖d A‖ ≤ L*M^A.card := by
          rw [hFree A hA]
          refine (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
            (lateFieldCreate_sum_norm A _ (mul_nonneg hResponsePrice hV) ?_)
            (norm_nonneg _)).trans ?_)
          · intro i hi
            exact (hSingle (le_max_right _ _) i _ hV
              (hSub _ (Finset.erase_ssubset hi)).1).trans
              (mul_le_mul_of_nonneg_right hSingleLe hV)
          · simpa only [mul_one] using hStep 1 zero_le_one
        refine ⟨hdBound, ?_⟩
        let diff (A' : Finset (Fin n)) := b A' - d A'
        let pair (i j : Fin n) :=
          orderedPure (G (orderedPure (r j) (r i))) (diff ((A.erase i).erase j)) +
            orderedPure (G (orderedPure (r j) (r i))) (d ((A.erase i).erase j))
        let response (i : Fin n) :=
          orderedPure (u i) (diff (A.erase i)) +
          F (orderedPure (r i) (diff (A.erase i))) +
          (F-F₀) (orderedPure (r i) (d (A.erase i))) +
          ∑ j ∈ A.filter (· < i), pair i j
        have hEq : b A - d A = R (∑ i ∈ A, response i) := by
          rw [hb A hA, hFree A hA, ← map_sub, orderedTensorResponse, ← Finset.sum_sub_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          simp only [response, pair, diff, orderedPure, TensorProduct.tmul_sub,
            UniformSpace.Completion.coe_sub, map_sub, sub_apply, Finset.sum_add_distrib,
            Finset.sum_sub_distrib]
          abel
        have hResponse (i : Fin n) (hi : i ∈ A) : ‖response i‖ ≤ responsePrice*(V*ε) := by
          have hRest := Finset.erase_ssubset hi
          have hDiff := (hSub _ hRest).2
          have hCrossTerm : ‖(F-F₀) (orderedPure (r i) (d (A.erase i)))‖ ≤ (ε*crossingPrice)*V := by
            change ‖((F-F₀) ∘L orderedInsert (r i)) (d (A.erase i))‖ ≤ _
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (hCross i) (hSub _ hRest).1 (norm_nonneg _) (mul_nonneg hε hCrossPrice))
          have hPairTerm (j : Fin n) : ‖pair i j‖ ≤ pairPrice*(V*ε) := by
            have hTail := hSub ((A.erase i).erase j)
              (ssubset_of_subset_of_ssubset (Finset.erase_subset j (A.erase i)) hRest)
            unfold pair
            refine (norm_add_le _ _).trans ?_
            rw [orderedPure_norm, orderedPure_norm]
            calc
              _ ≤ (‖G‖*(B*B))*(V*ε) + (ε*B)*V := add_le_add
                (mul_le_mul (hPairFull j i) hTail.2 (norm_nonneg _) (by positivity))
                (mul_le_mul (hPairSmall j i) hTail.1 (norm_nonneg _) (mul_nonneg hε hB))
              _ = _ := by dsimp [pairPrice]; ring
          have hPairs := lateFieldCreate_sum_norm (A.filter (· < i)) (pair i)
            (mul_nonneg hPairPrice hVε) (fun j _ => hPairTerm j)
          have hS := hSingle (le_max_left _ _) i (diff (A.erase i)) hVε hDiff
          unfold response
          calc
            _ ≤ (‖orderedPure (u i) (diff (A.erase i)) + F (orderedPure (r i) (diff (A.erase i)))‖ +
              ‖(F-F₀) (orderedPure (r i) (d (A.erase i)))‖) + ‖∑ j ∈ A.filter (· < i), pair i j‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ singlePrice*(V*ε) + (ε*crossingPrice)*V + (n : ℝ)*(pairPrice*(V*ε)) :=
              add_le_add (add_le_add hS hCrossTerm) hPairs
            _ = _ := by dsimp [responsePrice]; ring
        rw [hEq]
        exact (R.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
          (lateFieldCreate_sum_norm A response (mul_nonneg hResponsePrice hVε) hResponse)
          (norm_nonneg _)).trans (hStep ε hε))
  intro A
  have hc : A.card ≤ n := (Finset.card_le_univ A).trans_eq (Fintype.card_fin n)
  exact (hAll A).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hc) hL) hε)

end QG.Scalar.Scattering
