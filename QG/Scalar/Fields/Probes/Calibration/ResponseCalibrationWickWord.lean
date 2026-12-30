import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAntiWord
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOccupationTotal

/-! The creator-left product of the actual divided fixed-sector ladders. -/

noncomputable section
open Set MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector countNumberSector_adjoint from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countMiddleEmbedding from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupation_total wickOccupation_outside_sector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator
open private flatten_inj flatten_step from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOneSlot
open private word_count_cons wordWeight from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAntiWord
open private wickWeight from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrderWeights

variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)
  {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)

omit [Fintype J] in
private theorem word_level (L : List (Σ j, Fin (dim j))) (a : ∀ j, Occupation (dim j)) :
    level (responseCalibrationFlatten dim ρ (a + responseCalibrationWordCount dim L)) =
      level (responseCalibrationFlatten dim ρ a) + L.length := by
  induction L with
  | nil =>
    have h : responseCalibrationWordCount dim [] = 0 := by funext j i; rfl
    simp [h]
  | cons k L ih =>
    obtain ⟨j,i⟩ := k
    rw [word_count_cons, flatten_step, level_add_step, ih, List.length_cons, Nat.add_assoc]

private theorem create_word_test_pair
    (m : ℕ) (r : ℝ) (L : List (Σ j, Fin (dim j))) (a c : ∀ j, Occupation (dim j))
    (u v : (relativeEntry_wickOccupationColumns S e he ho).rem.E) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let V := T.V
    let c₀ := responseCalibrationFlatten dim ρ c
    let w := (countMiddleEmbedding T c₀).adjoint (countNumberSector S m (V c₀ v))
    let C := responseCalibrationCreateWord dim S e he ρ m r L
    ⟪V c₀ v, C.adjoint (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ =
      if level c₀ ≤ m then (wordWeight dim c r L : ℂ) *
        ⟪V (responseCalibrationFlatten dim ρ (c + responseCalibrationWordCount dim L)) w,
          V (responseCalibrationFlatten dim ρ a) u⟫_ℂ else 0 := by
  intro T V c₀ w C
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hC : C (countNumberSector S m (V c₀ v)) = C (V c₀ v) :=
    DFunLike.congr_fun (responseCalibration_create_word_input dim S e he ρ m r L) _
  rw [← hC]
  by_cases hc : level c₀ ≤ m
  · rw [ite_eq_left hc]
    have hw : countNumberSector S m (V c₀ v) = V c₀ w :=
      responseCalibration_countNumberSector_column S e he ho m c₀ v
    have hww : countNumberSector S m (V c₀ w) = V c₀ w := by
      rw [← hw]
      change ((countNumberSector S m) * (countNumberSector S m)) (V c₀ v) = _
      unfold countNumberSector
      rw [← (ShellObservable.number.spectral S).inter _ _ (measurableSet_singleton _) (measurableSet_singleton _),
        Set.inter_self]
    rw [hw, (responseCalibration_create_word_column dim S e he ho ρ m r L c w hc hww).1,
      inner_smul_left, Complex.conj_ofReal]
  · rw [ite_eq_right hc, wickOccupation_outside_sector S e he ho m c₀ (lt_of_not_ge hc) v,
      map_zero, inner_zero_left]

/-- The adjoint of the actual divided creator word lowers precisely the
same coordinates. A missing quantum on any slot annihilates the column. -/
theorem responseCalibration_annihilate_word_column
    (m : ℕ) (r : ℝ) (L : List (Σ j, Fin (dim j))) (a : ∀ j, Occupation (dim j))
    (u : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : level (responseCalibrationFlatten dim ρ a) ≤ m + L.length)
    (hu : countNumberSector S (m + L.length)
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let q := responseCalibrationWordCount dim L
    let b := a - q
    (responseCalibrationCreateWord dim S e he ρ m r L).adjoint (V (responseCalibrationFlatten dim ρ a) u) =
      if q ≤ a then (wordWeight dim b r L : ℂ) • V (responseCalibrationFlatten dim ρ b) u else 0 := by
  classical
  intro V q b
  let T := relativeEntry_wickOccupationColumns S e he ho
  apply eqByTotal (wickOccupation_total T)
  rintro ⟨c₀,v⟩
  let c (j : J) (i : Fin (dim j)) := c₀ (ρ ⟨j,i⟩)
  have hc : responseCalibrationFlatten dim ρ c = c₀ := by
    funext i
    change c₀ (ρ (ρ.symm i)) = c₀ i
    rw [ρ.apply_symm_apply]
  rw [← hc]
  have hPair := create_word_test_pair dim S e he ho ρ m r L a c u v
  let w := (countMiddleEmbedding T (responseCalibrationFlatten dim ρ c)).adjoint
    (countNumberSector S m (V (responseCalibrationFlatten dim ρ c) v))
  change ⟪V (responseCalibrationFlatten dim ρ c) v,
    (responseCalibrationCreateWord dim S e he ρ m r L).adjoint (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ =
      ⟪V (responseCalibrationFlatten dim ρ c) v,
        if q ≤ a then (wordWeight dim b r L : ℂ) • V (responseCalibrationFlatten dim ρ b) u else 0⟫_ℂ
  have hPair' : ⟪V (responseCalibrationFlatten dim ρ c) v,
    (responseCalibrationCreateWord dim S e he ρ m r L).adjoint (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ =
      if level (responseCalibrationFlatten dim ρ c) ≤ m then
        (wordWeight dim c r L : ℂ) * ⟪V (responseCalibrationFlatten dim ρ (c+q)) w,
          V (responseCalibrationFlatten dim ρ a) u⟫_ℂ else 0 := hPair
  rw [hPair']
  by_cases hq : q ≤ a
  · rw [ite_eq_left hq, inner_smul_right]
    have hb : b + q = a := tsub_add_cancel_of_le hq
    have hbl := word_level dim ρ L b
    change level (responseCalibrationFlatten dim ρ (b + q)) = _ at hbl
    rw [hb] at hbl
    have hbm : level (responseCalibrationFlatten dim ρ b) ≤ m := by omega
    have hbu : countNumberSector S m (V (responseCalibrationFlatten dim ρ b) u) =
        V (responseCalibrationFlatten dim ρ b) u :=
      responseCalibration_occupation_total_lower S e he ho _ _ m L.length hbl u hu
    by_cases hcb : c = b
    · have hw : w = (countMiddleEmbedding T (responseCalibrationFlatten dim ρ b)).adjoint
          (countNumberSector S m (V (responseCalibrationFlatten dim ρ b) v)) := by dsimp only [w]; rw [hcb]
      rw [hw, hcb, ite_eq_left hbm, hb]
      let Z := countMiddleEmbedding T (responseCalibrationFlatten dim ρ b)
      rw [(V (responseCalibrationFlatten dim ρ a)).inner_map_map]
      change _ * ⟪Z.adjoint (countNumberSector S m (Z v)), u⟫_ℂ = _ * ⟪Z v, Z u⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, ← countNumberSector_adjoint S m,
        ContinuousLinearMap.adjoint_inner_left]
      change _ * ⟪Z v, countNumberSector S m (V (responseCalibrationFlatten dim ρ b) u)⟫_ℂ = _
      rw [hbu]
      rfl
    · have hne : responseCalibrationFlatten dim ρ c ≠ responseCalibrationFlatten dim ρ b :=
        fun h => hcb (flatten_inj dim ρ h)
      have hne' : responseCalibrationFlatten dim ρ (c + q) ≠ responseCalibrationFlatten dim ρ a := by
        intro h
        have he := flatten_inj dim ρ h
        rw [← hb] at he
        exact hcb (add_right_cancel he)
      rw [show ⟪V (responseCalibrationFlatten dim ρ (c+q)) w, V (responseCalibrationFlatten dim ρ a) u⟫_ℂ = 0
        from T.orthogonal _ _ hne' w u,
        show ⟪V (responseCalibrationFlatten dim ρ c) v, V (responseCalibrationFlatten dim ρ b) u⟫_ℂ = 0
        from T.orthogonal _ _ hne v u, mul_zero, mul_zero, ite_self]
  · rw [ite_eq_right hq, inner_zero_right]
    have hne' : responseCalibrationFlatten dim ρ (c + q) ≠ responseCalibrationFlatten dim ρ a := by
      intro h
      have he := flatten_inj dim ρ h
      exact hq (he ▸ le_add_self)
    rw [show ⟪V (responseCalibrationFlatten dim ρ (c+q)) w, V (responseCalibrationFlatten dim ρ a) u⟫_ℂ = 0
      from T.orthogonal _ _ hne' w u, mul_zero, ite_self]


private theorem wickWord_coefficient (r : ℝ) (P Q : List (Σ j, Fin (dim j)))
    (a b c : ∀ j, Occupation (dim j))
    (ha : c + responseCalibrationWordCount dim P = a)
    (hb : c + responseCalibrationWordCount dim Q = b) :
    responseCalibrationWickEntry (fun j => Fin (dim j)) a b
      (responseCalibrationWordCount dim P) (responseCalibrationWordCount dim Q) r =
      (wordWeight dim c r P * wordWeight dim c r Q : ℝ) := by
  have h : a + responseCalibrationWordCount dim Q = b + responseCalibrationWordCount dim P := by
    rw [← ha, ← hb, add_right_comm]
  rw [responseCalibrationWickEntry, ite_eq_left h]
  apply congrArg Complex.ofReal
  unfold wordWeight
  rw [← Fintype.prod_sigma' (fun j i => r⁻¹ ^
    (responseCalibrationWordCount dim P j i + responseCalibrationWordCount dim Q j i) *
      wickWeight (a j i) (b j i) (responseCalibrationWordCount dim P j i) (responseCalibrationWordCount dim Q j i)),
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  have ha' : c w.1 w.2 + P.count w = a w.1 w.2 := congrFun (congrFun ha w.1) w.2
  have hb' : c w.1 w.2 + Q.count w = b w.1 w.2 := congrFun (congrFun hb w.1) w.2
  simp only [responseCalibrationWordCount, wickWeight, pow_add, ← ha', ← hb',
    Nat.add_descFactorial_eq_ascFactorial]
  ring

/-- The creator-left occupation coefficient equals the actual two-part
physical word, with the intermediate total count retained. -/
theorem responseCalibration_wickWord_entry
    (m : ℕ) (r : ℝ) (P Q : List (Σ j, Fin (dim j)))
    (a b : ∀ j, Occupation (dim j)) (u v : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : level (responseCalibrationFlatten dim ρ a) ≤ m + P.length)
    (hu : countNumberSector S (m + P.length)
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) u) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let W := (responseCalibrationCreateWord dim S e he ρ m r Q).comp
      (responseCalibrationCreateWord dim S e he ρ m r P).adjoint
    responseCalibrationWickEntry (fun j => Fin (dim j)) a b
      (responseCalibrationWordCount dim P) (responseCalibrationWordCount dim Q) r * ⟪v,u⟫_ℂ =
      ⟪V (responseCalibrationFlatten dim ρ b) v, W (V (responseCalibrationFlatten dim ρ a) u)⟫_ℂ := by
  classical
  intro V W
  let p := responseCalibrationWordCount dim P
  let q := responseCalibrationWordCount dim Q
  let c := a - p
  let X := responseCalibrationCreateWord dim S e he ρ m r Q
  let Y := responseCalibrationCreateWord dim S e he ρ m r P
  let T := relativeEntry_wickOccupationColumns S e he ho
  change responseCalibrationWickEntry (fun j => Fin (dim j)) a b p q r * ⟪v,u⟫_ℂ =
    ⟪V (responseCalibrationFlatten dim ρ b) v, X (Y.adjoint (V (responseCalibrationFlatten dim ρ a) u))⟫_ℂ
  have hy := responseCalibration_annihilate_word_column dim S e he ho ρ m r P a u ha hu
  change Y.adjoint (V (responseCalibrationFlatten dim ρ a) u) =
    (if p ≤ a then (wordWeight dim c r P : ℂ) • V (responseCalibrationFlatten dim ρ c) u else 0) at hy
  rw [hy]
  by_cases hpa : p ≤ a
  · rw [ite_eq_left hpa, map_smul]
    have hca : c + p = a := tsub_add_cancel_of_le hpa
    have hl := word_level dim ρ P c
    change level (responseCalibrationFlatten dim ρ (c+p)) = _ at hl
    rw [hca] at hl
    have hc : level (responseCalibrationFlatten dim ρ c) ≤ m := by omega
    have hcu := responseCalibration_occupation_total_lower S e he ho _ _ m P.length hl u hu
    rw [(responseCalibration_create_word_column dim S e he ho ρ m r Q c u hc hcu).1,
      smul_smul, inner_smul_right]
    change _ = _ * ⟪V (responseCalibrationFlatten dim ρ b) v, V (responseCalibrationFlatten dim ρ (c+q)) u⟫_ℂ
    by_cases hcb : c + q = b
    · rw [wickWord_coefficient dim r P Q a b c hca hcb, hcb, (V _).inner_map_map, Complex.ofReal_mul]
    · have hne : responseCalibrationFlatten dim ρ b ≠ responseCalibrationFlatten dim ρ (c+q) :=
        fun h => hcb ((flatten_inj dim ρ h).symm)
      have hne' : a + q ≠ b + p := by
        intro h
        rw [← hca, add_right_comm c p q] at h
        exact hcb (add_right_cancel h)
      rw [responseCalibrationWickEntry, ite_eq_right hne',
        show ⟪V (responseCalibrationFlatten dim ρ b) v, V (responseCalibrationFlatten dim ρ (c+q)) u⟫_ℂ = 0
          from T.orthogonal _ _ hne v u, zero_mul, mul_zero]
  · rw [ite_eq_right hpa, map_zero, inner_zero_right]
    have hp : ∃ j i, a j i < p j i := by
      have h : ¬ ∀ j i, p j i ≤ a j i := hpa
      push Not at h
      exact h
    obtain ⟨j,i,hi⟩ := hp
    have hz : (∏ k, ∏ l, r⁻¹ ^ (p k l + q k l) * wickWeight (a k l) (b k l) (p k l) (q k l)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [wickWeight, Nat.descFactorial_of_lt hi]
    rw [responseCalibrationWickEntry]
    split
    · rw [hz, Complex.ofReal_zero, zero_mul]
    · rw [zero_mul]

/-- The creator-left matrix on the joint finite physical span, with
arbitrary common spectators and separate original count cuts. -/
theorem responseCalibration_wickWord_span
    (m : ℕ) (r : ℝ) (P Q : List (Σ j, Fin (dim j)))
    (R T : Finset (∀ k, Occupation (dim k)))
    (u v : (∀ k, Occupation (dim k)) → (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    (ha : ∀ a ∈ R, level (responseCalibrationFlatten dim ρ a) ≤ m + P.length)
    (hu : ∀ a ∈ R, countNumberSector S (m + P.length)
      ((relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) =
      (relativeEntry_wickOccupationColumns S e he ho).V (responseCalibrationFlatten dim ρ a) (u a)) :
    let V := (relativeEntry_wickOccupationColumns S e he ho).V
    let W := (responseCalibrationCreateWord dim S e he ρ m r Q).comp
      (responseCalibrationCreateWord dim S e he ρ m r P).adjoint
    (∑ b ∈ T, ∑ a ∈ R, responseCalibrationWickEntry (fun j => Fin (dim j)) a b
      (responseCalibrationWordCount dim P) (responseCalibrationWordCount dim Q) r * ⟪v b, u a⟫_ℂ) =
        ⟪∑ b ∈ T, V (responseCalibrationFlatten dim ρ b) (v b),
          W (∑ a ∈ R, V (responseCalibrationFlatten dim ρ a) (u a))⟫_ℂ := by
  intro V W
  rw [map_sum, sum_inner]
  simp_rw [inner_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a has =>
    responseCalibration_wickWord_entry dim S e he ho ρ m r P Q a b (u a) (v b) (ha a has) (hu a has)

end QG.Scalar.Fields
