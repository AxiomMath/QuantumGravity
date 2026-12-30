import QG.Scalar.BlackHoles.Records.Memory.JoinMountedMean

/-! The heat and auxiliary digit alphabets in the exact old receipt chart. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Scalar.Binding (occupationPrice)

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- The injection of the actual join addresses into the receipt's
enlarged physical mode list. -/
def joinReceiptIndex (V : Run Q r) : ↥(joinOnlyPart Q) ↪ Fin V.oldReceipt.rank :=
  ⟨fun j => V.oldReceipt.recorded (joinOldIndex Q j), fun _ _ h =>
    Subtype.ext (congrArg (fun j : OldIndex Q.radiation => j.val)
      (V.oldReceipt.recorded.injective h))⟩

theorem joinReceiptIndex_reference (V : Run Q r) (j : ↥(joinOnlyPart Q)) :
    V.oldReceipt.fieldList.reference (joinReceiptIndex V j) = Q.oldList.axis (joinOldIndex Q j) :=
  V.oldReceipt.recordedReference _

theorem joinReceiptIndex_ne_lattice (V : Run Q r) (j : ↥(joinOnlyPart Q))
    (k : Fin Q.oldTrain.tape.n) :
    joinReceiptIndex V j ≠ V.oldReceipt.recorded (Q.oldList.fromLattice k) := by
  intro he
  apply (Finset.mem_sdiff.mp j.property).2
  exact Finset.mem_map.mpr
    ⟨k, Finset.mem_univ _, congrArg Subtype.val (V.oldReceipt.recorded.injective he).symm⟩

/-- The occupation array used in the receipt's full memory code retains
the exact join digit in its physical frame address. -/
theorem joinReceiptIndex_memory_occupation (V : Run Q r) (j : ↥(joinOnlyPart Q))
    (a : OldString Q.radiation) :
    (∑ l : OldIndex Q.radiation, if V.oldReceipt.recorded l = joinReceiptIndex V j
      then (a l).val else 0) = (a (joinOldIndex Q j)).val := by
  change (∑ l : OldIndex Q.radiation, if V.oldReceipt.recorded l =
    V.oldReceipt.recorded (joinOldIndex Q j) then (a l).val else 0) = _
  simp only [V.oldReceipt.recorded.injective.eq_iff]
  simp

variable {ι κ : Type}

/-- The literal auxiliary digit strings at or below the old receipt cap.
The supplied chart assigns the heat axes and the auxiliary axes to one
partition of the join addresses. -/
def joinAuxiliaryDigits (V : Run Q r) (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q)) :
    Finset (∀ k : κ, Fin (Q.tape.digits (axes (Sum.inr k)).val)) :=
  ((centralFinalCutLabels V (joinOnlyPart Q)).filter
    (fun a => cutNumber (joinOnlyPart Q) a ≤ V.oldReceipt.cap)).image
      (fun a k => a (axes (Sum.inr k)))

theorem joinAuxiliaryDigits_nonempty (V : Run Q r) (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q)) :
    (joinAuxiliaryDigits V axes).Nonempty := by
  let S := joinOnlyPart Q
  let a := cut S (zeroTapeString Q.tape)
  have ha : cutNumber S a = 0 := by
    simp [a, cutNumber, Canonical.BodyLaunch.cut, zeroTapeString]
  have hL : a ∈ centralFinalCutLabels V S :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ha.trans_le (Nat.zero_le _)⟩)
  exact ⟨_, Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
    ⟨hL, ha.trans_le (Nat.zero_le _)⟩, rfl⟩⟩

/-- The complete literal auxiliary block uses at most one capped digit
per auxiliary mode. This includes nonzero displacements. -/
theorem joinAuxiliaryDigits_log_card_le [Fintype κ] (V : Run Q r)
    (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q)) :
    Real.log (joinAuxiliaryDigits V axes).card ≤
      (Fintype.card κ : ℝ) * Real.log ((V.oldReceipt.cap : ℝ) + 1) := by
  let _ : DecidableEq (∀ k : κ, Fin (Q.tape.digits (axes (Sum.inr k)).val)) :=
    Classical.decEq _
  let A := joinAuxiliaryDigits V axes
  have hval (a : ↥A) (k : κ) : (a.val k).val ≤ V.oldReceipt.cap := by
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp a.property
    rw [← he]
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (s j).val)
      (Finset.mem_univ (axes (Sum.inr k)))).trans (Finset.mem_filter.mp hs).2
  let box (a : ↥A) (k : κ) : Fin (V.oldReceipt.cap + 1) :=
    ⟨(a.val k).val, Nat.lt_succ_iff.mpr (hval a k)⟩
  have hinj : Function.Injective box := by
    intro a b he
    exact Subtype.ext (funext fun k => Fin.ext
      (congrArg (fun n : Fin (V.oldReceipt.cap + 1) => n.val) (congrFun he k)))
  have hc : A.card ≤ (V.oldReceipt.cap + 1) ^ Fintype.card κ := by
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective box hinj
  have hpos : 0 < (A.card : ℝ) :=
    Nat.cast_pos.mpr (joinAuxiliaryDigits_nonempty V axes).card_pos
  have hcast : (A.card : ℝ) ≤ ((V.oldReceipt.cap : ℝ) + 1) ^ Fintype.card κ := by
    exact_mod_cast hc
  have hlog := Real.log_le_log hpos hcast
  rwa [Real.log_pow] at hlog

/-- Capped Gibbs occupation boxes contain each exact literal heat digit.
Using the digit size itself as the cap only adds unused box entries. -/
def joinHeatDigitCap (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q)) (j : ι) : ℕ :=
  Q.tape.digits (axes (Sum.inl j)).val

/-- All charged join rows have an injective literal representation by
their heat and auxiliary digit strings below the cap or by a distinct
overflow row above it. -/
def joinGibbsDigitChart (V : Run Q r) (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q)) :
    ↥(centralFinalCutLabels V (joinOnlyPart Q)) ↪
      (((∀ j, Fin (joinHeatDigitCap axes j + 1)) × ↥(joinAuxiliaryDigits V axes)) ⊕
        ↥(joinCountOverflowLabels V)) := by
  let S := joinOnlyPart Q
  let L := centralFinalCutLabels V S
  let heat (a : ↥L) (j : ι) : Fin (joinHeatDigitCap axes j + 1) :=
    ⟨(a.val (axes (Sum.inl j))).val, Nat.lt_succ_of_lt (a.val (axes (Sum.inl j))).isLt⟩
  let aux (a : ↥L) (hcap : cutNumber S a.val ≤ V.oldReceipt.cap) : ↥(joinAuxiliaryDigits V axes) :=
    ⟨fun k => a.val (axes (Sum.inr k)), Finset.mem_image.mpr
      ⟨a.val, Finset.mem_filter.mpr ⟨a.property, hcap⟩, rfl⟩⟩
  let put (a : ↥L) :
      (((∀ j, Fin (joinHeatDigitCap axes j + 1)) × ↥(joinAuxiliaryDigits V axes)) ⊕
        ↥(joinCountOverflowLabels V)) :=
    if hcap : cutNumber S a.val ≤ V.oldReceipt.cap then Sum.inl (heat a, aux a hcap)
    else Sum.inr ⟨a.val, Finset.mem_filter.mpr ⟨a.property, lt_of_not_ge hcap⟩⟩
  refine ⟨put, ?_⟩
  intro a b he
  by_cases ha : cutNumber S a.val ≤ V.oldReceipt.cap <;>
    by_cases hb : cutNumber S b.val ≤ V.oldReceipt.cap
  · simp only [put, dite_eq_left ha, dite_eq_left hb, Sum.inl.injEq] at he
    apply Subtype.ext
    funext j
    obtain ⟨j, rfl⟩ := axes.surjective j
    cases j with
    | inl j =>
      apply Fin.ext
      exact congrArg (fun n : Fin (joinHeatDigitCap axes j + 1) => n.val)
        (congrFun (congrArg Prod.fst he) j)
    | inr j =>
      exact congrFun (congrArg (fun v : (_ × ↥(joinAuxiliaryDigits V axes)) => v.2.val) he) j
  · simp [put, ha, hb] at he
  · simp [put, ha, hb] at he
  · simp only [put, dite_eq_right ha, dite_eq_right hb, Sum.inr.injEq] at he
    exact Subtype.ext (congrArg (fun a : ↥(joinCountOverflowLabels V) => a.val) he)

variable [Fintype ι]

/-- On an ordinary row, the mounted Gibbs price is precisely the quote
of its heat coordinates using their physical receipt-frame addresses.
The auxiliary string has no heat price. -/
theorem joinGibbsDigitChart_price_le_cap (V : Run Q r) (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    (weight : Fin V.oldReceipt.rank → ℝ) (flag : ↥(joinCountOverflowLabels V) → ℝ)
    (a : ↥(centralFinalCutLabels V (joinOnlyPart Q)))
    (ha : cutNumber (joinOnlyPart Q) a.val ≤ V.oldReceipt.cap) :
    joinGibbsPrice (joinGibbsDigitChart V axes)
      (fun j => weight (joinReceiptIndex V (axes (Sum.inl j)))) flag a =
      ∑ j, weight (joinReceiptIndex V (axes (Sum.inl j))) * (a.val (axes (Sum.inl j))).val := by
  simp only [joinGibbsPrice, joinGibbsDigitChart, Function.Embedding.coeFn_mk, dite_eq_left ha,
    Sum.elim_inl, occupationPrice]

/-- Every charged count-excess row carries its supplied failure price. -/
theorem joinGibbsDigitChart_price_gt_cap (V : Run Q r) (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    (price : ι → ℝ) (flag : ↥(joinCountOverflowLabels V) → ℝ)
    (a : ↥(centralFinalCutLabels V (joinOnlyPart Q)))
    (ha : V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a.val) :
    joinGibbsPrice (joinGibbsDigitChart V axes) price flag a =
      flag ⟨a.val, Finset.mem_filter.mpr ⟨a.property, ha⟩⟩ := by
  simp only [joinGibbsPrice, joinGibbsDigitChart, Function.Embedding.coeFn_mk,
    dite_eq_right (not_le_of_gt ha), Sum.elim_inr]

/-- A diagonal one-body quote on the physical enlarged frame pulls back
to the literal selected join digit quote. The action of the bounded test
is only required up to each selected digit's capacity. -/
theorem joinReceipt_weightedPrice_pull (V : Run Q r) (q : ℝ)
    (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q)) (weight : Fin V.oldReceipt.rank → ℝ)
    (T : Op V.line.guides)
    (hframe : ∀ (n : Fin V.oldReceipt.rank → ℕ) v,
      (∀ j, n (joinReceiptIndex V (axes (Sum.inl j))) <
        joinHeatDigitCap axes j) →
      let old := (V.oldReceipt.memoryFrame.columns q).V n v
      let z := V.oldReceipt.guides.split.pair old V.oldReceipt.guides.freshFock.vacuum
      let cost : ℝ := ∑ j, weight (joinReceiptIndex V (axes (Sum.inl j))) *
        (n (joinReceiptIndex V (axes (Sum.inl j))) : ℝ)
      T z = (cost : ℂ) • z) :
    isometry (V.oldReceipt.memory q) T =
      ∑ a : OldString Q.radiation,
        ((∑ j, weight (joinReceiptIndex V (axes (Sum.inl j))) *
          ((a (joinOldIndex Q (axes (Sum.inl j)))).val : ℝ) : ℝ) : ℂ) • diag a := by
  obtain ⟨v, _, hcode⟩ := V.oldReceipt.memoryCode q
  apply onTotal (ket_total (OldString Q.radiation))
  intro a
  let n (k : Fin V.oldReceipt.rank) := ∑ l : OldIndex Q.radiation,
    if V.oldReceipt.recorded l = k then (a l).val else 0
  have hn (j : ι) : n (joinReceiptIndex V (axes (Sum.inl j))) <
      joinHeatDigitCap axes j := by
    dsimp only [n]
    rw [joinReceiptIndex_memory_occupation]
    exact (a (joinOldIndex Q (axes (Sum.inl j)))).isLt
  have ha := hframe n v hn
  change T (V.oldReceipt.guides.split.pair
    ((V.oldReceipt.memoryFrame.columns q).V n v) V.oldReceipt.guides.freshFock.vacuum) = _ at ha
  rw [← hcode a] at ha
  simp only [n, joinReceiptIndex_memory_occupation] at ha
  let U := V.oldReceipt.memory q
  change U.toContinuousLinearMap.adjoint (T (U (ket a))) = _
  rw [show T (U (ket a)) = _ from ha, map_smul, adjointIso]
  simp only [sum_apply, smul_apply, diag]
  rw [Finset.sum_eq_single a]
  · rw [mu_ket a a a, ite_eq_left rfl]
  · intro j _ hne
    rw [mu_ket j j a, ite_eq_right hne, smul_zero]
  · simp

/-- The phase-only modes with polynomial dimension can carry a logarithmic
one-particle price. Their heat-trace contribution is at most one and
their normalized mean cost vanishes for a linear population bound. -/
theorem joinPhaseLogPrice_budgets {ψ : Type} [Fintype ψ] {R C K pop : ℝ}
    (hR : Real.exp 1 ≤ R) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcard : (Fintype.card ψ : ℝ) ≤ R ^ C) (hpop : pop ≤ K * R) :
    let price := (C + 1) * Real.log R
    1 ≤ price ∧ (∑ _ : ψ, Real.exp (-price)) ≤ 1 ∧
      price * pop / R ^ 2 ≤ (2 * K * (C + 1)) * R ^ (-(1 / 2 : ℝ)) := by
  intro price
  have hR₀ : 0 < R := (Real.exp_pos _).trans_le hR
  have hlog : 1 ≤ Real.log R := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hR
  have hprice : 1 ≤ price := one_le_mul_of_one_le_of_one_le (by linarith only [hC]) hlog
  refine ⟨hprice, ?_, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ R ^ C * Real.exp (-price) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = R ^ C * R ^ (-(C + 1)) := by
        rw [Real.rpow_def_of_pos hR₀ (-(C + 1))]
        dsimp only [price]
        congr 2
        ring
      _ = R ^ (-(1 : ℝ)) := by rw [← Real.rpow_add hR₀]; ring_nf
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        ((Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hR) (by norm_num)
  · have hlogRoot : Real.log R ≤ R ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) :=
      Real.log_le_rpow_div hR₀.le (by norm_num)
    have hscale : R ^ (1 / 2 : ℝ) * R / R ^ 2 = R ^ (-(1 / 2 : ℝ)) := by
      have hm : R ^ (1 / 2 : ℝ) * R = R ^ ((1 / 2 : ℝ) + 1) := by
        rw [Real.rpow_add hR₀, Real.rpow_one]
      rw [hm, ← Real.rpow_natCast, ← Real.rpow_sub hR₀]
      norm_num
    calc
      _ ≤ price * (K * R) / R ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpop (zero_le_one.trans hprice))
          (sq_nonneg R)
      _ = ((C + 1) * K) * (Real.log R * R) / R ^ 2 := by dsimp only [price]; ring
      _ ≤ ((C + 1) * K) * ((R ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) * R) / R ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlogRoot hR₀.le)
            (mul_nonneg (by linarith only [hC]) hK)) (sq_nonneg R)
      _ = _ := by rw [← hscale]; ring

end QG.Scalar.Records
