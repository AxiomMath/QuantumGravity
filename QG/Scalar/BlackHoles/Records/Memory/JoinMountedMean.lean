import QG.Scalar.BlackHoles.Records.Memory.JoinGibbsEntropy

/-! Weighted reads and the old count ceiling on the literal join cut. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- A row price on the old string restricted to the digit addresses
installed at the join without a lattice address. -/
def oldJoinWeightedNumber (Q : Plan M A i h d ε C δ)
    (weight : OldIndex Q.radiation → ℝ) (a : OldString Q.radiation) : ℝ :=
  ∑ j ∈ (Finset.univ.map Q.oldList.fromLattice)ᶜ, weight j * (a j).val

/-- The weighted quote on the full old string splits exactly into its
dated train quote and its join-only quote. -/
theorem oldWeightedNumber_eq_lattice_add_join (Q : Plan M A i h d ε C δ)
    (weight : OldIndex Q.radiation → ℝ) (a : OldString Q.radiation) :
    (∑ j, weight j * (a j).val) =
      (∑ k : Fin Q.oldTrain.tape.n,
        weight (Q.oldList.fromLattice k) * (a (Q.oldList.fromLattice k)).val) +
      oldJoinWeightedNumber Q weight a := by
  rw [oldJoinWeightedNumber, ← Finset.sum_add_sum_compl
    (Finset.univ.map Q.oldList.fromLattice) (fun j => weight j * ((a j).val : ℝ))]
  rw [Finset.sum_map]

/-- Regard a literal join address as an address in the old list. -/
def joinOldIndex (Q : Plan M A i h d ε C δ) :
    ↥(joinOnlyPart Q) → OldIndex Q.radiation :=
  fun j => ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩

private theorem joinOldIndex_inj (Q : Plan M A i h d ε C δ) :
    Function.Injective (joinOldIndex Q) :=
  fun _ _ e => Subtype.ext (congrArg (fun j : OldIndex Q.radiation => j.val) e)

/-- The weighted digit statistic on the actual restriction has the same
value as the join-only part of the named old-string quote. -/
theorem installedJoinWeightedNumber_eq (Q : Plan M A i h d ε C δ)
    (weight : OldIndex Q.radiation → ℝ) (a : OldString Q.radiation) (π : Path Q.timing) :
    (∑ j : ↥(joinOnlyPart Q), weight (joinOldIndex Q j) *
      (cut (joinOnlyPart Q) (guideString Q.radiation π a) j).val) =
      oldJoinWeightedNumber Q weight a := by
  rw [oldJoinWeightedNumber]
  have himage : Finset.univ.image (joinOldIndex Q) =
      (Finset.univ.map Q.oldList.fromLattice)ᶜ := by
    ext j
    rw [Finset.mem_image, Finset.mem_compl, Finset.mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩ ⟨k, _, hk⟩
      apply (Finset.mem_sdiff.mp a.property).2
      exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
    · intro hj
      have hn : j.val ∉ Finset.univ.map (Q.oldList.fromLattice.trans
          (⟨Subtype.val, Subtype.val_injective⟩ : OldIndex Q.radiation ↪ Fin Q.tape.n)) := by
        rintro hm
        obtain ⟨k, hk, he⟩ := Finset.mem_map.mp hm
        exact hj ⟨k, hk, Subtype.ext he⟩
      exact ⟨⟨j.val, Finset.mem_sdiff.mpr ⟨j.property, hn⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  rw [← himage, Finset.sum_image (joinOldIndex_inj Q).injOn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show cut (joinOnlyPart Q) (guideString Q.radiation π a) j = a (joinOldIndex Q j) from
    congrFun (oldPart_guideString Q.radiation π a) (joinOldIndex Q j)]

/-- No fresh occupation enters the join-only restriction of a comparison
string. Its exact old-count cap applies without a term for fresh ports. -/
theorem installedJoinCutNumber_le_oldNumber (Q : Plan M A i h d ε C δ)
    (a : OldString Q.radiation) (π : Path Q.timing) :
    cutNumber (joinOnlyPart Q) (cut (joinOnlyPart Q) (guideString Q.radiation π a)) ≤
      oldNumber Q.radiation a := by
  unfold cutNumber oldNumber
  exact Finset.sum_le_sum_of_injOn (joinOldIndex Q) (joinOldIndex_inj Q).injOn
    (Finset.subset_univ _) (fun j _ =>
      (congrArg Fin.val (congrFun (oldPart_guideString Q.radiation π a) (joinOldIndex Q j))).le)
    (fun _ _ _ => Nat.zero_le _)

/-- On each ordinary join row the largest selected one-particle price
times the old receipt cap is a uniform ceiling for the weighted quote. -/
theorem joinOrdinaryWeightedNumber_le (V : Run Q r)
    (weight : OldIndex Q.radiation → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hweight : ∀ j : ↥(joinOnlyPart Q), weight (joinOldIndex Q j) ≤ W)
    (a : CutString (joinOnlyPart Q)) (ha : cutNumber (joinOnlyPart Q) a ≤ V.oldReceipt.cap) :
    (∑ j : ↥(joinOnlyPart Q), weight (joinOldIndex Q j) * (a j).val) ≤
      W * (V.oldReceipt.cap : ℝ) := by
  calc
    _ ≤ ∑ j : ↥(joinOnlyPart Q), W * ((a j).val : ℝ) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hweight j) (Nat.cast_nonneg _)
    _ = W * (cutNumber (joinOnlyPart Q) a : ℝ) := by rw [← Finset.mul_sum, cutNumber, Nat.cast_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha) hW

set_option maxHeartbeats 800000 in
/-- In the literal digit basis the mounted Gibbs price is precisely the
weighted sum of the installed singleton readings. The sum uses the full
charged label set. -/
theorem mountedJoinPrice_eq_singleton_reads (V : Run Q r)
    (cost : ↥(centralFinalCutLabels V (joinOnlyPart Q)) → ℝ) :
    let S := joinOnlyPart Q
    let L := centralFinalCutLabels V S
    V.read.d.read S (joinGibbsMountedPrice V (EuclideanSpace.basisFun ↥L ℂ) cost) =
      ∑ a : ↥L, (cost a : ℂ) • occupiedEffect V.occupiedRead.coords S {a.val} := by
  intro S L
  let K := V.occupiedRead.coords
  let I := occupiedIso K L
  have hsum : joinGibbsMountedPrice V (EuclideanSpace.basisFun ↥L ℂ) cost =
      ∑ j : ↥L, (cost j : ℂ) • outer (I (ket j)) (I (ket j)) := by
    apply ContinuousLinearMap.ext
    intro u
    change I.toContinuousLinearMap.adjoint.adjoint
      ((∑ j, (cost j : ℂ) • outer (ket j) (ket j)) (I.toContinuousLinearMap.adjoint u)) = _
    rw [ContinuousLinearMap.adjoint_adjoint]
    simp only [sum_apply, smul_apply, map_sum, map_smul, ScalarModel.outer, InnerProductSpace.rankOne_apply,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
    rfl
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  congr 1
  have hI : I (ket j) = K.layout S (ket j.val) := by
    change K.layout S (labelInclusion L (ket j)) = _
    rw [labelInclusion, labelIso_ket]
    rfl
  rw [hI, occupiedEffect, occupiedProjection, Finset.sum_singleton]
  congr 1
  let U := K.layout S
  have houter {H Y : Hilbert} (W : Iso H Y) (z : H.E) :
      isometry W (outer (W z) (W z)) = outer z z := by
    apply ContinuousLinearMap.ext
    intro v
    change W.toContinuousLinearMap.adjoint (outer (W z) (W z) (W v)) = _
    simp only [ScalarModel.outer, InnerProductSpace.rankOne_apply, W.inner_map_map, map_smul, adjointIso]
  have he := houter U.symm.toLinearIsometry (U (ket j.val))
  change isometry U.symm.toLinearIsometry (outer (U.symm (U (ket j.val)))
    (U.symm (U (ket j.val)))) = _ at he
  rw [LinearIsometryEquiv.symm_apply_apply] at he
  exact he.symm

/-- The full old digital occupation cutoff is the pullback of the
physical number projection through the receipt's memory code, on every
old-register vector and at every receipt date. -/
theorem oldReceipt_countCap_digits (V : Run Q r) (q : ℝ) :
    isometry (V.oldReceipt.memory q) (V.oldReceipt.guideCount.P (Set.Iic (V.oldReceipt.cap : ℝ))) =
      occupiedProjection (occupations Q.radiation.old V.oldReceipt.cap) := by
  let S := V.oldReceipt.guideCount
  let U := V.oldReceipt.memory q
  let D := Set.Iic (V.oldReceipt.cap : ℝ)
  apply onTotal (ket_total (OldString Q.radiation))
  intro a
  let E : Set ℝ := {(oldNumber Q.radiation a : ℝ)}
  have hD : MeasurableSet D := measurableSet_Iic
  have hE : MeasurableSet E := measurableSet_singleton _
  have heigen : S.P E (U (ket a)) = U (ket a) := V.oldReceipt.occupations q a
  have hprod := S.inter D E hD hE
  rw [occupiedProjection_ket]
  change U.toContinuousLinearMap.adjoint (S.P D (U (ket a))) = _
  by_cases ha : oldNumber Q.radiation a ≤ V.oldReceipt.cap
  · have hED : E ⊆ D := by
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst y
      change (oldNumber Q.radiation a : ℝ) ≤ (V.oldReceipt.cap : ℝ)
      exact Nat.cast_le.mpr ha
    rw [Set.inter_eq_right.mpr hED] at hprod
    have hfix := congrArg (fun T : Op V.line.guides => T (U (ket a))) hprod
    rw [mul_apply_eq_comp, heigen] at hfix
    have ha' : a ∈ occupations Q.radiation.old V.oldReceipt.cap :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    rw [ite_eq_left ha', ← hfix, adjointIso]
  · have hED : D ∩ E = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro y ⟨hyD, hyE⟩
      rw [Set.mem_singleton_iff] at hyE
      subst y
      change (oldNumber Q.radiation a : ℝ) ≤ (V.oldReceipt.cap : ℝ) at hyD
      exact ha (Nat.cast_le.mp hyD)
    rw [hED] at hprod
    have hz : S.P ∅ (U (ket a)) = 0 := (lawZero S MeasurableSet.empty _).mp MeasureTheory.measure_empty
    have hzero := congrArg (fun T : Op V.line.guides => T (U (ket a))) hprod
    rw [mul_apply_eq_comp, heigen, hz] at hzero
    have ha' : a ∉ occupations Q.radiation.old V.oldReceipt.cap :=
      fun hm => ha (Finset.mem_filter.mp hm).2
    rw [ite_eq_right ha', ← hzero, map_zero]

/-- The centered comparison lies in the literal join cap if the receipt's
old-number projection fixes the admitted old columns. -/
theorem centered_join_countCap (V : Run Q r) (hcap : CentralOldSupport V)
    {ρ : State Letters} {τ : State Q.tape.H} (hτ : Reduced (V.inverse.read 0) ρ τ) :
    τ.read (occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
      (occupations (joinOnlyPart Q) V.oldReceipt.cap)) = 1 := by
  let S := joinOnlyPart Q
  let T := occupiedEffect V.occupiedRead.coords S (occupations S V.oldReceipt.cap)
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  have hfix (v : Letters.E) :
      V.inverse.divide.left.pull T (V.inverse.transfer 0 v) = V.inverse.transfer 0 v := by
    rw [V.inverse.coherent]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun l _ => ?_
    by_cases hπ : probability Q.timing π = 0
    · rw [loaded_amplitude_eq_zero Q.timing Q.load hR r π hπ v 0 j (Finset.mem_range.mp hj) l,
        zero_smul, zero_smul]
    · congr 1
      rw [V.inverse.divide.first]
      congr 1
      rw [central_zero_guide_expand, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul]
      by_cases ha : oldNumber Q.radiation a ≤ V.oldReceipt.cap
      · have hs : cut S (guideString Q.radiation π a) ∈ occupations S V.oldReceipt.cap :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (installedJoinCutNumber_le_oldNumber Q a π).trans ha⟩
        rw [show T (ket (guideString Q.radiation π a)) = ket (guideString Q.radiation π a) from
          (cut_occupiedEffect_ket V.occupiedRead.coords S _ _).trans (ite_eq_left hs)]
      · rw [hcap l a (lt_of_not_ge ha), zero_smul, zero_smul]
  change τ.read T = 1
  rw [hτ, show V.inverse.read 0 T = 1 from ?_, readOne]
  apply ContinuousLinearMap.ext
  intro v
  change (V.inverse.transfer 0).toContinuousLinearMap.adjoint
    (V.inverse.divide.left.pull T (V.inverse.transfer 0 v)) = v
  rw [hfix, adjointIso]

/-- The complement of the old count cap is a bounded effect on the
literal installed tape. Its installed probability costs only the
complete comparison if the centered old columns satisfy the cap. -/
theorem installed_join_countOverflow_le (V : Run Q r) (hc : V.charge ε)
    (hcap : CentralOldSupport V) {ρ : State Letters} {ν : State Q.tape.H}
    (hν : Reduced V.read.record.pull ρ ν) :
    (ν.read (1 - occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
      (occupations (joinOnlyPart Q) V.oldReceipt.cap))).re ≤ R ^ (-15/8 + ε) := by
  let S := joinOnlyPart Q
  let T := occupiedEffect V.occupiedRead.coords S (occupations S V.oldReceipt.cap)
  have hT : IsStarProjection T := by
    rw [show T = occupiedEffect V.occupiedRead.coords S (occupations S V.oldReceipt.cap) from rfl,
      occupiedEffect_eq]
    exact split_left_projection (V.read.d.split S) (projector_star _)
  let D := process V.inverse.divide.left (V.inverse.transfer 0)
  obtain ⟨τ, hτ⟩ := channelState D ρ
  have hτ' : Reduced (V.inverse.read 0) ρ τ := fun X => (hτ X).symm
  have hcenter : (ρ.read (V.inverse.read 0 (1 - T))).re ≤ 0 := by
    rw [← hτ' (1 - T)]
    change ((readFunctional τ) (1 - T)).re ≤ 0
    rw [map_sub]
    change (τ.read 1 - τ.read T).re ≤ 0
    rw [readOne, show τ.read T = 1 from centered_join_countCap V hcap hτ']
    simp
  obtain ⟨_, _, _, _, _, _, _, _, _, he, _⟩ := hc
  have h := read_test_le_of_complete_error he ρ (1 - T) (hT.one_sub.norm_le _) hcenter
  rw [← hν (1 - T), zero_add] at h
  exact h

/-- A count excess on the join-only cut is already a count excess on the
full old record. This comparison of the mounted effects holds in every
tape state. -/
theorem join_countOverflow_read_le_old (V : Run Q r) (τ : State Q.tape.H) :
    (τ.read (1 - occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
      (occupations (joinOnlyPart Q) V.oldReceipt.cap))).re ≤
    (τ.read (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
      (occupations Q.radiation.old V.oldReceipt.cap))).re := by
  let S := joinOnlyPart Q
  let O := Q.radiation.old
  let K := V.occupiedRead.coords
  let T := occupiedEffect K S (occupations S V.oldReceipt.cap)
  let X := occupiedEffect K O (occupations O V.oldReceipt.cap)
  have hT : IsStarProjection T := by
    dsimp only [T]
    rw [occupiedEffect_eq]
    exact split_left_projection (V.read.d.split S) (projector_star _)
  have hX : IsStarProjection X := by
    dsimp only [X]
    rw [occupiedEffect_eq]
    exact split_left_projection (V.read.d.split O) (projector_star _)
  have hprod : T * X = X := by
    apply onTotal (ket_total Q.tape.String)
    intro s
    change (T * X) (ket s) = X (ket s)
    rw [mul_apply_eq_comp, show X (ket s) = _ from cut_occupiedEffect_ket K O _ s]
    by_cases ho : cut O s ∈ occupations O V.oldReceipt.cap
    · have hn : cutNumber S (cut S s) ≤ cutNumber O (cut O s) := by
        change (∑ j : ↥S, (s j.val).val) ≤ ∑ j : ↥O, (s j.val).val
        rw [Finset.sum_coe_sort S (fun j => (s j).val), Finset.sum_coe_sort O (fun j => (s j).val)]
        exact Finset.sum_le_sum_of_subset (Finset.sdiff_subset : S ⊆ O)
      have hs : cut S s ∈ occupations S V.oldReceipt.cap :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.trans (Finset.mem_filter.mp ho).2⟩
      rw [ite_eq_left ho, show T (ket s) = _ from cut_occupiedEffect_ket K S _ s, ite_eq_left hs]
    · rw [ite_eq_right ho, map_zero]
  have hsub := hX.sub_of_mul_eq_right hT hprod
  have hp : 0 ≤ (τ.read (T - X)).re := by
    refine HasSum.nonneg (fun j => ?_) (Complex.hasSum_re (readSum τ (T - X)))
    change 0 ≤ (ev (τ.vec j) (T - X)).re
    rw [projectionEv hsub, Complex.ofReal_re]
    exact sq_nonneg _
  change 0 ≤ ((readFunctional τ) (T - X)).re at hp
  rw [map_sub, Complex.sub_re] at hp
  change ((readFunctional τ) (1 - T)).re ≤ ((readFunctional τ) (1 - X)).re
  rw [map_sub, map_sub, Complex.sub_re, Complex.sub_re]
  exact sub_le_sub_left (sub_nonneg.mp hp) _

/-- A quantitative full-old rejection estimate suffices for the installed
join excess. This form admits the rapid-loss cutoff used in Book V. -/
theorem installed_join_countOverflow_le_of_old_tail (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν) {e : ℝ}
    (hold : (ρ.read (V.inverse.read 0
      (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
        (occupations Q.radiation.old V.oldReceipt.cap)))).re ≤ e) :
    (ν.read (1 - occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
      (occupations (joinOnlyPart Q) V.oldReceipt.cap))).re ≤ e + R ^ (-15/8 + ε) := by
  let S := joinOnlyPart Q
  let T := occupiedEffect V.occupiedRead.coords S (occupations S V.oldReceipt.cap)
  have hT : IsStarProjection T := by
    dsimp only [T]
    rw [occupiedEffect_eq]
    exact split_left_projection (V.read.d.split S) (projector_star _)
  let D := process V.inverse.divide.left (V.inverse.transfer 0)
  obtain ⟨τ, hτ⟩ := channelState D ρ
  have hτ' : Reduced (V.inverse.read 0) ρ τ := fun X => (hτ X).symm
  have hcenter := join_countOverflow_read_le_old V τ
  rw [hτ', hτ'] at hcenter
  obtain ⟨_, _, _, _, _, _, _, _, _, he, _⟩ := hc
  have h := read_test_le_of_complete_error he ρ (1 - T) (hT.one_sub.norm_le _) (hcenter.trans hold)
  rw [← hν (1 - T)] at h
  exact h

/-- The overflow read acts on the literal digit string by its actual
join count. It is insensitive to the fresh symbols. -/
theorem join_countOverflow_effect_ket (V : Run Q r) (s : Q.tape.String) :
    (1 - occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
      (occupations (joinOnlyPart Q) V.oldReceipt.cap)) (ket s) =
      if V.oldReceipt.cap < cutNumber (joinOnlyPart Q) (cut (joinOnlyPart Q) s)
      then ket s else 0 := by
  rw [sub_apply, one_apply_eq_self, cut_occupiedEffect_ket]
  simp only [occupations, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hcap : cutNumber (joinOnlyPart Q) (cut (joinOnlyPart Q) s) ≤ V.oldReceipt.cap
  · simp [hcap, not_lt_of_ge hcap]
  · simp [hcap, lt_of_not_ge hcap]

/-- A common log price for count-excess flags. The denominator in the
partition charges even unused flags when their count is only bounded. -/
def joinCountOverflowQuote (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1)

/-- The actual charged labels whose literal join count exceeds the cap in
the old receipt. -/
def joinCountOverflowLabels (V : Run Q r) : Finset (CutString (joinOnlyPart Q)) :=
  (centralFinalCutLabels V (joinOnlyPart Q)).filter
    fun a => V.oldReceipt.cap < cutNumber (joinOnlyPart Q) a

theorem joinCountOverflow_partition_le {φ : Type} [Fintype φ] {n : ℕ}
    (hn : Fintype.card φ ≤ n) {β : ℝ} (hβ : 1 ≤ β) :
    (∑ _ : φ, Real.exp (-(β * joinCountOverflowQuote n))) ≤ 1 := by
  have hq : 0 ≤ joinCountOverflowQuote n := by
    unfold joinCountOverflowQuote
    exact Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hweight : Real.exp (-(β * joinCountOverflowQuote n)) ≤
      Real.exp (-(joinCountOverflowQuote n)) :=
    Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_left hq hβ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    _ ≤ (n : ℝ) * Real.exp (-(joinCountOverflowQuote n)) :=
      mul_le_mul (Nat.cast_le.mpr hn) hweight (Real.exp_nonneg _) (Nat.cast_nonneg _)
    _ = (n : ℝ) / ((n : ℝ) + 1) := by
      rw [joinCountOverflowQuote, Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)

/-- The actual expected flag price is bounded with no price assumption
on the distribution of the individual excess strings. Count-deficient
aliases are ordinary occupation rows for this particular test. -/
theorem installed_join_countOverflow_quote_le (V : Run Q r) (hc : V.charge ε)
    (hcap : CentralOldSupport V) {ρ : State Letters} {ν : State Q.tape.H}
    (hν : Reduced V.read.record.pull ρ ν) (n : ℕ) :
    (ν.read ((joinCountOverflowQuote n : ℂ) •
      (1 - occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
        (occupations (joinOnlyPart Q) V.oldReceipt.cap)))).re ≤
      joinCountOverflowQuote n * R ^ (-15/8 + ε) := by
  rw [readScale, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (installed_join_countOverflow_le V hc hcap hν)
    (show 0 ≤ Real.log ((n : ℝ) + 1) from
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))

/-- The same actual flag statistic accepts a quantitative full-old
centered Born estimate. -/
theorem installed_join_countOverflow_quote_le_of_old_tail (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν) {e : ℝ}
    (hold : (ρ.read (V.inverse.read 0
      (1 - occupiedEffect V.occupiedRead.coords Q.radiation.old
        (occupations Q.radiation.old V.oldReceipt.cap)))).re ≤ e) (n : ℕ) :
    (ν.read ((joinCountOverflowQuote n : ℂ) •
      (1 - occupiedEffect V.occupiedRead.coords (joinOnlyPart Q)
        (occupations (joinOnlyPart Q) V.oldReceipt.cap)))).re ≤
      joinCountOverflowQuote n * (e + R ^ (-15/8 + ε)) := by
  rw [readScale, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (installed_join_countOverflow_le_of_old_tail V hc hν hold)
    (show 0 ≤ Real.log ((n : ℝ) + 1) from
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))

/-- The actual charged count-excess rows have partition correction at
most `log 2`. Their normalized expected price decays as `R^(-3/2)`
at fixed mesh, refinement and starting mass bound. -/
theorem installed_join_countOverflow_budget (V : Run Q r) (hc : V.charge ε)
    (hcap : CentralOldSupport V) {ρ : State Letters} {ν : State Q.tape.H}
    (hν : Reduced V.read.record.pull ρ ν)
    (U : Refinement) (hU : Q.uniform U) (hR : 1 ≤ R) (hε : ε ≤ 1 / 8)
    {M₀ : ℝ} (hM : 0 ≤ M₀) (hstart : massLevel d R Q.start / R ≤ M₀)
    {β : ℝ} (hβ : 1 ≤ β) :
    let S := joinOnlyPart Q
    let L := centralFinalCutLabels V S
    let q := joinCountOverflowQuote L.card
    Real.log (1 + ∑ _ : ↥(joinCountOverflowLabels V), Real.exp (-(β * q))) ≤ Real.log 2 ∧
    (ν.read ((q : ℂ) •
      (1 - occupiedEffect V.occupiedRead.coords S (occupations S V.oldReceipt.cap)))).re / R ^ 2 ≤
      ((U.bound + M₀ / d.δ) * (Real.log (U.bound + 1) + 8 * U.bound) + 3 * Real.log 2) *
        R ^ (-(3 / 2 : ℝ)) := by
  intro S L q
  let D := (U.bound + M₀ / d.δ) * (Real.log (U.bound + 1) + 8 * U.bound) + 2 * Real.log 2
  have hφ : Fintype.card ↥(joinCountOverflowLabels V) ≤ L.card := by
    rw [Fintype.card_coe]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hR₀ := zero_lt_one.trans_le hR
  have hpsum := joinCountOverflow_partition_le hφ hβ
  have hnonneg : 0 ≤ ∑ _ : ↥(joinCountOverflowLabels V), Real.exp (-(β * q)) :=
    Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  refine ⟨Real.log_le_log (by positivity) (by linarith only [hpsum]), ?_⟩
  have hL : 1 ≤ (L.card : ℝ) := by
    let a := cut S (zeroTapeString Q.tape)
    have ha : a ∈ L := by
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp [a, cutNumber, Canonical.BodyLaunch.cut, zeroTapeString]
    exact_mod_cast Finset.card_pos.mpr (⟨a, ha⟩ : L.Nonempty)
  have hquote : q ≤ Real.log 2 + Real.log (L.card : ℝ) := by
    change Real.log ((L.card : ℝ) + 1) ≤ _
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (zero_lt_one.trans_le hL).ne']
    exact Real.log_le_log (by positivity) (by linarith only [hL])
  have hpow : 1 ≤ R ^ (9 / 4 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hqrank : q ≤ (D + Real.log 2) * R ^ (9 / 4 : ℝ) := by
    have hLrank := centralFinalCutLabels_log_rank V S U hU hc hR hε hM hstart
    rw [add_mul, add_comm]
    exact hquote.trans (add_le_add (le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) hpow) hLrank)
  have hclk : R ^ (-15 / 8 + ε) ≤ R ^ (-(7 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith only [hε])
  have hq : 0 ≤ q := by
    change 0 ≤ Real.log ((L.card : ℝ) + 1)
    exact Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hrate : R ^ (9 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) / R ^ 2 = R ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hR₀, ← Real.rpow_natCast, ← Real.rpow_sub hR₀]
    norm_num
  have hquoteMean := installed_join_countOverflow_quote_le V hc hcap hν L.card
  calc
    _ ≤ q * R ^ (-15/8 + ε) / R ^ 2 := div_le_div_of_nonneg_right hquoteMean (sq_nonneg R)
    _ ≤ q * R ^ (-(7 / 4 : ℝ)) / R ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hclk hq) (sq_nonneg R)
    _ ≤ (D + Real.log 2) * R ^ (9 / 4 : ℝ) * R ^ (-(7 / 4 : ℝ)) / R ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hqrank (Real.rpow_nonneg hR₀.le _)) (sq_nonneg R)
    _ = _ := by rw [mul_assoc, mul_div_assoc, hrate]; dsimp only [D]; ring

/-- Any bounded mounted weighted statistic transfers with its full operator
norm as the coefficient of the complete comparison error. -/
theorem mountedJoinWeightedMean_le (V : Run Q r) (hc : V.charge ε)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    (T : Op (V.read.d.H (joinOnlyPart Q))) {M m : ℝ} (hM : 0 < M) (hnorm : ‖T‖ ≤ M)
    (hmean : (ρ.read (V.inverse.read 0 (V.read.d.read (joinOnlyPart Q) T))).re ≤ m) :
    (ν.read (V.read.d.read (joinOnlyPart Q) T)).re ≤ m + M * R ^ (-15/8 + ε) := by
  let S := joinOnlyPart Q
  have he := run_subcut_centered_error V hc S
  obtain ⟨A, B, heq, hAB⟩ := he
  obtain ⟨τ, hτ⟩ := channelState B ρ
  have hτ' : Reduced (V.inverse.read 0 ∘ V.read.d.read S) ρ τ :=
    fun X => (hτ X).symm.trans (congrArg ρ.read (heq X).2.symm)
  obtain ⟨σ, hσ⟩ := channelState (V.read.d.split S).left ν
  have hσ' : Reduced (V.read.d.read S) ν σ := fun X => (hσ X).symm
  have hσ'' : Reduced (V.read.record.pull ∘ V.read.d.read S) ρ σ :=
    fun X => (hσ' X).trans (hν _)
  have hd := predual_of_error
    (show ErrorLE (V.read.record.pull ∘ V.read.d.read S) (V.inverse.read 0 ∘ V.read.d.read S)
      (R ^ (-15/8 + ε)) from ⟨A, B, heq, hAB⟩) (Set.mem_univ ρ) hσ'' hτ'
  have hn := (predualBound σ τ hM hnorm).trans (mul_le_mul_of_nonneg_left hd hM.le)
  have hread := (Complex.re_le_norm (σ.read T - τ.read T)).trans hn
  rw [Complex.sub_re, hσ' T, hτ' T] at hread
  change _ - (ρ.read (V.inverse.read 0 (V.read.d.read S T))).re ≤ _ at hread
  linarith only [hmean, hread]

end QG.Scalar.Records
