import QG.Canonical.BlackHoles.ClockReadings
import QG.Recognition.NecessaryContinuity

/-! The passive return and both lowering maps on the actual opening's
configuration subspaces. The orthogonal complement is sent to zero. The ceiling is supplied by
the caller. Physical arrival and interference estimates belong to the
subsequent reflection comparison. -/

noncomputable section

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null
open QG.ScalarModel.BH (Barrier r)
open QG.ScalarModel.BH.IdleLaw (Bin Configuration part index resident residual dimension passiveEntry)
open QG.Recognition

namespace QG.Scalar.Evaporation

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting}
  (P : QG.Canonical.BH.IdleLaw.Opening B s)

open QG.Canonical.BH.IdleLaw (Inversion post)
open QG.Canonical.BH.IdleLaw.Configuration (accepted)

private abbrev upperBins := P.gates.slots.I P.initial

private theorem upperBins_pos {j : Bin} (hj : j ∈ upperBins P) : 0 < j.2 :=
  ((P.gates.slots.bands P.initial j).mp hj).1

private theorem word_le_index {I : Finset Bin} {ν : QG.ScalarModel.BH.IdleLaw.Word} (hν : part ν I)
    (hI : ∀ j ∈ I, 0 < j.2) (j : Bin) : ν j ≤ index ν := by
  by_cases hj : j ∈ ν.support
  · have hprice := hI j (hν hj)
    change ν j ≤ ∑ k ∈ ν.support, k.2 * ν k
    exact (Nat.le_mul_of_pos_left _ hprice).trans
      (Finset.single_le_sum (f := fun k => k.2 * ν k) (fun _ _ => Nat.zero_le _) hj)
  · rw [Finsupp.notMem_support_iff.mp hj]
    exact Nat.zero_le _

private theorem eq_word_of_restrict {I : Finset Bin} {ν σ : QG.ScalarModel.BH.IdleLaw.Word}
    (hν : part ν I) (hσ : part σ I) (h : ∀ j : I, ν j.val = σ j.val) : ν = σ := by
  ext j
  by_cases hj : j ∈ I
  · exact h ⟨j, hj⟩
  · rw [Finsupp.notMem_support_iff.mp (fun hn => hj (hν hn)),
      Finsupp.notMem_support_iff.mp (fun hn => hj (hσ hn))]

private theorem configuration_ext {t q : Configuration}
    (hRes : t.residual = q.residual) (hMark : t.mark = q.mark)
    (hRet : t.returning = q.returning) (hEsc : t.escaping = q.escaping) : t = q := by
  cases t
  cases q
  simp_all

/-- The positive physical bin prices bound every occupation by the total
ceiling. The mark is bounded by the multiplicity at its residual index. -/
theorem acceptedReturn_finite (C : ℕ) :
    {r : Configuration | accepted P r (P.gates.slots.I P.initial) C}.Finite := by
  let A := {r : Configuration // accepted P r (upperBins P) C}
  let I := upperBins P
  let D := Σ n : Fin (C+1), Fin (residual P.d I n.val) ×
    ((↑I) → Fin (C+1)) × ((↑I) → Fin (C+1))
  have hPrice : ∀ j ∈ I, 0 < j.2 := fun _ => upperBins_pos P
  let encode (t : A) : D :=
    let ht : t.val.total ≤ C := t.property.1
    have ht' : t.val.residual + index t.val.returning + index t.val.escaping ≤ C := ht
    ⟨⟨t.val.residual, by omega⟩, ⟨t.val.mark, t.property.2.2.2⟩,
      (fun j => ⟨t.val.returning j.val, by
        have h := word_le_index t.property.2.2.1 hPrice j.val
        omega⟩),
      (fun j => ⟨t.val.escaping j.val, by
        have h := word_le_index t.property.2.1 hPrice j.val
        omega⟩)⟩
  have he : Function.Injective encode := by
    intro t u h
    apply Subtype.ext
    have hRes := congrArg (fun v : D => v.1.val) h
    have hMark := congrArg (fun v : D => v.2.1.val) h
    have hRet := eq_word_of_restrict t.property.2.2.1 u.property.2.2.1
      (fun j => congrArg (fun v : D => (v.2.2.1 j).val) h)
    have hEsc := eq_word_of_restrict t.property.2.1 u.property.2.1
      (fun j => congrArg (fun v : D => (v.2.2.2 j).val) h)
    exact configuration_ext hRes hMark hRet hEsc
  let : Finite ↑{r : Configuration | accepted P r (upperBins P) C} :=
    Finite.of_injective encode he
  exact Set.toFinite _

private def returnConfigurations (C : ℕ) : Finset Configuration := (acceptedReturn_finite P C).toFinset

private theorem mem_returnConfigurations {C : ℕ} {t : Configuration} :
    t ∈ returnConfigurations P C ↔ accepted P t (upperBins P) C :=
  Set.Finite.mem_toFinset _

private theorem returnResident {C : ℕ} {t : Configuration} (ht : accepted P t (upperBins P) C) :
    resident P.d (t.residual + index t.returning) (upperBins P) t.returning t.mark := by
  refine ⟨ht.2.2.1, by omega, ?_⟩
  simpa only [Nat.add_sub_cancel] using ht.2.2.2

private theorem returnPostLegal {C : ℕ} {t : Configuration} (ht : accepted P t (upperBins P) C) :
    P.gates.slots.label (upperBins P) (t.residual + index t.returning) t.returning t.mark <
      dimension P.d (t.residual + index t.returning) ∧ ∀ j ∈ t.escaping.support, 0 < j.2 :=
  ⟨P.gates.slots.range P.initial _ _ _ (returnResident P ht), fun _ hj => upperBins_pos P (ht.2.1 hj)⟩

private def postIso (t : Configuration) (ht :
    P.gates.slots.label (upperBins P) (t.residual + index t.returning) t.returning t.mark <
      dimension P.d (t.residual + index t.returning) ∧ ∀ j ∈ t.escaping.support, 0 < j.2) :
    Iso P.walk.slot.rem P.walk.K :=
  (P.walk.body _ ⟨_, ht.1⟩).comp
    (P.walk.S.toLinearIsometry.comp (P.walk.slot.V ⟨t.escaping, ht.2⟩))

private def postMap (t : Configuration) : P.walk.slot.rem.E →L[ℂ] P.walk.K.E :=
  if ht : P.gates.slots.label (upperBins P) (t.residual + index t.returning) t.returning t.mark <
    dimension P.d (t.residual + index t.returning) ∧ ∀ j ∈ t.escaping.support, 0 < j.2 then
    (postIso P t ht).toContinuousLinearMap
  else 0

private theorem postMap_apply (t : Configuration) (v : P.walk.slot.rem.E) :
    postMap P t v = post P (upperBins P) t v := by
  dsimp only [postMap, post]
  split_ifs <;> rfl

/-- An accepted configuration has an isometric image in the actual walk. -/
theorem returnPost_inner {C : ℕ} {t : Configuration} (ht : accepted P t (P.gates.slots.I P.initial) C)
    (u v : P.walk.slot.rem.E) :
    ⟪post P (P.gates.slots.I P.initial) t u, post P (P.gates.slots.I P.initial) t v⟫_ℂ = ⟪u,v⟫_ℂ := by
  simp only [← postMap_apply, postMap, dite_eq_left (returnPostLegal P ht)]
  exact (postIso P t (returnPostLegal P ht)).inner_map_map u v

/-- Distinct accepted configurations occupy orthogonal subspaces, including
when their post-emission body levels and labels agree. -/
theorem returnPost_orthogonal {C : ℕ} {t q : Configuration}
    (ht : accepted P t (P.gates.slots.I P.initial) C) (hq : accepted P q (P.gates.slots.I P.initial) C) (hne : t ≠ q)
    (u v : P.walk.slot.rem.E) :
    ⟪post P (P.gates.slots.I P.initial) t u, post P (P.gates.slots.I P.initial) q v⟫_ℂ = 0 := by
  let m := t.residual + index t.returning
  let n := q.residual + index q.returning
  let j := P.gates.slots.label (upperBins P) m t.returning t.mark
  let k := P.gates.slots.label (upperBins P) n q.returning q.mark
  let ht' := returnPostLegal P ht
  let hq' := returnPostLegal P hq
  let alpha := P.walk.slot.V ⟨t.escaping, ht'.2⟩ u
  let beta := P.walk.slot.V ⟨q.escaping, hq'.2⟩ v
  simp only [post, dite_eq_left ht', dite_eq_left hq']
  change ⟪P.walk.body m ⟨j, ht'.1⟩ (P.walk.S alpha),
    P.walk.body n ⟨k, hq'.1⟩ (P.walk.S beta)⟫_ℂ = 0
  by_cases hBody : (m,j) = (n,k)
  · have hn : m = n := congrArg Prod.fst hBody
    have hk : j = k := congrArg Prod.snd hBody
    have hqRes : resident P.d m (upperBins P) q.returning q.mark := hn ▸ returnResident P hq
    have hlabel : P.gates.slots.label (upperBins P) m t.returning t.mark =
        P.gates.slots.label (upperBins P) m q.returning q.mark := by
      exact hk.trans (congrArg (fun l => P.gates.slots.label (upperBins P) l q.returning q.mark) hn.symm)
    obtain ⟨hRet, hMark⟩ := P.gates.slots.disjoint P.initial m _ _ _ _
      (returnResident P ht) hqRes hlabel
    have hRes : t.residual = q.residual := by
      change t.residual + index t.returning = q.residual + index q.returning at hn
      rw [hRet] at hn
      exact Nat.add_right_cancel hn
    have hEsc : t.escaping ≠ q.escaping := fun hh => hne (configuration_ext hRes hMark hRet hh)
    have hInner : ⟪alpha,beta⟫_ℂ = 0 := P.walk.slot.orthogonal _ _
      (fun he => hEsc (congrArg Subtype.val he)) _ _
    have hIndex : (⟨m, ⟨j, ht'.1⟩⟩ : Σ l, Fin (dimension P.d l)) = ⟨n, ⟨k, hq'.1⟩⟩ := by
      apply Sigma.ext hn
      exact (Fin.heq_ext_iff (congrArg (dimension P.d) hn)).mpr hk
    have hSame := congrArg (fun a : Σ l, Fin (dimension P.d l) => P.walk.body a.1 a.2) hIndex
    rw [hSame, LinearIsometry.inner_map_map, LinearIsometryEquiv.inner_map_map, hInner]
  · exact P.walk.separate m n _ _ hBody _ _

private theorem postMap_adjoint_eq_zero (t : Configuration) (v : P.walk.K.E)
    (h : ∀ u, ⟪post P (upperBins P) t u,v⟫_ℂ = 0) :
    (postMap P t).adjoint v = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [ContinuousLinearMap.adjoint_inner_right, postMap_apply]
  exact h _

private theorem postMap_adjoint_self {C : ℕ} {t : Configuration}
    (ht : accepted P t (upperBins P) C) (v : P.walk.slot.rem.E) :
    (postMap P t).adjoint (post P (upperBins P) t v) = v := by
  rw [← postMap_apply, postMap, dite_eq_left (returnPostLegal P ht)]
  exact adjointIso _ _

private def passivePost (C : ℕ) (t : Configuration) : P.walk.slot.rem.E →L[ℂ] P.walk.K.E :=
  ∑ q ∈ returnConfigurations P C, passiveEntry (F := F) (s := s) (upperBins P) q t • postMap P q

private def passiveReturn (C : ℕ) : Op P.walk.K :=
  ∑ t ∈ returnConfigurations P C, (passivePost P C t).comp (postMap P t).adjoint

private def occupation (t : Configuration) (outside : Bool) (j : Bin) : ℕ :=
  (if outside then t.escaping else t.returning) j

private theorem returnIndex_add (ν σ : QG.ScalarModel.BH.IdleLaw.Word) :
    index (ν + σ) = index ν + index σ := by
  unfold index
  exact Finsupp.sum_add_index' (fun j => Nat.mul_zero j.2) (fun j a b => Nat.mul_add j.2 a b)

/-- A passive matrix entry can be nonzero only within a fixed residual label
and fixed combined occupation in every bin. -/
theorem passiveReturn_labels {q t : Configuration}
    (h : passiveEntry (F := F) (s := s) (P.gates.slots.I P.initial) q t ≠ 0) :
    (q.residual, q.mark, q.returning + q.escaping) =
      (t.residual, t.mark, t.returning + t.escaping) := by
  unfold passiveEntry at h
  split_ifs at h with hcfg
  · exact hcfg
  · exact (h rfl).elim

/-- The passive matrix uses the same total level on the whole block. -/
theorem passiveReturn_level {q t : Configuration}
    (h : passiveEntry (F := F) (s := s) (P.gates.slots.I P.initial) q t ≠ 0) :
    q.total = t.total := by
  obtain ⟨hRes, _, hWord⟩ := Prod.mk.inj (passiveReturn_labels P h) |>.imp_right Prod.mk.inj
  have hi := congrArg index hWord
  rw [returnIndex_add, returnIndex_add] at hi
  unfold Configuration.total
  omega

private theorem returnIndex_lower_le (ν : QG.ScalarModel.BH.IdleLaw.Word) (j : Bin) :
    index (ν - Finsupp.single j 1) ≤ index ν :=
  Finsupp.sum_le_sum_index tsub_le_self (fun k _ _ _ h => Nat.mul_le_mul_left k.2 h)
    (fun k _ => Nat.mul_zero k.2)

/-- Lowering leaves the residual mark and the physical bin support valid. -/
theorem loweredReturn_accepted {C : ℕ} {t : Configuration}
    (ht : accepted P t (P.gates.slots.I P.initial) C)
    (outside : Bool) (j : Bin) :
    accepted P (t.lower outside j) (P.gates.slots.I P.initial) C := by
  have htLevel : t.residual + index t.returning + index t.escaping ≤ C := ht.1
  cases outside
  · have hle := returnIndex_lower_le t.returning j
    exact ⟨by change t.residual + index (t.returning - Finsupp.single j 1) + index t.escaping ≤ C
              omega,
      ht.2.1, Finsupp.support_tsub.trans ht.2.2.1, ht.2.2.2⟩
  · have hle := returnIndex_lower_le t.escaping j
    exact ⟨by change t.residual + index t.returning + index (t.escaping - Finsupp.single j 1) ≤ C
              omega,
      Finsupp.support_tsub.trans ht.2.1, ht.2.2.1, ht.2.2.2⟩

private theorem returnIndex_lower (ν : QG.ScalarModel.BH.IdleLaw.Word) (j : Bin) (h : ν j ≠ 0) :
    index (ν - Finsupp.single j 1) + j.2 = index ν := by
  have hSingle : index (Finsupp.single j 1) = j.2 := by
    rw [index, Finsupp.sum_single_index (h := fun (k : Bin) n => k.2 * n) (Nat.mul_zero _), Nat.mul_one]
  rw [← hSingle, ← returnIndex_add, Finsupp.sub_add_single_one_cancel h]

/-- A nonzero lowering step moves to the total level with one bin debit. -/
theorem loweredReturn_total (t : Configuration) (outside : Bool) (j : Bin)
    (h : (if outside then t.escaping else t.returning) j ≠ 0) :
    (t.lower outside j).total + j.2 = t.total := by
  cases outside
  · have hIndex := returnIndex_lower t.returning j h
    change t.residual + index (t.returning - Finsupp.single j 1) + index t.escaping + j.2 =
      t.residual + index t.returning + index t.escaping
    omega
  · have hIndex := returnIndex_lower t.escaping j h
    change t.residual + index t.returning + index (t.escaping - Finsupp.single j 1) + j.2 =
      t.residual + index t.returning + index t.escaping
    omega

private def lowerReturn (C : ℕ) (outside : Bool) (j : Bin) : Op P.walk.K :=
  ∑ t ∈ returnConfigurations P C,
    Real.sqrt (occupation t outside j) •
      (postMap P (t.lower outside j)).comp (postMap P t).adjoint

private theorem passiveReturn_hasSum {C : ℕ} {t : Configuration}
    (ht : accepted P t (upperBins P) C) (v : P.walk.slot.rem.E) :
    HasSum (fun q : Configuration =>
      if accepted P q (upperBins P) C then
        passiveEntry (F := F) (s := s) (upperBins P) q t • post P (upperBins P) q v
      else 0) (passiveReturn P C (post P (upperBins P) t v)) := by
  rw [passiveReturn, sum_apply, Finset.sum_eq_single_of_mem t ((mem_returnConfigurations P).mpr ht)]
  · rw [ContinuousLinearMap.comp_apply, postMap_adjoint_self P ht, passivePost, sum_apply]
    simp only [smul_apply, postMap_apply]
    let g (q : Configuration) : P.walk.K.E :=
      if accepted P q (upperBins P) C then
        passiveEntry (F := F) (s := s) (upperBins P) q t • post P (upperBins P) q v
      else 0
    have hsum : HasSum g (∑ q ∈ returnConfigurations P C, g q) :=
      hasSum_sum_of_ne_finset_zero (fun q hq => ite_eq_right (fun h => hq ((mem_returnConfigurations P).mpr h)))
    convert hsum using 1
    exact Finset.sum_congr rfl fun q hq => (ite_eq_left ((mem_returnConfigurations P).mp hq)).symm
  · intro q hq hne
    rw [ContinuousLinearMap.comp_apply,
      postMap_adjoint_eq_zero P _ _ (fun u => returnPost_orthogonal P
        ((mem_returnConfigurations P).mp hq) ht hne u v), map_zero]

private theorem lowerReturn_apply {C : ℕ} {t : Configuration}
    (ht : accepted P t (upperBins P) C)
    (outside : Bool) (j : Bin) (v : P.walk.slot.rem.E) :
    lowerReturn P C outside j (post P (upperBins P) t v) =
      Real.sqrt (occupation t outside j) • post P (upperBins P) (t.lower outside j) v := by
  rw [lowerReturn, sum_apply, Finset.sum_eq_single_of_mem t ((mem_returnConfigurations P).mpr ht)]
  · rw [smul_apply, ContinuousLinearMap.comp_apply, postMap_adjoint_self P ht, postMap_apply]
  · intro q hq hne
    rw [smul_apply, ContinuousLinearMap.comp_apply,
      postMap_adjoint_eq_zero P _ _ (fun u => returnPost_orthogonal P
        ((mem_returnConfigurations P).mp hq) ht hne u v), map_zero, smul_zero]

/-- Build the inversion from the actual opening with a ceiling that leaves
the required room. This uses the original passive coefficients at each
configuration's own total level. -/
def returnInversion (C : ℕ) (room : 3 * P.initial < C ∧ (C : ℝ) ≤ r s.1 ^ 4) : Inversion P where
  bins := upperBins P
  upper := rfl
  ceiling := C
  room := room
  S := passiveReturn P C
  mix t ht v := passiveReturn_hasSum P ht v
  lower := lowerReturn P C
  action t ht j _ a v := lowerReturn_apply P ht a j v
  failure v h := by
    have hzero (t : Configuration) (ht : t ∈ returnConfigurations P C) :
        (postMap P t).adjoint v = 0 :=
      postMap_adjoint_eq_zero P t v (h t ((mem_returnConfigurations P).mp ht))
    constructor
    · rw [passiveReturn, sum_apply]
      exact Finset.sum_eq_zero fun t ht => by rw [ContinuousLinearMap.comp_apply, hzero t ht, map_zero]
    · intro a j
      rw [lowerReturn, sum_apply]
      exact Finset.sum_eq_zero fun t ht => by
        rw [smul_apply, ContinuousLinearMap.comp_apply, hzero t ht, map_zero, smul_zero]

private theorem lower_injective_on_occupied (outside : Bool) (j : Bin)
    {t q : Configuration} (ht : occupation t outside j ≠ 0) (hq : occupation q outside j ≠ 0)
    (h : t.lower outside j = q.lower outside j) : t = q := by
  have hRes : t.residual = q.residual := by
    cases outside <;> simpa [Configuration.lower] using congrArg Configuration.residual h
  have hMark : t.mark = q.mark := by
    cases outside <;> simpa [Configuration.lower] using congrArg Configuration.mark h
  apply configuration_ext hRes hMark
  · cases outside
    · have hWords := congrArg (fun u : Configuration => u.returning + Finsupp.single j 1) h
      change (t.returning - Finsupp.single j 1) + Finsupp.single j 1 =
        (q.returning - Finsupp.single j 1) + Finsupp.single j 1 at hWords
      change t.returning j ≠ 0 at ht
      change q.returning j ≠ 0 at hq
      rwa [Finsupp.sub_add_single_one_cancel ht, Finsupp.sub_add_single_one_cancel hq] at hWords
    · simpa [Configuration.lower] using congrArg Configuration.returning h
  · cases outside
    · simpa [Configuration.lower] using congrArg Configuration.escaping h
    · have hWords := congrArg (fun u : Configuration => u.escaping + Finsupp.single j 1) h
      change (t.escaping - Finsupp.single j 1) + Finsupp.single j 1 =
        (q.escaping - Finsupp.single j 1) + Finsupp.single j 1 at hWords
      change t.escaping j ≠ 0 at ht
      change q.escaping j ≠ 0 at hq
      rwa [Finsupp.sub_add_single_one_cancel ht, Finsupp.sub_add_single_one_cancel hq] at hWords

private theorem occupation_le_ceiling {C : ℕ} {t : Configuration}
    (ht : accepted P t (upperBins P) C)
    (outside : Bool) (j : Bin) : occupation t outside j ≤ C := by
  have hTotal : t.residual + index t.returning + index t.escaping ≤ C := ht.1
  cases outside
  · have h := word_le_index ht.2.2.1 (fun _ => upperBins_pos P) j
    change t.returning j ≤ C
    omega
  · have h := word_le_index ht.2.1 (fun _ => upperBins_pos P) j
    change t.escaping j ≤ C
    omega

private theorem acceptedPostIso_apply {C : ℕ} {t : Configuration}
    (ht : accepted P t (upperBins P) C) (v : P.walk.slot.rem.E) :
    postIso P t (returnPostLegal P ht) v = post P (upperBins P) t v := by
  rw [← postMap_apply, postMap, dite_eq_left (returnPostLegal P ht)]
  rfl

private theorem lowerReturn_norm_le (C : ℕ) (outside : Bool) (j : Bin) :
    ‖lowerReturn P C outside j‖ ≤ Real.sqrt C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  let occupied := (returnConfigurations P C).filter fun t => occupation t outside j ≠ 0
  let ht (t : occupied) := (mem_returnConfigurations P).mp (Finset.mem_filter.mp t.property).1
  let hOcc (t : occupied) := (Finset.mem_filter.mp t.property).2
  let src (t : occupied) := postIso P t (returnPostLegal P (ht t))
  let dst (t : occupied) := postIso P (t.val.lower outside j)
    (returnPostLegal P (loweredReturn_accepted P (ht t) outside j))
  let w (t : occupied) := (src t).toContinuousLinearMap.adjoint v
  let weighted (t : occupied) := Real.sqrt (occupation t outside j) • w t
  have hSrc : OrthogonalFamily ℂ (fun _ : occupied => P.walk.slot.rem.E) src := by
    intro t q hne u v'
    rw [show src t u = _ from acceptedPostIso_apply P (ht t) u,
      show src q v' = _ from acceptedPostIso_apply P (ht q) v']
    exact returnPost_orthogonal P (ht t) (ht q) (Subtype.val_injective.ne hne) u v'
  have hDst : OrthogonalFamily ℂ (fun _ : occupied => P.walk.slot.rem.E) dst := by
    intro t q hne u v'
    rw [show dst t u = _ from acceptedPostIso_apply P (loweredReturn_accepted P (ht t) outside j) u,
      show dst q v' = _ from acceptedPostIso_apply P (loweredReturn_accepted P (ht q) outside j) v']
    exact returnPost_orthogonal P (loweredReturn_accepted P (ht t) outside j)
      (loweredReturn_accepted P (ht q) outside j)
      (fun h => hne (Subtype.ext (lower_injective_on_occupied outside j (hOcc t) (hOcc q) h))) u v'
  have hApply : lowerReturn P C outside j v = ∑ t : occupied, dst t (weighted t) := by
    rw [lowerReturn, sum_apply]
    calc
      _ = ∑ t ∈ occupied, (Real.sqrt (occupation t outside j) •
          (postMap P (t.lower outside j)).comp (postMap P t).adjoint) v := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro t hIn hOut
        have hz : occupation t outside j = 0 := by
          by_contra hn
          exact hOut (Finset.mem_filter.mpr ⟨hIn, hn⟩)
        rw [hz, Nat.cast_zero, Real.sqrt_zero, zero_smul, zero_apply]
      _ = _ := by
        rw [← Finset.sum_attach occupied]
        apply Finset.sum_congr rfl
        intro t _
        rw [smul_apply, ContinuousLinearMap.comp_apply, postMap, postMap,
          dite_eq_left (returnPostLegal P (ht t)),
          dite_eq_left (returnPostLegal P (loweredReturn_accepted P (ht t) outside j))]
        exact ((dst t).toContinuousLinearMap.map_smul_of_tower _ _).symm
  have hProj (t : occupied) : ⟪src t (w t), v⟫_ℂ = (‖w t‖ : ℂ) ^ 2 := by
    change ⟪(src t).toContinuousLinearMap (w t), v⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq_to_K _
  let projected := ∑ t : occupied, src t (w t)
  have hProjectNorm : ‖projected‖ ^ 2 = ∑ t : occupied, ‖w t‖ ^ 2 := hSrc.norm_sum w Finset.univ
  have hReal : (⟪projected,v⟫_ℂ).re = ‖projected‖ ^ 2 := by
    rw [hProjectNorm]
    simp only [projected, sum_inner, hProj, Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hProject_le : ‖projected‖ ≤ ‖v‖ := by
    have hm := (Complex.re_le_norm ⟪projected,v⟫_ℂ).trans (norm_inner_le_norm _ _)
    rw [hReal, pow_two] at hm
    by_cases hZero : ‖projected‖ = 0
    · rw [hZero]
      exact norm_nonneg _
    · exact (mul_le_mul_iff_right₀ ((norm_nonneg _).lt_of_ne' hZero)).mp hm
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [hApply, hDst.norm_sum weighted Finset.univ, mul_pow, Real.sq_sqrt hC]
  calc
    _ ≤ ∑ t : occupied, (C : ℝ) * ‖w t‖ ^ 2 := Finset.sum_le_sum fun t _ => by
      change ‖Real.sqrt (occupation t outside j) • w t‖ ^ 2 ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (occupation_le_ceiling P (ht t) outside j))
        (sq_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← hProjectNorm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hProject_le 2) hC

/-- The same polynomial ceiling controls either lowering operation in norm. -/
theorem returnInversion_lower_norm_le (C : ℕ)
    (room : 3 * P.initial < C ∧ (C : ℝ) ≤ r s.1 ^ 4) (outside : Bool) (j : Bin) :
    ‖(returnInversion P C room).lower outside j‖ ≤ Real.sqrt C := lowerReturn_norm_le P C outside j

end QG.Scalar.Evaporation
