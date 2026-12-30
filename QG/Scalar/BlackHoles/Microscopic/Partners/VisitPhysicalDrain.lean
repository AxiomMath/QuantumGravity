import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitDrain
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Finite-level escape for the physical contact and copied Fock shift. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace ENNReal Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private visitSlotSpace_mono visitEmpty_adjoint_coord from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

variable {s : IdleLaw.Setting} {F : Barrier} {c : Constants} (x : Realized c)
  (H : Harmonics) (d : Mesh s) (hs : 0 < spacing s) (g : Gates F d)

private abbrev BodySpace := visitHilbert d x.H

private abbrev coord (i : VisitBodyIndex d) : (BodySpace x d).E →L[ℂ] x.H.E :=
  lp.evalCLM ℂ (fun _ : VisitBodyIndex d => x.H.E) 2 i

private def levelMatrix (m : ℕ) (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) :
    Op (BodySpace x d) :=
  ∑ i, (visitBody d x.H m i).toContinuousLinearMap.comp (∑ j, A i j • coord x d ⟨m, j⟩)

private theorem levelMatrix_sum (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) (v : (BodySpace x d).E) :
    levelMatrix x d m A v = ∑ i, visitBody d x.H m i (∑ j, A i j • v ⟨m, j⟩) := by
  simp only [levelMatrix, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply]
  rfl

@[simp] private theorem levelMatrix_same (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (v : (BodySpace x d).E) (i : Fin (dimension d m)) :
    levelMatrix x d m A v ⟨m, i⟩ = ∑ j, A i j • v ⟨m, j⟩ := by
  rw [levelMatrix_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [visitBody_apply, lp.single_apply_self]
  · intro j _ hj
    rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun h => hj (by
      have he := Sigma.mk.inj_iff.mp h
      exact (eq_of_heq he.2).symm))]
  · simp

@[simp] private theorem levelMatrix_other (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ)
    (v : (BodySpace x d).E) (i : VisitBodyIndex d) (hi : i.1 ≠ m) :
    levelMatrix x d m A v i = 0 := by
  rw [levelMatrix_sum, lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ => by
    rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun h => hi (congrArg Sigma.fst h))]

private abbrev levelProjection (m : ℕ) : Op (BodySpace x d) := levelMatrix x d m 1

@[simp] private theorem levelProjection_same (m : ℕ) (v : (BodySpace x d).E)
    (i : Fin (dimension d m)) : levelProjection x d m v ⟨m, i⟩ = v ⟨m, i⟩ := by
  rw [levelMatrix_same, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [Matrix.one_apply_ne hj.symm, zero_smul]
  · simp

private theorem levelProjection_contract (m : ℕ) (v : (BodySpace x d).E) :
    ‖levelProjection x d m v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  rintro ⟨j, i⟩
  by_cases h : j = m
  · subst j
    rw [levelProjection_same]
  · rw [levelMatrix_other x d m 1 v ⟨j, i⟩ h, norm_zero]
    exact norm_nonneg _

private theorem levelMatrix_mul (m : ℕ) (A B : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) :
    levelMatrix x d m A * levelMatrix x d m B = levelMatrix x d m (A * B) := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  change levelMatrix x d m A (levelMatrix x d m B v) i = levelMatrix x d m (A * B) v i
  rcases i with ⟨j, i⟩
  by_cases h : j = m
  · subst j
    rw [levelMatrix_same, levelMatrix_same]
    calc
      _ = ∑ j : Fin (dimension d m), ∑ k : Fin (dimension d m),
          (A i j * B j k) • v ⟨m, k⟩ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [levelMatrix_same, Finset.smul_sum]
        simp only [smul_smul]
      _ = ∑ k : Fin (dimension d m), ∑ j : Fin (dimension d m),
          (A i j * B j k) • v ⟨m, k⟩ := Finset.sum_comm
      _ = _ := by simp only [Matrix.mul_apply, Finset.sum_smul]
  · rw [levelMatrix_other x d m A _ _ h, levelMatrix_other x d m (A * B) _ _ h]

private theorem levelMatrix_shift (m : ℕ) (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) :
    Commute (levelMatrix x d m A) (unitaryOp (visitFreeLift d (visitFree d x))) := by
  change _ = _
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext i
  change levelMatrix x d m A (visitFreeLift d (visitFree d x) v) i =
    visitFree d x (levelMatrix x d m A v i)
  rcases i with ⟨j, i⟩
  by_cases h : j = m
  · subst j
    rw [levelMatrix_same, levelMatrix_same]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul]
    rfl
  · rw [levelMatrix_other x d m A _ _ h, levelMatrix_other x d m A _ _ h, map_zero]

private theorem norm_matrix_entry {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := EuclideanSpace.single j 1
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single]
  have h : (Matrix.toEuclideanCLM (𝕜 := ℂ) A e).ofLp i = A i j := by
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← h, ← Matrix.l2_opNorm_toEuclideanCLM]
  exact (PiLp.norm_apply_le _ _).trans ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [he, mul_one]))

private theorem levelMatrix_norm (m : ℕ)
    (A : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ) :
    ‖levelMatrix x d m A‖ ≤ (dimension d m : ℝ) ^ 2 * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [levelMatrix_sum]
  calc
    _ ≤ ∑ i : Fin (dimension d m), ∑ j : Fin (dimension d m), ‖A i j‖ * ‖v ⟨m, j⟩‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [(visitBody d x.H m i).norm_map]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => norm_smul _ _)
    _ ≤ ∑ _i : Fin (dimension d m), ∑ _j : Fin (dimension d m), ‖A‖ * ‖v‖ := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul (norm_matrix_entry A i j) (lp.norm_apply_le_norm (by norm_num) v ⟨m, j⟩)
          (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The literal one-step same-level vacuum coefficient matrix. -/
def visitVacuumMatrix (m : ℕ) : Matrix (Fin (dimension d m)) (Fin (dimension d m)) ℂ :=
  fun i j => g.C (m, i.val, 0) (m, j.val, 0)

private abbrev copiedShift : Op (BodySpace x d) := unitaryOp (visitFreeLift d (visitFree d x))

private def visitLevelZero (m : ℕ) : Op (BodySpace x d) :=
  copiedShift x d * levelMatrix x d m (visitVacuumMatrix d g m)

private theorem copiedShift_pow_contract (n : ℕ) (v : (BodySpace x d).E) :
    ‖(copiedShift x d ^ n) v‖ = ‖v‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact ((visitFreeLift d (visitFree d x)).norm_map _).trans ih

private theorem visitLevelZero_power_decay (m : ℕ)
    (hA : Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ‖visitLevelZero x d g m ^ n‖) atTop (𝓝 0) := by
  let A := visitVacuumMatrix d g m
  have hp (n : ℕ) : levelMatrix x d m A ^ (n + 1) = levelMatrix x d m (A ^ (n + 1)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' A, ih, levelMatrix_mul]
  refine squeeze_zero' (g := fun n => (dimension d m : ℝ) ^ 2 * ‖A ^ n‖)
    (Eventually.of_forall fun n => norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change ‖(copiedShift x d * levelMatrix x d m A) ^ (k + 1)‖ ≤
      (dimension d m : ℝ) ^ 2 * ‖A ^ (k + 1)‖
    rw [(levelMatrix_shift x d m A).symm.mul_pow, hp]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [mul_apply_eq_comp, copiedShift_pow_contract]
    exact ((levelMatrix x d m (A ^ (k + 1))).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (levelMatrix_norm x d m _) (norm_nonneg _))
  · simpa only [mul_zero] using hA.const_mul ((dimension d m : ℝ) ^ 2)


private abbrev Slot := visitPhysicalSlot x H d hs

private theorem slotColumns_total :
    Total (fun t : VisitSlotWord × (Slot x H d hs).rem.E => (Slot x H d hs).V t.1 t.2) := by
  apply (totalSpan _).mpr
  apply (Slot x H d hs).total.mono
  apply Submodule.span_mono
  intro z hz
  obtain ⟨ν, u, rfl⟩ := Set.mem_iUnion.mp hz
  exact ⟨(ν, u), rfl⟩

private theorem slotWord_index_pos {ν : VisitSlotWord} (hn : ν ≠ visitVacuumWord) :
    0 < index ν.val := by
  have hne : ν.val ≠ 0 := fun he => hn (Subtype.ext he)
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr
    (fun he => hne (Finsupp.support_eq_empty.mp he))
  have hpos : 0 < b.2 * ν.val b :=
    Nat.mul_pos (ν.property b hb) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb))
  exact hpos.trans_le (Finset.single_le_sum (f := fun j => j.2 * ν.val j)
    (fun _ _ => Nat.zero_le _) hb)

private theorem vacuumCharge (m : ℕ) (j : Fin (dimension d m)) :
    acceptable d m (m, j.val, 0) := by
  exact ⟨by simp [index], j.isLt, by simp⟩

private theorem visitContact_vacuum_coordinate (m l : ℕ) (i : Fin (dimension d m))
    (j : Fin (dimension d l)) (hl : l ≤ m) (u : (Slot x H d hs).rem.E) :
    (visitContact g (Slot x H d hs)
      (visitBody d x.H l j ((Slot x H d hs).V visitVacuumWord u))) ⟨m, i⟩ =
      g.C (m, i.val, 0) (l, j.val, 0) • ((Slot x H d hs).V visitVacuumWord u) := by
  apply eqByTotal (slotColumns_total x H d hs)
  rintro ⟨ν, w⟩
  let V := (Slot x H d hs).V
  let C := visitContact g (Slot x H d hs)
  have he := visitContact_matrix g (Slot x H d hs) m l i j ν visitVacuumWord w u
  rw [visitBody_apply d x.H m i, lp.inner_single_left] at he
  change ⟪V ν w, C (visitBody d x.H l j (V visitVacuumWord u)) ⟨m, i⟩⟫_ℂ =
    ⟪V ν w, g.C (m, i.val, 0) (l, j.val, 0) • V visitVacuumWord u⟫_ℂ
  rw [he, inner_smul_right]
  by_cases hv : ν = visitVacuumWord
  · subst ν
    rw [(V visitVacuumWord).inner_map_map]
  · have hc : g.C (m, i.val, ν.val) (l, j.val, 0) = 0 := by
      by_contra hn
      have ha := (g.charge l _ (vacuumCharge d l j) _ hn).1
      change m + index ν.val = l at ha
      have hp := slotWord_index_pos hv
      omega
    rw [hc, (Slot x H d hs).orthogonal _ _ hv, zero_mul, mul_zero]

private theorem visitStep_vacuum_coordinate (m l : ℕ) (i : Fin (dimension d m))
    (j : Fin (dimension d l)) (hl : l ≤ m) {w : x.H.E}
    (hw : w ∈ visitSlotSpace x H d (· ≠ 0)) :
    (visitStep x H d hs g (visitBody d x.H l j w)) ⟨m, i⟩ =
      g.C (m, i.val, 0) (l, j.val, 0) • visitFree d x w := by
  change w ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hw
  rw [← visitSlotSpace_vacuum x H d hs] at hw
  obtain ⟨u, rfl⟩ := hw
  change visitFree d x ((visitContact g (Slot x H d hs)
    (visitBody d x.H l j ((Slot x H d hs).V visitVacuumWord u))) ⟨m, i⟩) = _
  rw [visitContact_vacuum_coordinate x H d hs g m l i j hl, map_smul]

private theorem levelProjection_sum (l : ℕ) (v : (BodySpace x d).E) :
    levelProjection x d l v = ∑ j, visitBody d x.H l j (v ⟨l, j⟩) := by
  rw [levelMatrix_sum]
  congr 1
  funext j
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj
    rw [Matrix.one_apply_ne hj.symm, zero_smul]
  · simp

private theorem visitStep_past_level_same (m : ℕ) {v : (BodySpace x d).E}
    (hv : v ∈ visitBodySpace x H d (1 ≤ ·)) :
    levelProjection x d m (visitStep x H d hs g (levelProjection x d m v)) =
      visitLevelZero x d g m (levelProjection x d m v) := by
  apply lp.ext
  funext i
  rcases i with ⟨l, i⟩
  change levelProjection x d m (visitStep x H d hs g (levelProjection x d m v)) ⟨l, i⟩ =
    visitFree d x (levelMatrix x d m (visitVacuumMatrix d g m)
      (levelProjection x d m v) ⟨l, i⟩)
  by_cases hl : l = m
  · subst l
    rw [levelProjection_same, levelMatrix_same]
    rw [map_sum]
    have hsum :
        (∑ j : Fin (dimension d m), visitFree d x
          (visitVacuumMatrix d g m i j • (levelProjection x d m v) ⟨m, j⟩)) =
        ∑ j : Fin (dimension d m), visitVacuumMatrix d g m i j • visitFree d x (v ⟨m, j⟩) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [levelProjection_same, map_smul]
    rw [hsum, levelProjection_sum, map_sum, lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact visitStep_vacuum_coordinate x H d hs g m m i j le_rfl
      (visitSlotSpace_mono x H d (fun n hn => by omega) (hv ⟨m, j⟩))
  · rw [levelMatrix_other x d m 1 _ _ hl, levelMatrix_other x d m _ _ _ hl, map_zero]

private theorem visitStep_past_level_up (m l : ℕ) (hl : l < m) {v : (BodySpace x d).E}
    (hv : v ∈ visitBodySpace x H d (1 ≤ ·)) :
    levelProjection x d m (visitStep x H d hs g (levelProjection x d l v)) = 0 := by
  apply lp.ext
  funext i
  rcases i with ⟨k, i⟩
  by_cases hk : k = m
  · subst k
    rw [levelProjection_same, levelProjection_sum, map_sum, lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [visitStep_vacuum_coordinate x H d hs g m l i j hl.le
      (visitSlotSpace_mono x H d (fun n hn => by omega) (hv ⟨l, j⟩))]
    have hc : g.C (m, i.val, 0) (l, j.val, 0) = 0 := by
      by_contra hn
      have ha := (g.charge l _ (vacuumCharge d l j) _ hn).1
      change m + index 0 = l at ha
      omega
    rw [hc, zero_smul]
  · rw [levelMatrix_other x d m 1 _ _ hk]
    rfl

private theorem sum_levelProjection (M : ℕ) {v : (BodySpace x d).E}
    (hv : ∀ i : VisitBodyIndex d, M < i.1 → v i = 0) :
    (∑ l ∈ Finset.range (M + 1), levelProjection x d l v) = v := by
  apply lp.ext
  funext ⟨m, i⟩
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hm : m ≤ M
  · rw [Finset.sum_eq_single m, levelProjection_same]
    · intro j _ hj
      exact levelMatrix_other x d j 1 v ⟨m, i⟩ (Ne.symm hj)
    · simp [hm]
  · rw [hv ⟨m, i⟩ (Nat.lt_of_not_ge hm)]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact levelMatrix_other x d j 1 v ⟨m, i⟩ (show m ≠ j by omega)

private theorem visitStep_past_bounded (M : ℕ) {v : (BodySpace x d).E}
    (hp : v ∈ visitBodySpace x H d (1 ≤ ·))
    (hv : ∀ i : VisitBodyIndex d, M < i.1 → v i = 0) :
    ∀ i : VisitBodyIndex d, M < i.1 → visitStep x H d hs g v i = 0 := by
  rintro ⟨m, i⟩ hm
  change M < m at hm
  have he := calc
    levelProjection x d m (visitStep x H d hs g v) =
        ∑ l ∈ Finset.range (M + 1), levelProjection x d m
          (visitStep x H d hs g (levelProjection x d l v)) := by
      rw [← map_sum, ← map_sum, sum_levelProjection x d M hv]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      exact visitStep_past_level_up x H d hs g m l (by have := Finset.mem_range.mp hl; omega) hp
  have hh := congrArg (fun v : (BodySpace x d).E => v ⟨m, i⟩) he
  rwa [levelProjection_same] at hh


private theorem finite_level_split {E : Type} [AddCommMonoid E] {M m : ℕ} (hm : m ≤ M)
    (f : ℕ → E) (hz : ∀ l < m, f l = 0) :
    (∑ l ∈ Finset.range (M + 1), f l) = f m + ∑ l ∈ Finset.Ioc m M, f l := by
  have hm' : m ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
  rw [← Finset.sum_erase_add _ f hm', add_comm]
  congr 1
  symm
  apply Finset.sum_subset
  · intro l hl
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hl
    exact Finset.mem_erase.mpr ⟨hlo.ne', Finset.mem_range.mpr (Nat.lt_succ_of_le hhi)⟩
  · intro l hl hn
    obtain ⟨hne, hhi⟩ := Finset.mem_erase.mp hl
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hhi)
    exact hz l (by
      by_contra! hml
      exact hn (Finset.mem_Ioc.mpr ⟨Nat.lt_of_le_of_ne hml hne.symm, hle⟩))

private theorem levelProjection_zero (v : (BodySpace x d).E) :
    levelProjection x d 0 v = projector (visitEmpty d x.H) v := by
  rw [levelProjection_sum]
  let j : Fin (dimension d 0) := ⟨0, by simp [visit_dimension_zero]⟩
  have he (i : Fin (dimension d 0)) : i = j := by
    have hi : i.val < 1 := i.isLt.trans_le (le_of_eq (visit_dimension_zero d))
    exact Fin.ext (by change i.val = 0; omega)
  rw [Finset.sum_eq_single j]
  · rw [visitBody_ground]
    change visitEmpty d x.H (v ⟨0, j⟩) =
      visitEmpty d x.H ((visitEmpty d x.H).toContinuousLinearMap.adjoint v)
    rw [visitEmpty_adjoint_coord]
  · intro i _ hi
    exact (hi (he i)).elim
  · simp

/-- Starting wholly past the incident slot with a bounded body-level
range, the occupied component tends to zero when every literal positive
vacuum matrix has powers tending to zero in the scalar L2 operator norm. -/
theorem visitPhysicalDrain_bounded_past
    (hA : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (𝓝 0))
    (v : (BodySpace x d).E) (hp : v ∈ visitBodySpace x H d (1 ≤ ·))
    (M : ℕ) (hM : ∀ i : VisitBodyIndex d, M < i.1 → v i = 0) :
    Tendsto (fun n : ℕ => ‖liveResidual (visitEmpty d x.H) ((visitStep x H d hs g)^[n] v)‖)
      atTop (𝓝 0) := by
  let U := visitStep x H d hs g
  let w (n : ℕ) := U^[n] v
  let b (n m : ℕ) := levelProjection x d m (w n)
  let feed (n m : ℕ) := ∑ l ∈ Finset.Ioc m M, levelProjection x d m (U (b n l))
  have hinc (n : ℕ) : w n ∈ visitBodySpace x H d (1 ≤ ·) := by
    induction n with
    | zero => exact hp
    | succ n ih =>
        change U^[n + 1] v ∈ _
        rw [Function.iterate_succ_apply']
        simpa only [min_eq_right (by decide : (0 : ℤ) ≤ 1), zero_add] using
          visitStep_support x H d hs g 1 ih
  have hlevels (n : ℕ) : ∀ i : VisitBodyIndex d, M < i.1 → w n i = 0 := by
    induction n with
    | zero => exact hM
    | succ n ih =>
        change ∀ i : VisitBodyIndex d, M < i.1 → U^[n + 1] v i = 0
        simp only [Function.iterate_succ_apply']
        exact visitStep_past_bounded x H d hs g M (hinc n) ih
  have hsNorm (n : ℕ) : ‖w n‖ = ‖v‖ := by
    induction n with
    | zero => rfl
    | succ n ih =>
        change ‖U^[n + 1] v‖ = ‖v‖
        rw [Function.iterate_succ_apply', U.norm_map, ih]
  have hbNorm (n m : ℕ) : ‖b n m‖ ≤ ‖v‖ :=
    (levelProjection_contract x d m (w n)).trans_eq (hsNorm n)
  have hfeed (n m : ℕ) : ‖feed n m‖ ≤ ∑ l ∈ Finset.Ioc m M, ‖b n l‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    exact (levelProjection_contract x d m (U (b n l))).trans_eq (U.norm_map _)
  have hstep (n m : ℕ) (_ : 0 < m) (hm : m ≤ M) :
      b (n + 1) m = visitLevelZero x d g m (b n m) + feed n m := by
    change levelProjection x d m (U^[n + 1] v) = _
    rw [Function.iterate_succ_apply']
    have hsum : levelProjection x d m (U (w n)) =
        ∑ l ∈ Finset.range (M + 1), levelProjection x d m (U (b n l)) := by
      dsimp only [b]
      rw [← map_sum, ← map_sum, sum_levelProjection x d M (hlevels n)]
    rw [hsum, finite_level_split hm _ (fun l hl =>
      visitStep_past_level_up x H d hs g m l hl (hinc n))]
    rw [visitStep_past_level_same x H d hs g m (hinc n)]
  have hdecay := visitDrain_positive M (visitLevelZero x d g)
    (fun m hm _ => visitLevelZero_power_decay x d g m (hA m hm))
    b feed ‖v‖ hbNorm hstep (fun n m _ _ => hfeed n m)
  have hsum : Tendsto (fun n => ∑ l ∈ Finset.Ioc 0 M, b n l) atTop (𝓝 0) := by
    have h (l : ℕ) (hl : l ∈ Finset.Ioc 0 M) := hdecay l (Finset.mem_Ioc.mp hl).1 (Finset.mem_Ioc.mp hl).2
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Ioc 0 M) h
  have he (n : ℕ) : liveResidual (visitEmpty d x.H) (w n) = ∑ l ∈ Finset.Ioc 0 M, b n l := by
    change w n - projector (visitEmpty d x.H) (w n) = _
    rw [← levelProjection_zero x d, sub_eq_iff_eq_add]
    have hadd := finite_level_split (Nat.zero_le M) (b n) (fun _ hl => (Nat.not_lt_zero _ hl).elim)
    rw [sum_levelProjection x d M (hlevels n), add_comm] at hadd
    exact hadd
  change Tendsto (fun n : ℕ => ‖liveResidual (visitEmpty d x.H) (w n)‖) atTop (𝓝 0)
  simpa only [he, norm_zero] using hsum.norm

/-- The physical strong outgoing unitary obtained from power decay of
the literal positive-level vacuum matrices. -/
theorem visitExit_of_vacuum_decay
    (hA : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (𝓝 0)) :
    ∃ out : Unitary (BodySpace x d) x.H, ∀ v,
      Tendsto (fun n : ℕ =>
        visitExitAt (visitStep x H d hs g) (visitFree d x) (visitEmpty d x.H) n v) atTop (𝓝 (out v)) := by
  apply visitExit_of_finite_escape
  apply visitFiniteInputs_escape_of_bounded_past
  rintro v hp ⟨M, hM⟩
  exact visitPhysicalDrain_bounded_past x H d hs g hA v hp M hM

/-- Geometric bounds at each positive level supply the decay required
by the physical outgoing wave operator. The rate may depend on level. -/
theorem visitExit_of_vacuum_geometric_decay
    (hA : ∀ m > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ‖visitVacuumMatrix d g m ^ n‖ ≤ r ^ n) :
    ∃ out : Unitary (BodySpace x d) x.H, ∀ v,
      Tendsto (fun n : ℕ =>
        visitExitAt (visitStep x H d hs g) (visitFree d x) (visitEmpty d x.H) n v) atTop (𝓝 (out v)) := by
  apply visitExit_of_vacuum_decay
  intro m hm
  obtain ⟨r, hr, h⟩ := hA m hm
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2)

end QG.Scalar.Microscopic
