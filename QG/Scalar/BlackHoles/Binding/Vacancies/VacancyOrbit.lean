import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyShape
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Function.L2Space

/-! Rotation and permutation invariant vacancy patches for Volume V, `sp:V:install`, with
their Lebesgue bands in the rest momentum chart. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.Canonical.BindingRanges
open scoped BigOperators

namespace QG.Scalar.Binding

/-- Orientation preserving linear isometries of physical momentum space. -/
abbrev VacancyRotation :=
  {R : Space3 ≃ₗᵢ[ℝ] Space3 // LinearMap.det R.toLinearEquiv.toLinearMap = 1}

private def rotationIdentity : VacancyRotation :=
  ⟨LinearIsometryEquiv.refl ℝ Space3, LinearMap.det_id⟩

private def rotationTrans (R T : VacancyRotation) : VacancyRotation :=
  ⟨R.val.trans T.val, by
    change LinearMap.det (T.val.toLinearEquiv.toLinearMap.comp R.val.toLinearEquiv.toLinearMap) = 1
    rw [LinearMap.det_comp, R.property, T.property, mul_one]⟩

private def rotationInv (R : VacancyRotation) : VacancyRotation :=
  ⟨R.val.symm, by
    have h : R.val.symm.toLinearEquiv.toLinearMap.comp R.val.toLinearEquiv.toLinearMap =
        LinearMap.id := by ext x; simp
    have hd := congrArg LinearMap.det h
    rwa [LinearMap.det_comp, R.property, mul_one, LinearMap.det_id] at hd⟩

/-- Simultaneous rotation and relabelling of the momentum legs. -/
def vacancyAct {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n)) (y : Shell n) : Shell n :=
  fun i => R.val (y (π i))

@[simp] theorem vacancyAct_norm {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n))
    (y : Shell n) (i : Fin n) : ‖vacancyAct R π y i‖ = ‖y (π i)‖ :=
  R.val.norm_map _

@[simp] theorem vacancyAct_neg {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n))
    (y : Shell n) : vacancyAct R π (-y) = -vacancyAct R π y := by
  funext i
  exact map_neg R.val (y (π i))

private theorem vacancyAct_id {n : ℕ} (y : Shell n) :
    vacancyAct rotationIdentity (Equiv.refl _) y = y := rfl

private theorem vacancyAct_inv {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n))
    (y : Shell n) : vacancyAct (rotationInv R) π.symm (vacancyAct R π y) = y := by
  funext i
  simp [vacancyAct, rotationInv]

theorem vacancyAct_continuous {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n)) :
    Continuous (vacancyAct R π) :=
  continuous_pi fun i => R.val.continuous.comp (continuous_apply (π i))

private theorem vacancyAct_normalized {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n))
    {y : Shell n} (hy : y ∈ normalizedShapeSpace n) :
    vacancyAct R π y ∈ normalizedShapeSpace n := by
  obtain ⟨hs, hl⟩ := hy
  constructor
  · change ∑ i, R.val (y (π i)) = 0
    rw [← map_sum R.val, Equiv.sum_comp π y, hs, map_zero]
  · change ∑ i, ‖vacancyAct R π y i‖ = 1
    simp only [vacancyAct_norm]
    rw [Equiv.sum_comp π (fun i => ‖y i‖)]
    exact hl

private theorem vacancyAct_regular {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n))
    {y : Shell n} (hy : VacancyRegular y) : VacancyRegular (vacancyAct R π y) := by
  refine ⟨fun i => by simpa using hy.1 (π i), ?_, ?_, ?_⟩
  · intro i j hij
    have h := hy.2.1 (π.injective.ne hij)
    refine ⟨by simpa using h.1, ?_⟩
    simp only [vacancyAct_norm]
    exact fun e => h.2 (R.val.injective (by simpa only [R.val.map_smul, vacancyAct] using e))
  · intro a ha
    exact (hy.2.2.1 (π ∘ a) (π.injective.comp ha)).map'
      R.val.toLinearEquiv.toLinearMap.toAffineMap R.val.injective
  · intro a ha
    exact (hy.2.2.2 (π ∘ a) (π.injective.comp ha)).map'
      R.val.toLinearEquiv.toLinearMap.toAffineMap R.val.injective

/-- Saturation under proper rotations and permutations. -/
def vacancySaturation {n : ℕ} (S : Set (Shell n)) : Set (Shell n) :=
  {y | ∃ R π, vacancyAct R π y ∈ S}

theorem subset_vacancySaturation {n : ℕ} (S : Set (Shell n)) : S ⊆ vacancySaturation S :=
  fun y hy => ⟨rotationIdentity, Equiv.refl _, vacancyAct_id y ▸ hy⟩

theorem vacancyAct_mem_saturation_iff {n : ℕ} (R : VacancyRotation) (π : Equiv.Perm (Fin n))
    {S : Set (Shell n)} {y : Shell n} :
    vacancyAct R π y ∈ vacancySaturation S ↔ y ∈ vacancySaturation S := by
  have forward (R : VacancyRotation) (π : Equiv.Perm (Fin n)) {z : Shell n}
      (h : vacancyAct R π z ∈ vacancySaturation S) : z ∈ vacancySaturation S := by
    obtain ⟨T, σ, h⟩ := h
    exact ⟨rotationTrans R T, σ.trans π, h⟩
  refine ⟨forward R π, ?_⟩
  intro h
  apply forward (rotationInv R) π.symm
  rwa [vacancyAct_inv]

private theorem vacancySaturation_isOpen {n : ℕ} {S : Set (Shell n)} (hS : IsOpen S) :
    IsOpen (vacancySaturation S) := by
  have he : vacancySaturation S = ⋃ R : VacancyRotation, ⋃ π : Equiv.Perm (Fin n),
      vacancyAct R π ⁻¹' S := by ext y; simp [vacancySaturation]
  rw [he]
  exact isOpen_iUnion fun R => isOpen_iUnion fun π => hS.preimage (vacancyAct_continuous R π)

private theorem vacancySaturation_normalized {n : ℕ} (S : Set (Shell n)) :
    vacancySaturation (normalizedShapeSpace n ∩ S) =
      normalizedShapeSpace n ∩ vacancySaturation S := by
  ext y
  constructor
  · rintro ⟨R, π, hn, hS⟩
    exact ⟨by simpa only [vacancyAct_inv] using vacancyAct_normalized (rotationInv R) π.symm hn,
      R, π, hS⟩
  · rintro ⟨hn, R, π, hS⟩
    exact ⟨R, π, vacancyAct_normalized R π hn, hS⟩

private def orientationMatrix (p : Shell 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (p j.succ - p 0).ofLp i

private theorem orientation_eq_det (p : Shell 4) :
    vacancyOrientation p = (orientationMatrix p).det := by
  rw [← Matrix.det_transpose, Matrix.det_fin_three]
  rfl

theorem vacancyOrientation_rotation (R : VacancyRotation) (p : Shell 4) :
    vacancyOrientation (R.val ∘ p) = vacancyOrientation p := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := R.val.toLinearEquiv.toLinearMap
  have hm : orientationMatrix (R.val ∘ p) =
      LinearMap.toMatrix b b L * orientationMatrix p := by
    ext i j
    have h := congrFun (LinearMap.toMatrix_mulVec_repr b b L (p j.succ - p 0)) i
    have hb (x : Space3) (k : Fin 3) : b.repr x k = x.ofLp k := by
      exact EuclideanSpace.basisFun_repr (Fin 3) ℝ x k
    simp only [Matrix.mulVec, dotProduct, hb] at h
    simpa only [orientationMatrix, Function.comp_apply, ← map_sub R.val, Matrix.mul_apply] using (show (R.val (p j.succ - p 0)).ofLp i = _ from h.symm)
  rw [orientation_eq_det, hm, Matrix.det_mul, LinearMap.det_toMatrix, R.property, one_mul,
    orientation_eq_det]

theorem vacancyOrientation_neg (p : Shell 4) :
    vacancyOrientation (-p) = -vacancyOrientation p := by
  have h : orientationMatrix (-p) = -orientationMatrix p := by
    ext i j
    simp [orientationMatrix, sub_eq_add_neg, add_comm]
  rw [orientation_eq_det, h, Matrix.det_neg, orientation_eq_det]
  norm_num

private theorem orientation_continuous {n : ℕ} (a : Fin 4 → Fin n) :
    Continuous (fun y : Shell n => vacancyOrientation (y ∘ a)) := by
  have hc (i : Fin n) (j : Fin 3) : Continuous (fun y : Shell n => (y i).ofLp j) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).comp (continuous_apply i)
  simp only [orientation_eq_det, Matrix.det_fin_three, orientationMatrix, WithLp.ofLp_sub,
    Pi.sub_apply, Function.comp_apply]
  fun_prop (disch := exact hc _ _)

/-- Order the legs by their strictly increasing lengths. -/
def VacancyOrdered {n : ℕ} (y : Shell n) : Prop := StrictMono fun i => ‖y i‖

private theorem vacancyOrdered_isOpen (n : ℕ) :
    IsOpen {y : Shell n | VacancyOrdered y} := by
  classical
  have h : {y : Shell n | VacancyOrdered y} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {y : Shell n | ‖y i‖ < ‖y j‖} := by
    ext y
    simp [VacancyOrdered, StrictMono]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i).norm (continuous_apply j).norm

private theorem ordered_perm_eq {n : ℕ} {y z : Shell n}
    (hy : VacancyOrdered y) (hz : VacancyOrdered z) {π : Equiv.Perm (Fin n)}
    (h : ∀ i, ‖y i‖ = ‖z (π i)‖) : ∀ i, π i = i := by
  have hπ : StrictMono π := by
    intro i j hij
    apply hz.lt_iff_lt.mp
    rw [← h i, ← h j]
    exact hy hij
  exact congrFun hπ.eq_id

private theorem orderedOrbit_comparison {n : ℕ} {y z : Shell n}
    (hy : VacancyOrdered y) (hz : VacancyOrdered z)
    {R T : VacancyRotation} {π σ : Equiv.Perm (Fin n)} {w : Shell n}
    (ey : vacancyAct R π w = y) (ez : vacancyAct T σ w = z) :
    ∃ U : VacancyRotation, z = U.val ∘ y := by
  have ep : ∀ i, σ.symm (π i) = i := ordered_perm_eq hy hz (π := π.trans σ.symm) (by
    intro i
    rw [← ey, ← ez, vacancyAct_norm, vacancyAct_norm]
    simp [Equiv.trans_apply])
  refine ⟨rotationTrans (rotationInv R) T, ?_⟩
  funext i
  have hi := congrArg σ (ep i)
  simp only [Equiv.apply_symm_apply] at hi
  rw [← ez, ← ey]
  simp [vacancyAct, rotationTrans, rotationInv, hi]

private theorem vacancyOrdered_seed {n : ℕ} {y : Shell n}
    (hn : y ∈ normalizedShapeSpace n) (hr : VacancyRegular y)
    (ho : ∀ a : Fin 4 → Fin n, Function.Injective a → vacancyOrientation (y ∘ a) ≠ 0) :
    ∃ π : Equiv.Perm (Fin n), let z := vacancyAct rotationIdentity π y
      z ∈ normalizedShapeSpace n ∧ VacancyRegular z ∧ VacancyOrdered z ∧
        ∀ a : Fin 4 → Fin n, Function.Injective a → vacancyOrientation (z ∘ a) ≠ 0 := by
  let π := Tuple.sort fun i => ‖y i‖
  refine ⟨π, vacancyAct_normalized _ _ hn,
    vacancyAct_regular _ _ hr, ?_, ?_⟩
  · exact (Tuple.monotone_sort fun i => ‖y i‖).strictMono_of_injective
      (fun i j h => π.injective (by
        by_contra hne
        exact (hr.2.1 hne).1 h))
  · exact fun a ha => ho (π ∘ a) (π.injective.comp ha)


private def orbitLength {n : ℕ} (y : Shell n) : ℝ := ∑ i, ‖y i‖

private theorem orbitLength_continuous (n : ℕ) : Continuous (orbitLength (n := n)) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm

private theorem orbitLength_nonneg {n : ℕ} (y : Shell n) : 0 ≤ orbitLength y :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem norm_le_orbitLength {n : ℕ} (y : Shell n) (i : Fin n) :
    ‖y i‖ ≤ orbitLength y :=
  Finset.single_le_sum (fun j _ => norm_nonneg (y j)) (Finset.mem_univ i)

private def radialShape {n : ℕ} (y : Shell n) : Shell n :=
  fun i => (orbitLength y)⁻¹ • y i

private theorem radialShape_continuousAt {n : ℕ} {y : Shell n} (hy : orbitLength y ≠ 0) :
    ContinuousAt (radialShape (n := n)) y :=
  continuousAt_pi.mpr fun i =>
    ((orbitLength_continuous n).continuousAt.inv₀ hy).smul (continuous_apply i).continuousAt

private theorem radialShape_normalized {n : ℕ} {y : Shell n}
    (hs : ∑ i, y i = 0) (hl : 0 < orbitLength y) :
    radialShape y ∈ normalizedShapeSpace n := by
  constructor
  · simp only [radialShape, ← Finset.smul_sum, hs, smul_zero]
  · change ∑ i, ‖(orbitLength y)⁻¹ • y i‖ = 1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hl), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hl.ne'

private def legRatio {n : ℕ} (i j : Fin n) (y : Shell n) : ℝ := ‖y i‖ / ‖y j‖

private theorem legRatio_rotation {n : ℕ} (i j : Fin n) (R : VacancyRotation) (y : Shell n) :
    legRatio i j (R.val ∘ y) = legRatio i j y := by
  simp [legRatio]

private theorem legRatio_neg {n : ℕ} (i j : Fin n) (y : Shell n) :
    legRatio i j (-y) = legRatio i j y := by
  simp [legRatio]

private theorem legRatio_continuousAt {n : ℕ} (i j : Fin n) {y : Shell n} (h : ‖y j‖ ≠ 0) :
    ContinuousAt (legRatio i j) y :=
  (continuous_apply i).continuousAt.norm.div (continuous_apply j).continuousAt.norm h

private theorem legRatio_radialShape {n : ℕ} (i j : Fin n) {y : Shell n}
    (h : 0 < orbitLength y) : legRatio i j (radialShape y) = legRatio i j y := by
  simp only [legRatio, radialShape, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  exact mul_div_mul_left _ _ (inv_pos.mpr h).ne'

private def moveLeg {n : ℕ} (y : Shell n) (i j : Fin n) (t : ℝ) : Shell n :=
  fun k => y k + (if k = i then t • y i else 0) - (if k = j then t • y i else 0)

private theorem moveLeg_continuous {n : ℕ} (y : Shell n) (i j : Fin n) :
    Continuous (moveLeg y i j) := by
  apply continuous_pi
  intro k
  have hc (l : Fin n) : Continuous (fun t : ℝ => if k = l then t • y i else 0) := by
    by_cases h : k = l
    · have hcont : Continuous (fun t : ℝ => t • y i) := by fun_prop
      simpa only [h, ite_true] using hcont
    · simpa only [h, ite_false] using (continuous_const : Continuous (fun _ : ℝ => (0 : Space3)))
  exact (continuous_const.add (hc i)).sub (hc j)

private theorem moveLeg_sum {n : ℕ} (y : Shell n) (i j : Fin n) (t : ℝ) :
    ∑ k, moveLeg y i j t k = ∑ k, y k := by
  simp [moveLeg, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem moveLeg_first_norm {n : ℕ} (y : Shell n) {i j : Fin n} (hij : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) : ‖moveLeg y i j t i‖ = (1 + t) * ‖y i‖ := by
  have he : moveLeg y i j t i = (1 + t) • y i := by simp [moveLeg, hij, add_smul]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

private def orbitBorder (a b : ℝ) (k : ℕ) : ℝ := a + (b - a) / ((k : ℝ) + 1)

private theorem orbitBorder_strictAnti {a b : ℝ} (h : a < b) :
    StrictAnti (orbitBorder a b) := by
  intro i j hij
  exact add_lt_add_right (div_lt_div_of_pos_left (sub_pos.mpr h) (by positivity)
    (by exact_mod_cast Nat.add_lt_add_right hij 1)) a

private def orbitInterval (a b : ℝ) (k : ℕ) : Set ℝ :=
  Ioo (orbitBorder a b (k + 1)) (orbitBorder a b k)

private theorem orbitInterval_subset {a b : ℝ} (hab : a < b) (k : ℕ) :
    orbitInterval a b k ⊆ Icc a b := by
  intro t ht
  have hleft : a < orbitBorder a b (k + 1) :=
    lt_add_of_pos_right _ (div_pos (sub_pos.mpr hab) (by positivity))
  have h0 : orbitBorder a b 0 = b := by norm_num [orbitBorder]
  have hright : orbitBorder a b k ≤ b :=
    ((orbitBorder_strictAnti hab).antitone (Nat.zero_le k)).trans h0.le
  exact ⟨hleft.le.trans ht.1.le, ht.2.le.trans hright⟩

private theorem orbitInterval_disjoint {a b : ℝ} (hab : a < b) :
    Pairwise (fun k l => Disjoint (orbitInterval a b k) (orbitInterval a b l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro t hk hl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact not_lt_of_ge ((orbitBorder_strictAnti hab).antitone h) (hk.1.trans hl.2)
  · exact not_lt_of_ge ((orbitBorder_strictAnti hab).antitone h) (hl.1.trans hk.2)

private theorem ordered_neg {n : ℕ} {y : Shell n} (hy : VacancyOrdered y) : VacancyOrdered (-y) := by
  simpa only [VacancyOrdered, Pi.neg_apply, norm_neg] using hy

private theorem saturation_disjoint_mate {n : ℕ} {a : Fin 4 → Fin n} {s : ℝ}
    {S T : Set (Shell n)}
    (hS : ∀ y ∈ S, VacancyOrdered y ∧ 0 < s * vacancyOrientation (y ∘ a))
    (hT : ∀ y ∈ T, VacancyOrdered y ∧ 0 < s * vacancyOrientation (y ∘ a)) :
    Disjoint (vacancySaturation S) ((fun y : Shell n => -y) '' vacancySaturation T) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨R, π, hR⟩ ⟨y, ⟨T', σ, hT'⟩, rfl⟩
  rw [vacancyAct_neg] at hR
  have hord : VacancyOrdered (vacancyAct R π y) :=
    by simpa only [neg_neg] using ordered_neg (hS _ hR).1
  obtain ⟨U, hU⟩ := orderedOrbit_comparison hord (hT _ hT').1 rfl rfl
  have hn : vacancyOrientation ((-(vacancyAct R π y)) ∘ a) =
      -vacancyOrientation (vacancyAct R π y ∘ a) := vacancyOrientation_neg _
  have hs := (hS _ hR).2
  have ht := (hT _ hT').2
  rw [hU] at ht
  change 0 < s * vacancyOrientation (U.val ∘ (vacancyAct R π y ∘ a)) at ht
  rw [vacancyOrientation_rotation] at ht
  rw [hn, mul_neg, neg_pos] at hs
  exact not_lt_of_ge ht.le hs

/-- Nonempty, relatively open saturated sides inside the orbit of any open
neighborhood of a regular, length-ordered seed. Each reflected mate is
disjoint from every chosen side, and distinct indices have disjoint pairs. -/
theorem vacancyOrbitPatchesNear {n : ℕ} {y : Shell n} (hy : y ∈ normalizedShapeSpace n)
    (hr : VacancyRegular y) (hord : VacancyOrdered y)
    {a : Fin 4 → Fin n} (ha : Function.Injective a)
    (hori : vacancyOrientation (y ∘ a) ≠ 0) {O : Set (Shell n)} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ P : ℕ → Patch n, Pairwise (fun k l => Disjoint (P k).shapes (P l).shapes) ∧
      (∀ k l, Disjoint (P k).side ((fun y : Shell n => -y) '' (P l).side)) ∧
      ∀ k, (P k).side.Nonempty ∧ (P k).side ⊆ vacancySaturation O ∧
        (∀ R π z, vacancyAct R π z ∈ (P k).side ↔ z ∈ (P k).side) ∧
        (∀ z ∈ (P k).side, VacancyRegular z) ∧
        ∃ V, IsOpen V ∧ (P k).side = normalizedShapeSpace n ∩ V := by
  let i := a 0
  let j := a 1
  let l := a 2
  have hij : i ≠ j := ha.ne (by decide)
  have hli : l ≠ i := ha.ne (by decide)
  have hlj : l ≠ j := ha.ne (by decide)
  have hsmall : (0 : ℝ) < 165 / 1000 := by norm_num
  have hi : 0 < ‖y i‖ := hsmall.trans (hr.1 i).1
  have hl : 0 < ‖y l‖ := hsmall.trans (hr.1 l).1
  let s := vacancyOrientation (y ∘ a)
  let C := O ∩ {z : Shell n | VacancyRegular z} ∩ {z | VacancyOrdered z} ∩
    {z | 0 < s * vacancyOrientation (z ∘ a)}
  have hC : IsOpen C := ((hO.inter (vacancyRegular_isOpen n)).inter
    (vacancyOrdered_isOpen n)).inter
      (isOpen_lt continuous_const (continuous_const.mul (orientation_continuous a)))
  have hyC : y ∈ C := ⟨⟨⟨hyO, hr⟩, hord⟩, mul_self_pos.mpr hori⟩
  let path := fun t : ℝ => radialShape (moveLeg y i j t)
  have hlen {t : ℝ} (ht : 0 ≤ t) : 0 < orbitLength (moveLeg y i j t) := by
    have hp : 0 < ‖moveLeg y i j t i‖ := by rw [moveLeg_first_norm y hij ht]; positivity
    exact hp.trans_le (norm_le_orbitLength _ _)
  have hpN {t : ℝ} (ht : 0 ≤ t) : path t ∈ normalizedShapeSpace n :=
    radialShape_normalized ((moveLeg_sum y i j t).trans hy.1) (hlen ht)
  have hz : path 0 = y := by
    have hz' : moveLeg y i j 0 = y := by funext k; simp [moveLeg]
    have hlen0 : orbitLength y = 1 := hy.2
    change radialShape (moveLeg y i j 0) = y
    rw [hz']
    funext k
    change (orbitLength y)⁻¹ • y k = y k
    rw [hlen0, inv_one, one_smul]
  have hpC {t : ℝ} (ht : 0 ≤ t) : ContinuousAt path t :=
    (radialShape_continuousAt (hlen ht).ne').comp (moveLeg_continuous y i j).continuousAt
  have he := (hpC le_rfl).eventually (hC.eventually_mem (show path 0 ∈ C by rwa [hz]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp he
  let τ := ε / 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hpath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : path t ∈ C := by
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by dsimp [τ]; linarith)
  let f := legRatio i l ∘ path
  have hf : ContinuousOn f (Icc (0 : ℝ) τ) := by
    intro t ht
    have hreg := (hpath ht).1.1.2
    exact ((legRatio_continuousAt i l (hsmall.trans (hreg.1 l).1).ne').comp
      (hpC ht.1)).continuousWithinAt
  have hgap : f 0 < f τ := by
    have hlast : moveLeg y i j τ l = y l := by simp [moveLeg, hli, hlj]
    change legRatio i l (path 0) < legRatio i l (radialShape (moveLeg y i j τ))
    rw [hz, legRatio_radialShape i l (hlen hτ.le)]
    simp only [legRatio, moveLeg_first_norm y hij hτ.le, hlast]
    exact div_lt_div_of_pos_right (by nlinarith [mul_pos hτ hi]) hl
  let V (k : ℕ) := C ∩ {z : Shell n | legRatio i l z ∈ orbitInterval (f 0) (f τ) k}
  have hV (k : ℕ) : IsOpen (V k) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz'
    have hreg := hz'.1.1.1.2
    exact Filter.inter_mem (hC.mem_nhds hz'.1)
      ((legRatio_continuousAt i l (hsmall.trans (hreg.1 l).1).ne').eventually
        (isOpen_Ioo.eventually_mem hz'.2))
  let S (k : ℕ) := normalizedShapeSpace n ∩ V k
  have hsign (k : ℕ) : ∀ z ∈ S k, VacancyOrdered z ∧
      0 < s * vacancyOrientation (z ∘ a) :=
    fun _ hz' => ⟨hz'.2.1.1.2, hz'.2.1.2⟩
  have hreg (k : ℕ) : ∀ z ∈ vacancySaturation (S k), VacancyRegular z := by
    rintro z ⟨R, π, hz'⟩
    have h := vacancyAct_regular (rotationInv R) π.symm hz'.2.1.1.1.2
    rwa [vacancyAct_inv] at h
  let P (k : ℕ) : Patch n :=
    ⟨vacancySaturation (S k),
      by rw [vacancySaturation_normalized]; exact
        (normalizedShapeSpace_closed n).measurableSet.inter (vacancySaturation_isOpen (hV k)).measurableSet,
      saturation_disjoint_mate (hsign k) (hsign k),
      fun z hz' => balanced_of_mem_normalized
        ((vacancySaturation_normalized (V k)).subset hz').1 (hreg k z hz')⟩
  have hrep (k : ℕ) (z : Shell n) (hz' : z ∈ (P k).shapes) :
      ∃ R π, VacancyOrdered (vacancyAct R π z) ∧
        legRatio i l (vacancyAct R π z) ∈ orbitInterval (f 0) (f τ) k := by
    rcases hz' with ⟨R, π, hz'⟩ | ⟨w, ⟨R, π, hw⟩, rfl⟩
    · exact ⟨R, π, (hsign k _ hz').1, hz'.2.2⟩
    · refine ⟨R, π, ?_⟩
      rw [vacancyAct_neg, legRatio_neg]
      exact ⟨ordered_neg (hsign k _ hw).1, hw.2.2⟩
  refine ⟨P, ?_, fun k m => saturation_disjoint_mate (hsign k) (hsign m),
    fun k => ⟨?_, ?_, fun R π _ => vacancyAct_mem_saturation_iff R π,
      hreg k, vacancySaturation (V k), vacancySaturation_isOpen (hV k),
      vacancySaturation_normalized (V k)⟩⟩
  · intro k m hkm
    apply Set.disjoint_left.mpr
    intro z hk hm
    obtain ⟨R, π, hoR, hR⟩ := hrep k z hk
    obtain ⟨T, σ, hoT, hT⟩ := hrep m z hm
    obtain ⟨U, hU⟩ := orderedOrbit_comparison hoR hoT rfl rfl
    rw [hU, legRatio_rotation] at hT
    exact Set.disjoint_left.mp (orbitInterval_disjoint hgap hkm) hR hT
  · obtain ⟨r, hr'⟩ := nonempty_Ioo.mpr (orbitBorder_strictAnti hgap (Nat.lt_succ_self k))
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hτ.le hf (orbitInterval_subset hgap k hr')
    exact ⟨path t, subset_vacancySaturation (S k)
      ⟨hpN ht.1, hpath ht, by change f t ∈ orbitInterval (f 0) (f τ) k; rwa [hft]⟩⟩
  · rintro z ⟨R, π, hz'⟩
    exact ⟨R, π, hz'.2.1.1.1.1⟩


/-- A family of admissible vacancy patches with rotation and permutation
invariant sides and pairwise disjoint reflected pairs. -/
structure VacancyOrbitFamily (n : ℕ) where
  patch : ℕ → Patch n
  apart : Pairwise (fun k l => Disjoint (patch k).shapes (patch l).shapes)
  opposite : ∀ k l, Disjoint (patch k).side ((fun y : Shell n => -y) '' (patch l).side)
  nonempty : ∀ k, (patch k).side.Nonempty
  invariant : ∀ k R π y, vacancyAct R π y ∈ (patch k).side ↔ y ∈ (patch k).side
  regular : ∀ k y, y ∈ (patch k).side → VacancyRegular y
  relativeOpen : ∀ k, ∃ U, IsOpen U ∧ (patch k).side = normalizedShapeSpace n ∩ U

/-- Produce a vacancy family within the saturation of any prescribed open
neighborhood of a regular seed. The seed may have arbitrary labelling. -/
theorem vacancyOrbitFamilyNear {n : ℕ} (hn : 4 ≤ n) {y : Shell n}
    (hN : y ∈ normalizedShapeSpace n) (hreg : VacancyRegular y)
    (hori : ∀ a : Fin 4 → Fin n, Function.Injective a → vacancyOrientation (y ∘ a) ≠ 0)
    {O : Set (Shell n)} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ P : VacancyOrbitFamily n, ∀ k, (P.patch k).side ⊆ vacancySaturation O := by
  obtain ⟨π, hz, hr, hord, ho⟩ := vacancyOrdered_seed hN hreg hori
  have hmem := (vacancyAct_mem_saturation_iff rotationIdentity π).2
    (subset_vacancySaturation O hyO)
  obtain ⟨P, hp, hmate, hg⟩ := vacancyOrbitPatchesNear hz hr hord
    (Fin.castLE_injective hn) (ho _ (Fin.castLE_injective hn)) (vacancySaturation_isOpen hO) hmem
  refine ⟨⟨P, hp, hmate, fun k => (hg k).1, fun k => (hg k).2.2.1,
    fun k => (hg k).2.2.2.1, fun k => (hg k).2.2.2.2⟩, ?_⟩
  intro k z hz'
  obtain ⟨R, σ, h⟩ := (hg k).2.1 hz'
  exact (vacancyAct_mem_saturation_iff R σ).1 h

private theorem orbitFamilyExists {n : ℕ} (hn : 4 ≤ n) {y : Shell n}
    (hN : y ∈ normalizedShapeSpace n) (hreg : VacancyRegular y)
    (hori : ∀ a : Fin 4 → Fin n, Function.Injective a → vacancyOrientation (y ∘ a) ≠ 0) :
    Nonempty (VacancyOrbitFamily n) := by
  obtain ⟨P, _⟩ := vacancyOrbitFamilyNear hn hN hreg hori isOpen_univ (mem_univ y)
  exact ⟨P⟩

def vacancyOrbitFive : VacancyOrbitFamily 5 :=
  Classical.choice (orbitFamilyExists (by decide) ⟨vacancyFive_balanced.1, vacancyFive_balanced.2.1⟩
    vacancyFive_regular vacancyFive_orientation)

def vacancyOrbitSix : VacancyOrbitFamily 6 :=
  Classical.choice (orbitFamilyExists (by decide) ⟨vacancySix_balanced.1, vacancySix_balanced.2.1⟩
    vacancySix_regular vacancySix_orientation)

/-- Canonical vacancies selected from the saturated five- and six-leg families. -/
def orbitVacancy {c : Constants} (x : Realized c) (I : Set ℝ) (k : ℕ) : Vacancy x I :=
  ⟨vacancyOrbitFive.patch k, vacancyOrbitSix.patch k⟩

theorem orbitVacancy_apart {c : Constants} (x : Realized c) (I J : Set ℝ) {k l : ℕ} (h : k ≠ l) :
    (orbitVacancy x I k).apart (orbitVacancy x J l) :=
  ⟨vacancyOrbitFive.apart h, vacancyOrbitSix.apart h⟩

/-- Cartesian coordinates on the zero-total-momentum surface, obtained by
eliminating the final leg. The measure below is volume on the free legs. -/
def vacancyRestClose {n : ℕ} (q : Shell n) : Shell (n + 1) :=
  Fin.snoc q (-∑ i, q i)

@[simp] theorem vacancyRestClose_sum {n : ℕ} (q : Shell n) :
    ∑ i, vacancyRestClose q i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [vacancyRestClose]

@[simp] theorem vacancyRestClose_momentum {n : ℕ} (c : Constants) (q : Shell n) :
    BH.Body.momentum c (vacancyRestClose q) = 0 := by simp [BH.Body.momentum]

theorem vacancyRestClose_continuous (n : ℕ) : Continuous (vacancyRestClose (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show (fun q : Shell n => vacancyRestClose q (Fin.last n)) =
        fun q => -∑ i, q i by funext q; exact Fin.snoc_last _ _]
    exact (continuous_finsetSum Finset.univ fun j _ => continuous_apply (j : Fin n)).neg
  · simpa only [vacancyRestClose, Fin.snoc_castSucc] using
      (continuous_apply j : Continuous fun q : Shell n => q j)

theorem vacancyRestClose_init {n : ℕ} {y : Shell (n + 1)} (h : ∑ i, y i = 0) :
    vacancyRestClose (Fin.init y) = y := by
  rw [Fin.sum_univ_castSucc] at h
  have he : -∑ i, Fin.init y i = y (Fin.last n) :=
    neg_eq_of_add_eq_zero_left (by rw [add_comm]; exact h)
  rw [vacancyRestClose, he, Fin.snoc_init_self]

private theorem vacancyRestShape_radial {n : ℕ} (q : Shell n) :
    shape (vacancyRestClose q) = radialShape (vacancyRestClose q) := by
  have hs : centred (vacancyRestClose q) = vacancyRestClose q := by funext i; simp [centred]
  unfold shape
  rw [hs]
  rfl

private theorem vacancy_length_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

private theorem vacancyRestEnergy_eq {n : ℕ} (c : Constants) (q : Shell n) :
    BH.Body.energy c (vacancyRestClose q) = c.length * orbitLength (vacancyRestClose q) := by
  simp only [BH.Body.energy, BH.frequency, orbitLength, Finset.mul_sum]

/-- The open energy band cut out by a shape side in the rest chart. -/
def vacancyRestBand {n : ℕ} (c : Constants) (a b : ℝ) (S : Set (Shell (n + 1))) :
    Set (Shell n) :=
  {q | BH.Body.energy c (vacancyRestClose q) ∈ Ioo a b ∧ shape (vacancyRestClose q) ∈ S}

private theorem vacancyRestBand_length_pos {n : ℕ} {c : Constants} {a b : ℝ}
    (ha : 0 ≤ a) {q : Shell n} (hq : BH.Body.energy c (vacancyRestClose q) ∈ Ioo a b) :
    0 < orbitLength (vacancyRestClose q) := by
  have he := ha.trans_lt hq.1
  rw [vacancyRestEnergy_eq] at he
  exact pos_of_mul_pos_right he (vacancy_length_pos c).le

theorem vacancyRestBand_isOpen {n : ℕ} (c : Constants) {a b : ℝ} (ha : 0 ≤ a)
    {S : Set (Shell (n + 1))} (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U) :
    IsOpen (vacancyRestBand c a b S) := by
  obtain ⟨U, hU, rfl⟩ := hS
  let E := {q : Shell n | BH.Body.energy c (vacancyRestClose q) ∈ Ioo a b}
  have hE : IsOpen E := by
    simp only [E, vacancyRestEnergy_eq]
    exact isOpen_Ioo.preimage (continuous_const.mul
      ((orbitLength_continuous _).comp (vacancyRestClose_continuous n)))
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have he := hE.eventually_mem (show q ∈ E from hq.1)
  have hc : ContinuousAt (fun q : Shell n => shape (vacancyRestClose q)) q := by
    simp only [vacancyRestShape_radial]
    exact (radialShape_continuousAt (vacancyRestBand_length_pos ha hq.1).ne').comp
      (vacancyRestClose_continuous n).continuousAt
  filter_upwards [he, hc.eventually (hU.eventually_mem hq.2.2)] with w hw hW
  exact ⟨hw, by rw [vacancyRestShape_radial]; exact
    radialShape_normalized (vacancyRestClose_sum w) (vacancyRestBand_length_pos ha hw), hW⟩

theorem vacancyRestBand_nonempty {n : ℕ} (c : Constants) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {S : Set (Shell (n + 1))} (hS : S.Nonempty)
    (hN : S ⊆ normalizedShapeSpace (n + 1)) (hreg : ∀ y ∈ S, VacancyRegular y) :
    (vacancyRestBand c a b S).Nonempty := by
  obtain ⟨y, hy⟩ := hS
  obtain ⟨e, he⟩ := nonempty_Ioo.mpr hab
  let r := e / c.length
  have hr : 0 < r := div_pos (ha.trans_lt he.1) (vacancy_length_pos c)
  let k : Shell (n + 1) := fun i => r • y i
  have hs : ∑ i, k i = 0 := by
    simp only [k, ← Finset.smul_sum, (hN hy).1, smul_zero]
  have hw := vacancy_rest (hN hy) (hreg y hy) c hr
  refine ⟨Fin.init k, ?_⟩
  change BH.Body.energy c (vacancyRestClose (Fin.init k)) ∈ Ioo a b ∧
    shape (vacancyRestClose (Fin.init k)) ∈ S
  have her : c.length * r = e := by
    dsimp only [r]
    field_simp [(vacancy_length_pos c).ne']
  rw [vacancyRestClose_init hs, hw.1, hw.2.1, her]
  exact ⟨he, hy⟩

theorem vacancyRestBand_measure_pos {n : ℕ} (c : Constants) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {S : Set (Shell (n + 1))}
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U)
    (hne : S.Nonempty) (hreg : ∀ y ∈ S, VacancyRegular y) :
    0 < volume (vacancyRestBand c a b S) := by
  have hN : S ⊆ normalizedShapeSpace (n + 1) := by
    obtain ⟨U, _, rfl⟩ := hS
    exact inter_subset_left
  exact (vacancyRestBand_isOpen c ha hS).measure_pos volume
    (vacancyRestBand_nonempty c ha hab hne hN hreg)

theorem vacancyRestBand_lt_top {n : ℕ} (c : Constants) {a b : ℝ} (hb : 0 ≤ b)
    (S : Set (Shell (n + 1))) : volume (vacancyRestBand c a b S) < ⊤ := by
  have hs : vacancyRestBand c a b S ⊆ Metric.closedBall 0 (b / c.length) := by
    intro q hq
    have he := hq.1.2
    rw [vacancyRestEnergy_eq, mul_comm, ← lt_div_iff₀ (vacancy_length_pos c)] at he
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      (div_nonneg hb (vacancy_length_pos c).le)]
    intro i
    have h := norm_le_orbitLength (vacancyRestClose q) i.castSucc
    rw [vacancyRestClose, Fin.snoc_castSucc] at h
    exact h.trans he.le
  exact (measure_mono hs).trans_lt measure_closedBall_lt_top

theorem vacancyRestBand_scalarLegs {n : ℕ} {c : Constants} {a b : ℝ} (ha : 0 ≤ a)
    {S : Set (Shell (n + 1))} (hreg : ∀ y ∈ S, VacancyRegular y)
    {q : Shell n} (hq : q ∈ vacancyRestBand c a b S) :
    scalarLegs c (vacancyRestClose q) (fun _ => sc) := by
  intro i
  refine ⟨rfl, ?_⟩
  have hlen := vacancyRestBand_length_pos ha hq.1
  have hr := (hreg _ hq.2).1 i
  rw [vacancyRestShape_radial] at hr
  change ‖(orbitLength (vacancyRestClose q))⁻¹ • vacancyRestClose q i‖ ∈ _ at hr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlen), ← div_eq_inv_mul] at hr
  simp only [vacancyRestEnergy_eq, BH.frequency, mul_div_mul_left _ _ (vacancy_length_pos c).ne']
  exact ⟨(by norm_num : (1 / 10 : ℝ) < 165 / 1000).trans hr.1, hr.2⟩

theorem vacancyRestBand_disjoint {n : ℕ} (c : Constants) (a b a' b' : ℝ)
    {S T : Set (Shell (n + 1))} (h : Disjoint S T) :
    Disjoint (vacancyRestBand c a b S) (vacancyRestBand c a' b' T) :=
  Set.disjoint_left.mpr fun _ hS hT => Set.disjoint_left.mp h hS.2 hT.2

private def restBandIndicator {n : ℕ} (B : Set (Shell n)) : Shell n → ℂ :=
  B.indicator fun _ => ((√((volume : Measure (Shell n)).real B))⁻¹ : ℝ)

private theorem restBandIndicator_memLp {n : ℕ} {B : Set (Shell n)}
    (hB : MeasurableSet B) (hfin : volume B < ⊤) : MemLp (restBandIndicator B) 2 volume :=
  memLp_indicator_const _ hB.nullMeasurableSet _ (Or.inr hfin.ne)

/-- The constant profile on the rest band with inverse square-root volume
as its amplitude. -/
def vacancyRestVector {n : ℕ} {c : Constants} {a b : ℝ} {S : Set (Shell (n + 1))}
    (ha : 0 ≤ a) (hab : a < b)
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U) :
    Lp ℂ 2 (volume : Measure (Shell n)) :=
  (restBandIndicator_memLp (vacancyRestBand_isOpen c ha hS).measurableSet
    (vacancyRestBand_lt_top c (ha.trans hab.le) S)).toLp _

theorem vacancyRestVector_ae {n : ℕ} {c : Constants} {a b : ℝ} {S : Set (Shell (n + 1))}
    (ha : 0 ≤ a) (hab : a < b)
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U) :
    vacancyRestVector (c := c) ha hab hS =ᵐ[volume]
      (vacancyRestBand c a b S).indicator
        fun _ => (((√((volume : Measure (Shell n)).real (vacancyRestBand c a b S)))⁻¹ : ℝ) : ℂ) :=
  MemLp.coeFn_toLp _

theorem vacancyRestVector_norm {n : ℕ} {c : Constants} {a b : ℝ}
    {S : Set (Shell (n + 1))} (ha : 0 ≤ a) (hab : a < b)
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U)
    (hne : S.Nonempty) (hreg : ∀ y ∈ S, VacancyRegular y) :
    ‖vacancyRestVector (c := c) ha hab hS‖ = 1 := by
  let B := vacancyRestBand c a b S
  have hO : IsOpen B := vacancyRestBand_isOpen c ha hS
  have hp : 0 < volume B := vacancyRestBand_measure_pos c ha hab hS hne hreg
  have hf : volume B < ⊤ := vacancyRestBand_lt_top c (ha.trans hab.le) S
  have hs : 0 < √((volume : Measure (Shell n)).real B) :=
    Real.sqrt_pos.mpr (ENNReal.toReal_pos hp.ne' hf.ne)
  unfold vacancyRestVector
  rw [Lp.norm_toLp]
  change (eLpNorm (restBandIndicator B) 2 volume).toReal = 1
  rw [restBandIndicator, eLpNorm_indicator_const hO.measurableSet.nullMeasurableSet
    (by norm_num) (by norm_num), ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_enorm,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [← Real.sqrt_eq_rpow]
  exact inv_mul_cancel₀ hs.ne'

/-- Every chosen side has positive finite free-leg volume and a unit vector
on every positive-width energy band with nonnegative lower endpoint. -/
theorem VacancyOrbitFamily.restBand {n : ℕ} (P : VacancyOrbitFamily (n + 1))
    (k : ℕ) (c : Constants) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < volume (vacancyRestBand c a b (P.patch k).side) ∧
      volume (vacancyRestBand c a b (P.patch k).side) < ⊤ ∧
      ‖vacancyRestVector (c := c) ha hab (P.relativeOpen k)‖ = 1 := by
  exact ⟨vacancyRestBand_measure_pos c ha hab (P.relativeOpen k) (P.nonempty k) (P.regular k),
    vacancyRestBand_lt_top c (ha.trans hab.le) _,
    vacancyRestVector_norm ha hab (P.relativeOpen k) (P.nonempty k) (P.regular k)⟩


private theorem neg_mem_normalized {n : ℕ} {y : Shell n} (hy : y ∈ normalizedShapeSpace n) :
    -y ∈ normalizedShapeSpace n := by
  refine ⟨?_, ?_⟩
  · change ∑ i, -y i = 0
    rw [Finset.sum_neg_distrib, hy.1, neg_zero]
  · change ∑ i, ‖-y i‖ = 1
    simp only [norm_neg]
    exact hy.2

theorem VacancyOrbitFamily.mate_relativeOpen {n : ℕ} (P : VacancyOrbitFamily n) (k : ℕ) :
    ∃ U, IsOpen U ∧ (fun y : Shell n => -y) '' (P.patch k).side =
      normalizedShapeSpace n ∩ U := by
  obtain ⟨U, hU, hk⟩ := P.relativeOpen k
  refine ⟨(fun y : Shell n => -y) ⁻¹' U, hU.preimage continuous_neg, ?_⟩
  rw [hk]
  ext y
  constructor
  · rintro ⟨z, ⟨hz, hu⟩, rfl⟩
    exact ⟨neg_mem_normalized hz, by simpa only [mem_preimage, neg_neg] using hu⟩
  · rintro ⟨hy, hu⟩
    exact ⟨-y, ⟨neg_mem_normalized hy, hu⟩, neg_neg y⟩

theorem VacancyOrbitFamily.mate_regular {n : ℕ} (P : VacancyOrbitFamily n) (k : ℕ) :
    ∀ y ∈ (fun y : Shell n => -y) '' (P.patch k).side, VacancyRegular y := by
  rintro _ ⟨y, hy, rfl⟩
  exact vacancyRegular_neg (P.regular k y hy)

theorem VacancyOrbitFamily.mate_nonempty {n : ℕ} (P : VacancyOrbitFamily n) (k : ℕ) :
    ((fun y : Shell n => -y) '' (P.patch k).side).Nonempty :=
  (P.nonempty k).image _

theorem VacancyOrbitFamily.mate_invariant {n : ℕ} (P : VacancyOrbitFamily n)
    (k : ℕ) (R : VacancyRotation) (π : Equiv.Perm (Fin n)) (y : Shell n) :
    vacancyAct R π y ∈ (fun z : Shell n => -z) '' (P.patch k).side ↔
      y ∈ (fun z : Shell n => -z) '' (P.patch k).side := by
  have h (z : Shell n) : z ∈ (fun w : Shell n => -w) '' (P.patch k).side ↔
      -z ∈ (P.patch k).side := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [neg_neg] using hw
    · exact fun hz => ⟨-z, hz, neg_neg z⟩
  rw [h, h, ← vacancyAct_neg, P.invariant]

theorem VacancyOrbitFamily.shapes_invariant {n : ℕ} (P : VacancyOrbitFamily n)
    (k : ℕ) (R : VacancyRotation) (π : Equiv.Perm (Fin n)) (y : Shell n) :
    vacancyAct R π y ∈ (P.patch k).shapes ↔ y ∈ (P.patch k).shapes := by
  simp only [Patch.shapes, mem_union, P.invariant, P.mate_invariant]

/-- The reflected side has positive finite volume and a normalized profile
on the same rest energy band. -/
theorem VacancyOrbitFamily.restMateBand {n : ℕ} (P : VacancyOrbitFamily (n + 1))
    (k : ℕ) (c : Constants) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    let S := (fun y : Shell (n + 1) => -y) '' (P.patch k).side
    0 < volume (vacancyRestBand c a b S) ∧ volume (vacancyRestBand c a b S) < ⊤ ∧
      ‖vacancyRestVector (c := c) ha hab (P.mate_relativeOpen k)‖ = 1 := by
  intro S
  have hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U := P.mate_relativeOpen k
  exact ⟨vacancyRestBand_measure_pos c ha hab hS (P.mate_nonempty k) (P.mate_regular k),
    vacancyRestBand_lt_top c (ha.trans hab.le) _,
    vacancyRestVector_norm ha hab hS (P.mate_nonempty k) (P.mate_regular k)⟩

theorem vacancyRestVector_inner_eq_zero {n : ℕ} {c : Constants} {a b a' b' : ℝ}
    {S T : Set (Shell (n + 1))} (ha : 0 ≤ a) (hab : a < b) (ha' : 0 ≤ a') (hab' : a' < b')
    (hS : ∃ U, IsOpen U ∧ S = normalizedShapeSpace (n + 1) ∩ U)
    (hT : ∃ V, IsOpen V ∧ T = normalizedShapeSpace (n + 1) ∩ V) (hd : Disjoint S T) :
    inner ℂ (vacancyRestVector (c := c) ha hab hS) (vacancyRestVector (c := c) ha' hab' hT) = 0 := by
  rw [L2.inner_def]
  have he : (fun q => inner ℂ (vacancyRestVector (c := c) ha hab hS q)
      (vacancyRestVector (c := c) ha' hab' hT q)) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [vacancyRestVector_ae (c := c) ha hab hS,
      vacancyRestVector_ae (c := c) ha' hab' hT] with q hq hq'
    rw [hq, hq']
    by_cases h : q ∈ vacancyRestBand c a b S
    · have h' : q ∉ vacancyRestBand c a' b' T :=
        fun h' => Set.disjoint_left.mp (vacancyRestBand_disjoint c a b a' b' hd) h h'
      rw [indicator_of_notMem h', inner_zero_right]
    · rw [indicator_of_notMem h, inner_zero_left]
  rw [integral_congr_ae he, integral_zero]

/-! On the prior high strips the physical application requires a measurable family at fixed
energy and general total momentum. Its physical Lebesgue disintegration must agree in the
ordered chart with Haar rotation times shape measure after the density and permutation
factors are applied. The installation also requires the normalized isometries into the
symmetric Fock fibres. The bands here integrate over an open interval of energies at zero
total momentum in Cartesian free-leg coordinates. -/

end QG.Scalar.Binding
