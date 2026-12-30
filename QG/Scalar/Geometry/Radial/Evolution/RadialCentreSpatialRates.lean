import QG.Scalar.Geometry.Radial.Evolution.RadialCentreScalarTime
import QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedConstraintRay
import QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
import QG.Scalar.Geometry.MassVariation.MassRayCompactEntranceJets

/-! Uniform weighted spatial estimates for the two actual scalar ADM rates. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

open private compact_profile_spatial_decay bracket_ge_one from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler
open private radialDecayWeight from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierEuler
open private profile_smooth from QG.Scalar.Geometry.Radial.Mesh.RadialCompactFourierTail
open private spatialDerivative_add_of_order from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedConstraintRay
open private spatialDifferentialWord_const_smul from QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets

private theorem product_word_count (l : List Axis) : (productLists l).length = 2 ^ l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [productLists, List.length_cons, List.length_append, List.length_map, ih,
      pow_succ, mul_two]

private theorem word_scale (c : ℝ) (f : Function3) (l : List Axis) :
    spatialDerivative (c • f) l = c • spatialDerivative f l := by
  rw [← spatialDifferentialWord_real, spatialDifferentialWord_const_smul, spatialDifferentialWord_real]

private def SpatialBounds {ι : Type*} (w : Function3) (f : ι → Function3) : Prop :=
  (∀ t (n : ℕ), ContDiff ℝ n (f t)) ∧
    ∀ n, ∃ B ≥ (0 : ℝ), ∀ t (l : List Axis), l.length ≤ n → ∀ x,
        ‖spatialDerivative (f t) l x‖ ≤ B * w x

private theorem word_append (f : Function3) (l : List Axis) (i : Axis) :
    spatialDerivative (partialD f i) l = spatialDerivative f (l ++ [i]) := by
  simp only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]

private theorem SpatialBounds.alongAxis {ι : Type*} {w : Function3} {f : ι → Function3}
    (hf : SpatialBounds w f) (i : Axis) :
    SpatialBounds w (fun t => partialD (f t) i) := by
  refine ⟨fun t n => spatial_smooth (hf.1 t) [i] n, fun n => ?_⟩
  obtain ⟨B,hB,h⟩ := hf.2 (n+1)
  exact ⟨B,hB,fun t l hl x => by rw [word_append]; exact h t _ (by simpa using hl) x⟩

private theorem weighted_product_bound {f g w : Function3}
    (hf : ∀ n : ℕ, ContDiff ℝ n f) (hg : ∀ n : ℕ, ContDiff ℝ n g)
    {B C : ℝ} (hB : 0 ≤ B) (l : List Axis)
    (hF : ∀ a : List Axis, a.length ≤ l.length → ∀ x, ‖spatialDerivative f a x‖ ≤ B)
    (hG : ∀ a : List Axis, a.length ≤ l.length → ∀ x, ‖spatialDerivative g a x‖ ≤ C * w x)
    (x : Space3) : ‖spatialDerivative (fun x => f x * g x) l x‖ ≤ 2 ^ l.length * (B * C) * w x := by
  rw [spatial_product hf hg]
  simp_rw [sum_map_eq_finset]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (productLists l).length, B * (C * w x) := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁,h₂,_⟩ := productLists_spec (List.getElem_mem i.isLt)
      rw [norm_mul]
      exact mul_le_mul (hF _ h₁.length_le x) (hG _ h₂.length_le x) (norm_nonneg _) hB
    _ = 2 ^ l.length * (B * C) * w x := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        product_word_count, Nat.cast_pow, Nat.cast_ofNat]
      ring

private theorem SpatialBounds.mul {ι : Type*} {w : Function3} {f g : ι → Function3}
    (hf : SpatialBounds 1 f) (hg : SpatialBounds w g) (hw : ∀ x, 0 ≤ w x) :
    SpatialBounds w (fun t x => f t x * g t x) := by
  refine ⟨fun t n => (hf.1 t n).mul (hg.1 t n), fun n => ?_⟩
  obtain ⟨B,hB,hf'⟩ := hf.2 n
  obtain ⟨C,hC,hg'⟩ := hg.2 n
  refine ⟨2 ^ n * (B*C), by positivity, fun t l hl x => ?_⟩
  apply (weighted_product_bound (hf.1 t) (hg.1 t) hB l
    (fun a ha z => by simpa using hf' t a (ha.trans hl) z)
    (fun a ha => hg' t a (ha.trans hl)) x).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (mul_nonneg hB hC)) (hw x)

private theorem SpatialBounds.add {ι : Type*} {w : Function3} {f g : ι → Function3}
    (hf : SpatialBounds w f) (hg : SpatialBounds w g) :
    SpatialBounds w (fun t => f t + g t) := by
  refine ⟨fun t n => (hf.1 t n).add (hg.1 t n), fun n => ?_⟩
  obtain ⟨B,hB,hf'⟩ := hf.2 n
  obtain ⟨C,hC,hg'⟩ := hg.2 n
  refine ⟨B+C, by positivity, fun t l hl x => ?_⟩
  rw [spatialDerivative_add_of_order l (hf.1 t _) (hg.1 t _), Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf' t l hl x) (hg' t l hl x))

private theorem SpatialBounds.sum {ι α : Type*} {w : Function3} {f : α → ι → Function3}
    (s : Finset α) (hf : ∀ i ∈ s, SpatialBounds w (f i)) :
    SpatialBounds w (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => by simpa using (contDiff_const (c := (0 : ℝ))), fun n => ⟨0, le_rfl, ?_⟩⟩
    intro t l hl x
    simp only [Finset.sum_empty]
    change ‖spatialDerivative (0 : Function3) l x‖ ≤ 0 * w x
    rw [spatialDerivative_zero]
    simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    change SpatialBounds w (fun t => f i t + fun x => ∑ j ∈ s, f j t x)
    exact (hf i (Finset.mem_insert_self _ _)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem SpatialBounds.rpow {ι : Type*} {f : ι → Function3}
    (hf : SpatialBounds 1 f) (hlo : ∀ t x, 1 ≤ f t x) (p : ℝ) :
    SpatialBounds 1 (fun t x => f t x ^ p) := by
  have hpos (t : ι) (x : Space3) : 0 < f t x := zero_lt_one.trans_le (hlo t x)
  have hs (q : ℝ) (t : ι) (n : ℕ) : ContDiff ℝ n (fun x => f t x ^ q) :=
    (hf.1 t n).rpow_const_of_ne (fun x => (hpos t x).ne')
  refine ⟨hs p, ?_⟩
  have h (n : ℕ) (q : ℝ) : ∃ B ≥ (0 : ℝ), ∀ t (l : List Axis), l.length ≤ n → ∀ x,
      ‖spatialDerivative (fun x => f t x ^ q) l x‖ ≤ B := by
    induction n generalizing q with
    | zero =>
      obtain ⟨B,hB,hf'⟩ := hf.2 0
      refine ⟨B ^ (max q 0), Real.rpow_nonneg hB _, fun t l hl x => ?_⟩
      obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
      have hb' : f t x ≤ B := by
        have he := hf' t [] (by simp) x
        simpa only [spatialDerivative, List.foldr_nil, Real.norm_of_nonneg (hpos t x).le,
          Pi.one_apply, mul_one] using he
      change ‖f t x ^ q‖ ≤ _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hpos t x).le _)]
      exact (Real.rpow_le_rpow_of_exponent_le (hlo t x) (le_max_left _ _)).trans
        (Real.rpow_le_rpow (hpos t x).le hb' (le_max_right _ _))
    | succ n ih =>
      obtain ⟨A,hA,hA'⟩ := ih q
      obtain ⟨B,hB,hB'⟩ := ih (q-1)
      obtain ⟨C,hC,hC'⟩ := hf.2 (n+1)
      let D := 2 ^ n * (B*C)
      refine ⟨max A (|q| * D), hA.trans (le_max_left _ _), fun t l hl x => ?_⟩
      rcases l.eq_nil_or_concat' with rfl | ⟨l,i,rfl⟩
      · exact (hA' t [] (by simp) x).trans (le_max_left _ _)
      have hl' : l.length ≤ n := by simpa using hl
      have hd : partialD (fun x => f t x ^ q) i =
          q • (fun x => f t x ^ (q - 1) * partialD (f t) i x) := by
        funext y
        have hdy := ((Real.hasDerivAt_rpow_const (x := f t y) (p := q)
          (Or.inl (hpos t y).ne')).comp_hasFDerivAt y
          ((hf.1 t 1).differentiable one_ne_zero y).hasFDerivAt)
        change fderiv ℝ ((fun r : ℝ => r ^ q) ∘ f t) y (axis i) = _
        rw [hdy.fderiv]
        simp only [partialD, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]
        ring
      rw [← word_append, hd, word_scale, Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs q]
      apply (mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)).trans (le_max_right _ _)
      have hG (a : List Axis) (ha : a.length ≤ l.length) (z : Space3) :
          ‖spatialDerivative (partialD (f t) i) a z‖ ≤ C * (1 : Function3) z := by
        rw [word_append]
        exact hC' t _ (by simpa using ha.trans hl') z
      apply (weighted_product_bound (hs (q-1) t) (fun m => spatial_smooth (hf.1 t) [i] m)
        hB l (fun a ha => hB' t a (ha.trans hl')) hG x).trans
      rw [show (1 : Function3) x = 1 from rfl, mul_one]
      change 2 ^ l.length * (B*C) ≤ 2 ^ n * (B*C)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hl') (mul_nonneg hB hC)
  simpa only [Pi.one_apply, mul_one] using fun n => h n p

private theorem one_add_bound {ι : Type*} {f : ι → Function3} (hf : SpatialBounds 1 f) :
    SpatialBounds 1 (fun t => 1 + f t) := by
  have hone : SpatialBounds 1 (fun _ : ι => (1 : Function3)) := by
    refine ⟨fun _ _ => contDiff_const, fun n => ⟨1, zero_le_one, ?_⟩⟩
    intro t l hl x
    have hw : ∀ a : List Axis, spatialDerivative (1 : Function3) a = if a = [] then 1 else 0 := by
      intro a
      induction a with
      | nil => rfl
      | cons i a ih =>
        change partialD (spatialDerivative 1 a) i = _
        rw [ih]
        simp only [List.cons_ne_nil, ite_false]
        split_ifs <;> funext y <;> simp [partialD, Pi.one_def]
    rw [hw]
    split_ifs <;> simp
  exact hone.add hf

private theorem radial_scalar_profile_spatialBounds {P : ScalarModel.BH.Shape} {δ J : ℝ}
    {g : ScalarModel.BH.Geometry P δ} (A : Canonical.BH.Continuation g J) {K : Set ℝ}
    (hK : IsCompact K) (q : Option Axis) :
    SpatialBounds radialDecayWeight (fun t : K => sliceProfile (A.y t) q) := by
  refine ⟨fun t n => contDiff_infty.mp (profile_smooth (A.lift t).2.1 q) n, fun n => ?_⟩
  choose D hD h using fun k => compact_profile_spatial_decay A hK k
  refine ⟨∑ k ∈ Finset.range (n+1), D k, Finset.sum_nonneg (fun k _ => hD k), fun t l hl x => ?_⟩
  rw [Real.norm_eq_abs]
  refine (h l.length t t.property q l rfl x).trans ?_
  have hx : 0 < ScalarModel.bracket x := zero_lt_one.trans_le (bracket_ge_one x)
  unfold radialDecayWeight
  rw [← div_eq_mul_inv]
  apply le_trans (div_le_div_of_nonneg_left (hD _) (pow_pos hx _)
    (pow_le_pow_right₀ (bracket_ge_one x) (by omega : 4 ≤ 4 + l.length)))
  exact div_le_div_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_range.mpr (by omega))) (by positivity)

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- At each finite order both scalar rates have spatial decay dominated
by one integrable envelope, with a constant uniform on the compact
date set. The spatial words use the original Cartesian derivatives. -/
theorem radial_centre_scalar_rate_spatial_bound (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (q : Bool) (l : List Axis), l.length ≤ n → ∀ x,
      ‖spatialDerivative (fun z =>
        deriv (fun s => if q then position (A.y s) sc z else velocity (A.y s) sc z) t) l x‖
        ≤ C * radialDecayWeight x := by
  let a (t : K) := A.a t
  let u (t : K) : Function3 := 1 + (a t).1.1
  let N (t : K) : Function3 := 1 + (a t).2.1
  let v (i : Axis) (t : K) := (a t).2.2 i
  let f (q : Option Axis) (t : K) := sliceProfile (A.y t) q
  have haux (q : AuxiliarySlot) : SpatialBounds 1 (fun t : K => auxiliarySlot (a t) q) := by
    refine ⟨fun t n => ((A.lift t).2.2.2.2.2.1.regular _ (auxiliarySlot_mem (a t) q)).1 n,
      fun n => ?_⟩
    obtain ⟨B,hB,h⟩ := continuation_centre_auxiliary_spatialDerivative_norms_on_compact A hK n
    exact ⟨B,hB,fun t l hl x => by simpa only [Pi.one_apply, mul_one] using (h t t.property q l hl).1 x⟩
  have hu : SpatialBounds 1 u := one_add_bound (haux (false, none))
  have hN : SpatialBounds 1 N := one_add_bound (haux (true, none))
  have hv (i : Axis) : SpatialBounds 1 (v i) := haux (true, some i)
  have hf (q : Option Axis) : SpatialBounds radialDecayWeight (f q) := radial_scalar_profile_spatialBounds A hK q
  have hw (x : Space3) : 0 ≤ radialDecayWeight x := by unfold radialDecayWeight ScalarModel.bracket; positivity
  have hOne (x : Space3) : 0 ≤ (1 : Function3) x := zero_le_one
  have hu1 (t : K) (x : Space3) : 1 ≤ u t x := by
    change 1 ≤ 1 + (A.a t).1.1 x
    rw [((A.lift t).2.2.2.1 x).1]
    have hψ := regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
    linarith only [one_le_pow₀ hψ (n := 4)]
  let scalarPositionRate (t : K) (x : Space3) :=
    (N t x * u t x ^ (-3 / 2 : ℝ)) * f none t x + ∑ i : Axis, v i t x * f (some i) t x
  let scalarCurrent (i : Axis) (t : K) (x : Space3) :=
    (N t x * u t x ^ (1 / 2 : ℝ)) * f (some i) t x + v i t x * f none t x
  let scalarVelocityRate (t : K) (x : Space3) := ∑ i : Axis, partialD (scalarCurrent i t) i x
  have hPos : SpatialBounds radialDecayWeight scalarPositionRate :=
    ((hN.mul (hu.rpow hu1 (-3/2)) hOne).mul (hf none) hw).add
      (SpatialBounds.sum Finset.univ fun i _ => (hv i).mul (hf (some i)) hw)
  have hCur (i : Axis) : SpatialBounds radialDecayWeight (scalarCurrent i) :=
    ((hN.mul (hu.rpow hu1 (1/2)) hOne).mul (hf (some i)) hw).add ((hv i).mul (hf none) hw)
  have hVel : SpatialBounds radialDecayWeight scalarVelocityRate :=
    SpatialBounds.sum Finset.univ fun i _ => (hCur i).alongAxis i
  obtain ⟨B,hB,hb⟩ := hPos.2 n
  obtain ⟨D,hD,hd⟩ := hVel.2 n
  refine ⟨max B D, hB.trans (le_max_left _ _), fun t ht q l hl x => ?_⟩
  let s : K := ⟨t,ht⟩
  have hψ (z : Space3) : 1 ≤ conf (A.D t) ‖z‖ :=
    regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) z
  have hu' (z : Space3) : u s z = conf (A.D t) ‖z‖ ^ 4 := by
    change 1 + (A.a t).1.1 z = _
    rw [((A.lift t).2.2.2.1 z).1]
    ring
  have h₆ (z : Space3) : u s z ^ (-3 / 2 : ℝ) = (conf (A.D t) ‖z‖ ^ 6)⁻¹ := by
    rw [hu', ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (hψ z))]
    rw [show (↑(4 : ℕ) : ℝ) * (-3/2) = -(↑(6 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (zero_le_one.trans (hψ z)), Real.rpow_natCast]
  have h₂ (z : Space3) : u s z ^ (1 / 2 : ℝ) = conf (A.D t) ‖z‖ ^ 2 := by
    rw [hu', ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (hψ z))]
    rw [show (↑(4 : ℕ) : ℝ) * (1/2) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hEq₁ : (fun z => deriv (fun r => position (A.y r) sc z) t) = scalarPositionRate s := by
    funext z
    rw [(radial_centre_scalar_temporal_rates A t z).1.deriv]
    dsimp only [scalarPositionRate]
    rw [h₆ z]
    rfl
  have hEq₂ : (fun z => deriv (fun r => velocity (A.y r) sc z) t) = scalarVelocityRate s := by
    funext z
    rw [(radial_centre_scalar_temporal_rates A t z).2.deriv]
    simp only [scalarVelocityRate, divergence, scalarCurrent, h₂, N, s, a, f, sliceProfile, v]
    rfl
  cases q
  · simp only [Bool.false_eq_true, ite_false, hEq₂]
    exact (hd s l hl x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x))
  · simp only [ite_true, hEq₁]
    exact (hb s l hl x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw x))

end QG.Scalar.Geometry.Dirichlet
