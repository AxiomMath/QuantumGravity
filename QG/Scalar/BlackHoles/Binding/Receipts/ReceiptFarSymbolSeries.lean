import QG.ScalarModel.Oscillators
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Group.Integral

/-! Absolutely convergent separated Fourier series for the two retained
momentum legs of the far Wick symbol. -/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped BigOperators Classical ENNReal Topology

namespace QG.Scalar.Binding.ReceiptFarSymbolSeries

open ScalarModel

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

section Coefficients

variable {ι : Type*} [Fintype ι]

/-- Translation through `t` turns in one coordinate of the periodized cube. -/
def coordinateShift (i : ι) (t : ℝ) : UnitAddTorus ι := Pi.single i (t : UnitAddCircle)

omit [Fintype ι] in
private theorem coordinateShift_zero (i : ι) : coordinateShift i 0 = 0 := by
  simp [coordinateShift]

private theorem character_norm (n : ι → ℤ) (x : UnitAddTorus ι) : ‖mFourier n x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

private theorem character_add (n : ι → ℤ) (x y : UnitAddTorus ι) :
    mFourier n (x + y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, zsmul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem character_shift (n : ι → ℤ) (i : ι) (t : ℝ) :
    mFourier n (coordinateShift i t) = fourier (n i) (t : UnitAddCircle) := by
  simp only [mFourier, coordinateShift, ContinuousMap.coe_mk]
  refine Finset.prod_eq_single i (fun j _ hj => ?_) (fun hi => (hi (Finset.mem_univ i)).elim) |>.trans ?_
  · rw [Pi.single_eq_of_ne hj, fourier_eval_zero]
  · rw [Pi.single_eq_same]

private theorem mode_twist (f : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) (i : ι) (t : ℝ) :
    (∫ x : UnitAddTorus ι, mFourier (-n) x * f (x + coordinateShift i t)) =
      fourier (n i) (t : UnitAddCircle) * mFourierCoeff f n := by
  have hprod : fourier (n i) (t : UnitAddCircle) * fourier (-(n i)) (t : UnitAddCircle) = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  calc
    _ = ∫ x : UnitAddTorus ι, fourier (n i) (t : UnitAddCircle) *
        (mFourier (-n) (x + coordinateShift i t) * f (x + coordinateShift i t)) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      rw [character_add, character_shift, Pi.neg_apply]
      calc
        _ = 1 * (mFourier (-n) x * f (x + coordinateShift i t)) := (one_mul _).symm
        _ = _ := by rw [← hprod]; ring
    _ = _ := by
      rw [integral_const_mul, integral_add_right_eq_self (fun x => mFourier (-n) x * f x)]
      rfl

/-- A coordinate derivative multiplies the Fourier coefficient by its
frequency. This is the periodic integration-by-parts identity. -/
theorem coefficient_coordinate_deriv (f g : C(UnitAddTorus ι, ℂ)) (i : ι)
    (h : ∀ (x : UnitAddTorus ι) (t : ℝ),
      HasDerivAt (fun s => f (x + coordinateShift i s)) (g (x + coordinateShift i t)) t)
    (n : ι → ℤ) :
    mFourierCoeff g n = (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ)) * mFourierCoeff f n := by
  let F (t : ℝ) (x : UnitAddTorus ι) := mFourier (-n) x * f (x + coordinateShift i t)
  let G (t : ℝ) (x : UnitAddTorus ι) := mFourier (-n) x * g (x + coordinateShift i t)
  have hF (t : ℝ) : Continuous (F t) :=
    (mFourier (-n)).continuous.mul (f.continuous.comp (continuous_id.add continuous_const))
  have hG : Continuous (G 0) :=
    (mFourier (-n)).continuous.mul (g.continuous.comp (continuous_id.add continuous_const))
  have hb : ∀ᵐ x ∂volume, ∀ t : ℝ, t ∈ (univ : Set ℝ) → ‖G t x‖ ≤ ‖g‖ :=
    ae_of_all _ fun x t _ => by
      dsimp only [G]
      rw [norm_mul, character_norm, one_mul]
      exact g.norm_coe_le_norm _
  have hd : ∀ᵐ x ∂volume, ∀ t : ℝ, t ∈ (univ : Set ℝ) → HasDerivAt (F · x) (G t x) t :=
    ae_of_all _ fun x t _ => (h x t).const_mul _
  have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := 0) (F := F) (F' := G)
    (bound := fun _ => ‖g‖) univ_mem (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
    ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hG.aestronglyMeasurable hb (integrable_const _) hd).2
  have hEq : (fun t : ℝ => ∫ x, F t x) = (fun t : ℝ =>
      fourier (n i) (t : UnitAddCircle) * mFourierCoeff f n) := funext (mode_twist f n i)
  rw [hEq] at hInt
  have hChar := (hasDerivAt_fourier 1 (n i) (0 : ℝ)).mul_const (mFourierCoeff f n)
  have h' := hInt.unique hChar
  have hzero : fourier (n i) ((0 : ℝ) : UnitAddCircle) = 1 := by
    rw [AddCircle.coe_zero, fourier_eval_zero]
  simpa only [G, coordinateShift_zero, add_zero, Complex.ofReal_one, div_one, hzero,
    mul_one, mFourierCoeff, smul_eq_mul] using h'

private theorem coefficient_sup_le (f : C(UnitAddTorus ι, ℂ)) (n : ι → ℤ) :
    ‖mFourierCoeff f n‖ ≤ ‖f‖ := by
  unfold mFourierCoeff
  have h : ∀ᵐ x ∂(volume : Measure (UnitAddTorus ι)), ‖mFourier (-n) x • f x‖ ≤ ‖f‖ :=
    ae_of_all _ fun x => by simpa only [norm_smul, character_norm, one_mul] using f.norm_coe_le_norm x
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

private theorem coefficient_iterate (g : ℕ → C(UnitAddTorus ι, ℂ)) (i : ι) (r : ℕ)
    (h : ∀ j < r, ∀ (x : UnitAddTorus ι) (t : ℝ),
      HasDerivAt (fun s => g j (x + coordinateShift i s)) (g (j+1) (x + coordinateShift i t)) t)
    (n : ι → ℤ) : mFourierCoeff (g r) n =
      (2 * (Real.pi : ℂ) * Complex.I * (n i : ℂ))^r * mFourierCoeff (g 0) n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [coefficient_coordinate_deriv (g r) (g (r+1)) i (h r (Nat.lt_succ_self _)),
      ih (fun j hj => h j (hj.trans (Nat.lt_succ_self _))), pow_succ']
    ring

private def latticeEnvelope (r : ℕ) (n : ι → ℤ) : ℝ :=
  if n = 0 then 1 else ‖n‖⁻¹ ^ r

private theorem latticeEnvelope_nonneg (r : ℕ) (n : ι → ℤ) : 0 ≤ latticeEnvelope r n := by
  unfold latticeEnvelope
  split <;> positivity

private theorem latticeEnvelope_summable {r : ℕ} (hr : Fintype.card ι < r) :
    Summable (latticeEnvelope r : (ι → ℤ) → ℝ) := by
  let L := Submodule.span ℤ (range (Pi.basisFun ℝ ι))
  let e (n : ι → ℤ) : L := ⟨fun i => (n i : ℝ), by
    change (fun i => (n i : ℝ)) ∈ Submodule.span ℤ (range (Pi.basisFun ℝ ι))
    rw [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ]
    intro i
    exact ⟨n i, by simp only [Pi.basisFun_repr]; rfl⟩⟩
  have he : Function.Injective e := by
    intro n m h
    funext i
    exact Int.cast_injective (congrFun (congrArg Subtype.val h) i)
  have hN (n : ι → ℤ) : ‖e n‖ = ‖n‖ := by
    change ‖fun i => (n i : ℝ)‖ = ‖n‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg n)).2
      intro i
      rw [Int.norm_cast_real]
      exact norm_le_pi_norm n i
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (fun i => (n i : ℝ)))).2
      intro i
      exact (Int.norm_cast_real (n i)).symm.le.trans (norm_le_pi_norm (fun i => (n i : ℝ)) i)
  have hfin : Module.finrank ℤ L = Fintype.card ι := by
    rw [ZLattice.rank ℝ L, Module.finrank_fintype_fun_eq_card]
  have hS : Summable (fun n : ι → ℤ => ‖n‖⁻¹ ^ r) := by
    have h := (ZLattice.summable_norm_sub_inv_pow L r (hfin.trans_lt hr) 0).comp_injective he
    refine h.congr fun n => ?_
    change ‖(e n : ι → ℝ) - 0‖⁻¹ ^ r = _
    rw [sub_zero]
    change ‖e n‖⁻¹ ^ r = _
    rw [hN]
  have h0 : Summable (fun n : ι → ℤ => if n = 0 then (1 : ℝ) else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    rw [Finset.mem_singleton] at hn
    exact ite_eq_right hn
  refine (hS.add h0).congr ?_
  intro n
  by_cases hn : n = 0
  · subst n
    simp [latticeEnvelope, zero_pow (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hr))]
  · simp [latticeEnvelope, hn]

/-- An order above the product dimension bounds the absolute coefficient
sum by a dimension-dependent constant times the uniform zeroth and pure
directional derivative bounds on the unit-period torus. -/
theorem absolute_coefficients [Nonempty ι] {r : ℕ} (hr : Fintype.card ι < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(UnitAddTorus ι, ℂ)) (g : ι → ℕ → C(UnitAddTorus ι, ℂ))
      {D : ℝ}, ‖f‖ ≤ D → (∀ i, ‖g i r‖ ≤ D) → (∀ i, g i 0 = f) →
      (∀ i j, j < r → ∀ (x : UnitAddTorus ι) (t : ℝ),
        HasDerivAt (fun s => g i j (x + coordinateShift i s)) (g i (j+1) (x + coordinateShift i t)) t) →
      Summable (fun n => ‖mFourierCoeff f n‖) ∧ (∑' n, ‖mFourierCoeff f n‖) ≤ C * D := by
  let e := latticeEnvelope r (ι := ι)
  have hS := latticeEnvelope_summable (ι := ι) hr
  refine ⟨∑' n, e n, tsum_nonneg (latticeEnvelope_nonneg _), ?_⟩
  intro f g D hD hG h0 hDeriv
  have hle (n : ι → ℤ) : ‖mFourierCoeff f n‖ ≤ D * e n := by
    by_cases hn : n = 0
    · simpa only [e, latticeEnvelope, ite_eq_left hn, mul_one] using (coefficient_sup_le f n).trans hD
    · obtain ⟨i, hi⟩ := (IsGreatest.pi_norm n).1
      have hn₀ : 0 < ‖n‖ := norm_pos_iff.mpr hn
      have hc := coefficient_iterate (g i) i r (hDeriv i) n
      rw [h0 i] at hc
      have hnorm : (2 * Real.pi * ‖n‖)^r * ‖mFourierCoeff f n‖ ≤ D := by
        have h := (coefficient_sup_le (g i r) n).trans (hG i)
        rw [hc, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_intCast, ← Real.norm_eq_abs, Int.norm_cast_real,
          show ‖n i‖ = ‖n‖ from hi, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_ofNat] at h
        exact h
      have hp : ‖n‖ ^ r ≤ (2 * Real.pi * ‖n‖)^r := by
        apply pow_le_pow_left₀ hn₀.le
        exact le_mul_of_one_le_left hn₀.le (by linarith [Real.pi_gt_three])
      have h := (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hnorm
      dsimp only [e]
      rw [latticeEnvelope, ite_eq_right hn, inv_pow, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hn₀ _)).mpr (by simpa only [mul_comm] using h)
  have hsum := hS.mul_left D
  have hf := hsum.of_nonneg_of_le (fun n => norm_nonneg _) hle
  refine ⟨hf, (hf.tsum_le_tsum hle hsum).trans_eq ?_⟩
  rw [tsum_mul_left, mul_comm]

end Coefficients

section Cartesian

variable {ι : Type*}

/-- The quotient of normalized Cartesian coordinates by the unit periods. -/
def torusPoint (x : ι → ℝ) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

private theorem torusPoint_openQuotient :
    IsOpenQuotientMap (torusPoint : (ι → ℝ) → UnitAddTorus ι) :=
  IsOpenQuotientMap.piMap (fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples (1 : ℝ)))

private theorem torusPoint_add (x y : ι → ℝ) :
    torusPoint (x + y) = torusPoint x + torusPoint y := by
  funext i
  exact AddCircle.coe_add 1 (x i) (y i)

private theorem torusPoint_add_direction (x : ι → ℝ) (i : ι) (t : ℝ) :
    torusPoint (x + t • Pi.single i (1 : ℝ)) = torusPoint x + coordinateShift i t := by
  rw [torusPoint_add]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [torusPoint, coordinateShift]
  · simp [torusPoint, coordinateShift, Pi.single_eq_of_ne h]

private def descend (F : (ι → ℝ) → ℂ) (h : Continuous F)
    (hp : ∀ x y, torusPoint x = torusPoint y → F x = F y) : C(UnitAddTorus ι, ℂ) := by
  let q := torusPoint_openQuotient (ι := ι)
  refine ⟨F ∘ q.surjective.hasRightInverse.choose, q.continuous_comp_iff.mp ?_⟩
  have he : (F ∘ q.surjective.hasRightInverse.choose) ∘ torusPoint = F := by
    funext x
    exact hp _ _ (q.surjective.hasRightInverse.choose_spec (torusPoint x))
  rw [he]
  exact h

private theorem descend_apply (F : (ι → ℝ) → ℂ) (h : Continuous F)
    (hp : ∀ x y, torusPoint x = torusPoint y → F x = F y) (x : ι → ℝ) :
    descend F h hp (torusPoint x) = F x :=
  hp _ _ (torusPoint_openQuotient.surjective.hasRightInverse.choose_spec (torusPoint x))

variable [Fintype ι]

private def coordinateDerivative (F : (ι → ℝ) → ℂ) (i : ι) (j : ℕ) (x : ι → ℝ) : ℂ :=
  iteratedFDeriv ℝ j F x (fun _ => Pi.single i (1 : ℝ))

private theorem iteratedFDeriv_eq_of_torusPoint_eq {F : (ι → ℝ) → ℂ}
    (hp : ∀ x y, torusPoint x = torusPoint y → F x = F y)
    (j : ℕ) {x y : ι → ℝ} (h : torusPoint x = torusPoint y) :
    iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j F y := by
  have ht : torusPoint (y - x) = 0 := by
    have he : torusPoint (y - x) + torusPoint x = torusPoint x := by
      rw [← torusPoint_add, sub_add_cancel, h]
    exact add_right_cancel (he.trans (zero_add _).symm)
  have he : (fun z => F (z + (y - x))) = F := by
    funext z
    apply hp
    rw [torusPoint_add, ht, add_zero]
  calc
    iteratedFDeriv ℝ j F x = iteratedFDeriv ℝ j (fun z => F (z + (y - x))) x := by rw [he]
    _ = iteratedFDeriv ℝ j F y := by
      rw [iteratedFDeriv_comp_add_right, show x + (y - x) = y by abel]

/-- Descend a smooth, periodic Cartesian representative and build the required torus derivative tower. -/
theorem periodic_cartesian_derivatives {r : ℕ} (F : (ι → ℝ) → ℂ) (hF : ContDiff ℝ r F)
    (hp : ∀ x y, torusPoint x = torusPoint y → F x = F y)
    {D : ℝ} (h₀ : ∀ x, ‖F x‖ ≤ D) (hᵣ : ∀ x, ‖iteratedFDeriv ℝ r F x‖ ≤ D) :
    ∃ (f : C(UnitAddTorus ι, ℂ)) (g : ι → ℕ → C(UnitAddTorus ι, ℂ)),
      (∀ x, f (torusPoint x) = F x) ∧ ‖f‖ ≤ D ∧ (∀ i, ‖g i r‖ ≤ D) ∧ (∀ i, g i 0 = f) ∧
      (∀ i j, j < r → ∀ (x : UnitAddTorus ι) (t : ℝ),
        HasDerivAt (fun s => g i j (x + coordinateShift i s)) (g i (j+1) (x + coordinateShift i t)) t) := by
  let f := descend F hF.continuous hp
  have hc (i : ι) (j : ℕ) (hj : j ≤ r) : Continuous (coordinateDerivative F i j) :=
    (continuous_eval_const _).comp
      (hF.continuous_iteratedFDeriv (by exact_mod_cast hj))
  have hq (i : ι) (j : ℕ) (x y : ι → ℝ) (h : torusPoint x = torusPoint y) :
      coordinateDerivative F i j x = coordinateDerivative F i j y := by
    unfold coordinateDerivative
    rw [iteratedFDeriv_eq_of_torusPoint_eq hp j h]
  let g (i : ι) (j : ℕ) := if hj : j ≤ r then
    descend (coordinateDerivative F i j) (hc i j hj) (hq i j)
    else 0
  have hg (i : ι) (j : ℕ) (hj : j ≤ r) (x : ι → ℝ) :
      g i j (torusPoint x) = coordinateDerivative F i j x := by
    simp only [g, dite_eq_left hj, descend_apply]
  have hf (x : ι → ℝ) : f (torusPoint x) = F x := descend_apply F _ hp x
  have hD : 0 ≤ D := (norm_nonneg (F 0)).trans (h₀ 0)
  refine ⟨f, g, hf, (ContinuousMap.norm_le f hD).2 ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨y, rfl⟩ := torusPoint_openQuotient.surjective x
    simpa only [hf] using h₀ y
  · intro i
    apply (ContinuousMap.norm_le (g i r) hD).2
    intro x
    obtain ⟨y, rfl⟩ := torusPoint_openQuotient.surjective x
    rw [hg i r le_rfl]
    apply (ContinuousMultilinearMap.unit_le_opNorm _ ?_).trans (hᵣ y)
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro u
    simp [Pi.norm_single]
  · intro i
    ext x
    obtain ⟨y, rfl⟩ := torusPoint_openQuotient.surjective x
    rw [hg i 0 (Nat.zero_le r), hf]
    simp [coordinateDerivative]
  · intro i j hj x t
    obtain ⟨y, rfl⟩ := torusPoint_openQuotient.surjective x
    simp_rw [← torusPoint_add_direction, hg i j hj.le, hg i (j+1) hj]
    let v : ι → ℝ := Pi.single i (1 : ℝ)
    have hm : ContDiffAt ℝ (j + 1) F (y + t • v) := (hF.of_le (by exact_mod_cast hj)).contDiffAt
    have hd : Differentiable ℝ (fun s : ℝ => coordinateDerivative F i j (y + s • v)) := by
      apply ((hF.differentiable_iteratedFDeriv (by exact_mod_cast hj)).continuousMultilinear_apply_const _).comp
      fun_prop
    have hv := (hd t).hasDerivAt
    rw [show deriv (fun s : ℝ => coordinateDerivative F i j (y + s • v)) t =
      coordinateDerivative F i (j+1) (y + t • v) from hm.deriv_fderiv_add_smul] at hv
    exact hv

end Cartesian

section Cutoff

variable {ι : Type*} [Fintype ι]

private def unitCube : Set (ι → ℝ) := Metric.ball 0 (1 / 2)

private theorem torusPoint_injOn_unitCube :
    InjOn (torusPoint : (ι → ℝ) → UnitAddTorus ι) unitCube := by
  intro x hx y hy h
  funext i
  have hxnorm : ‖x‖ < 1 / 2 := by
    simpa [unitCube, Metric.mem_ball, dist_zero_right] using hx
  have hynorm : ‖y‖ < 1 / 2 := by
    simpa [unitCube, Metric.mem_ball, dist_zero_right] using hy
  have hIco (v : ι → ℝ) (hv : ‖v‖ < 1 / 2) :
      v i ∈ Ico (-1 / 2 : ℝ) (-1 / 2 + 1) := by
    have hi : |v i| < 1 / 2 := (Real.norm_eq_abs _ ▸ norm_le_pi_norm v i).trans_lt hv
    obtain ⟨hl, hr⟩ := abs_lt.mp hi
    exact ⟨by linarith, by linarith⟩
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hIco x hxnorm) (hIco y hynorm)).mp (congrFun h i)

private def periodize (F : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ :=
  if h : ∃ y ∈ unitCube, torusPoint y = torusPoint x then F h.choose else 0

private theorem periodize_eq_of_torusPoint_eq (F : (ι → ℝ) → ℂ) {x y : ι → ℝ}
    (h : torusPoint x = torusPoint y) : periodize F x = periodize F y := by
  simp only [periodize, h]

private theorem periodize_eq_on (F : (ι → ℝ) → ℂ) {x : ι → ℝ} (hx : x ∈ unitCube) :
    periodize F x = F x := by
  have h : ∃ y ∈ unitCube, torusPoint y = torusPoint x := ⟨x, hx, rfl⟩
  rw [periodize, dite_eq_left h, torusPoint_injOn_unitCube h.choose_spec.1 hx h.choose_spec.2]

private theorem periodize_eq_zero_of_not_mem_image (F : (ι → ℝ) → ℂ) {x : ι → ℝ}
    (hx : torusPoint x ∉ torusPoint '' tsupport F) : periodize F x = 0 := by
  unfold periodize
  split
  next h =>
    apply Function.notMem_support.mp
    intro hF
    exact hx ⟨h.choose, subset_closure hF, h.choose_spec.2⟩
  next => rfl

private theorem periodize_local {F : (ι → ℝ) → ℂ} (hs : tsupport F ⊆ unitCube) (x : ι → ℝ) :
    (periodize F =ᶠ[𝓝 x] (fun _ => 0)) ∨
      ∃ a : ι → ℝ, periodize F =ᶠ[𝓝 x] (fun z => F (z + a)) := by
  by_cases hx : torusPoint x ∈ torusPoint '' tsupport F
  · obtain ⟨y, hy, hyx⟩ := hx
    let a := y - x
    have hxy : x + a = y := by dsimp only [a]; abel
    have ha : torusPoint a = 0 := by
      have h : torusPoint x + torusPoint a = torusPoint x := by rw [← torusPoint_add, hxy, hyx]
      exact add_left_cancel (h.trans (add_zero _).symm)
    refine Or.inr ⟨a, ?_⟩
    have hn : ∀ᶠ z in 𝓝 x, z + a ∈ unitCube := by
      apply (continuous_id.add continuous_const).continuousAt
      change unitCube ∈ 𝓝 (x + a)
      rw [hxy]
      exact Metric.isOpen_ball.mem_nhds (hs hy)
    filter_upwards [hn] with z hz
    rw [← periodize_eq_on F hz]
    apply periodize_eq_of_torusPoint_eq
    rw [torusPoint_add, ha, add_zero]
  · refine Or.inl ?_
    have hc : IsCompact (tsupport F) :=
      (isCompact_closedBall (0 : ι → ℝ) (1 / 2)).of_isClosed_subset
        isClosed_closure (hs.trans Metric.ball_subset_closedBall)
    have hclosed : IsClosed (torusPoint '' tsupport F) :=
      (hc.image torusPoint_openQuotient.continuous).isClosed
    have hn : ∀ᶠ z in 𝓝 x, torusPoint z ∉ torusPoint '' tsupport F :=
      torusPoint_openQuotient.continuous.continuousAt (hclosed.isOpen_compl.mem_nhds hx)
    filter_upwards [hn] with z hz
    exact periodize_eq_zero_of_not_mem_image F hz

private theorem periodize_bounds {r : ℕ} {F : (ι → ℝ) → ℂ} (hF : ContDiff ℝ r F)
    (hs : tsupport F ⊆ unitCube) {D : ℝ} (h₀ : ∀ x, ‖F x‖ ≤ D)
    (hᵣ : ∀ x, ‖iteratedFDeriv ℝ r F x‖ ≤ D) :
    ContDiff ℝ r (periodize F) ∧ (∀ x, ‖periodize F x‖ ≤ D) ∧
      (∀ x, ‖iteratedFDeriv ℝ r (periodize F) x‖ ≤ D) := by
  have hD := (norm_nonneg (F 0)).trans (h₀ 0)
  suffices ∀ x, ContDiffAt ℝ r (periodize F) x ∧ ‖periodize F x‖ ≤ D ∧
      ‖iteratedFDeriv ℝ r (periodize F) x‖ ≤ D by
    exact ⟨contDiff_iff_contDiffAt.mpr (fun x => (this x).1), fun x => (this x).2.1,
      fun x => (this x).2.2⟩
  intro x
  rcases periodize_local hs x with hz | ⟨a, ha⟩
  · refine ⟨contDiff_const.contDiffAt.congr_of_eventuallyEq hz, ?_, ?_⟩
    · rw [hz.eq_of_nhds, norm_zero]
      exact hD
    · rw [(hz.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact hD
  · refine ⟨(hF.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq ha,
      ?_, ?_⟩
    · rw [ha.eq_of_nhds]
      exact h₀ _
    · rw [(ha.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_comp_add_right]
      exact hᵣ _

/-- A Cartesian cutoff supported strictly inside the unit cube periodizes without increasing
its uniform zeroth and highest derivative bounds. -/
theorem cut_cartesian_derivatives {r : ℕ} (F : (ι → ℝ) → ℂ) (hF : ContDiff ℝ r F)
    (hs : tsupport F ⊆ Metric.ball 0 (1 / 2)) {D : ℝ}
    (h₀ : ∀ x, ‖F x‖ ≤ D) (hᵣ : ∀ x, ‖iteratedFDeriv ℝ r F x‖ ≤ D) :
    ∃ (f : C(UnitAddTorus ι, ℂ)) (g : ι → ℕ → C(UnitAddTorus ι, ℂ)),
      (∀ x ∈ Metric.ball (0 : ι → ℝ) (1 / 2), f (torusPoint x) = F x) ∧
      ‖f‖ ≤ D ∧ (∀ i, ‖g i r‖ ≤ D) ∧ (∀ i, g i 0 = f) ∧
      (∀ i j, j < r → ∀ (x : UnitAddTorus ι) (t : ℝ),
        HasDerivAt (fun s => g i j (x + coordinateShift i s)) (g i (j+1) (x + coordinateShift i t)) t) := by
  obtain ⟨hFp, h₀p, hᵣp⟩ := periodize_bounds hF hs h₀ hᵣ
  obtain ⟨f, g, hf, hDb, hG, hg₀, hDeriv⟩ :=
    periodic_cartesian_derivatives (periodize F) hFp (fun _ _ => periodize_eq_of_torusPoint_eq F) h₀p hᵣp
  exact ⟨f, g, fun x hx => (hf x).trans (periodize_eq_on F hx), hDb, hG, hg₀, hDeriv⟩

end Cutoff


/-- The Cartesian coordinates of the two retained momentum legs. -/
abbrev TwoLeg := Axis ⊕ Axis

/-- A pair of integer vectors specifies the independent phases on the two legs. -/
abbrev LegFrequency := (Axis → ℤ) × (Axis → ℤ)

/-- Coordinates on the periodic cube of side `P` in physical momentum. -/
def cubePoint (P : ℝ) (k l : Space3) : UnitAddTorus TwoLeg :=
  Sum.elim (fun i => ((k i / P : ℝ) : UnitAddCircle))
    (fun i => ((l i / P : ℝ) : UnitAddCircle))

/-- The separated multiplier on a single leg. -/
def legPhase (P : ℝ) (n : Axis → ℤ) (k : Space3) : ℂ :=
  ∏ i, fourier (n i) ((k i / P : ℝ) : UnitAddCircle)

theorem legPhase_norm (P : ℝ) (n : Axis → ℤ) (k : Space3) : ‖legPhase P n k‖ = 1 := by
  simp only [legPhase, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]

theorem legPhase_eq_exp (P : ℝ) (n : Axis → ℤ) (k : Space3) :
    legPhase P n k = Complex.exp ((2 * (Real.pi : ℂ) * Complex.I / (P : ℂ)) *
      ∑ i, (n i : ℂ) * (k i : ℂ)) := by
  simp only [legPhase, fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum,
    Complex.ofReal_div, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private def legFrequencyEquiv : LegFrequency ≃ (TwoLeg → ℤ) :=
  (Equiv.sumArrowEquivProdArrow Axis Axis ℤ).symm

/-- The coefficient array indexed by the two retained vector frequencies. -/
def legCoefficient (f : C(UnitAddTorus TwoLeg, ℂ)) (n : LegFrequency) : ℂ :=
  mFourierCoeff f (legFrequencyEquiv n)

private theorem character_separates (P : ℝ) (n : LegFrequency) (k l : Space3) :
    mFourier (legFrequencyEquiv n) (cubePoint P k l) = legPhase P n.1 k * legPhase P n.2 l := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_sum_type, legPhase]
  rfl

/-- A smooth periodized two-leg symbol admits its separated Fourier expansion
pointwise. The absolute coefficient sum costs at most a fixed constant times
the maximum of the zeroth and pure seventh directional derivative bounds in
normalized coordinates on the product cube. -/
theorem separated_symbol_series :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : C(UnitAddTorus TwoLeg, ℂ)) (g : TwoLeg → ℕ → C(UnitAddTorus TwoLeg, ℂ))
      {D : ℝ}, ‖f‖ ≤ D → (∀ i, ‖g i 7‖ ≤ D) → (∀ i, g i 0 = f) →
      (∀ i j, j < 7 → ∀ (x : UnitAddTorus TwoLeg) (t : ℝ),
        HasDerivAt (fun s => g i j (x + coordinateShift i s)) (g i (j+1) (x + coordinateShift i t)) t) →
      Summable (fun n => ‖legCoefficient f n‖) ∧ (∑' n, ‖legCoefficient f n‖) ≤ C * D ∧
      ∀ (P : ℝ) (k l : Space3),
        HasSum (fun n => legCoefficient f n * (legPhase P n.1 k * legPhase P n.2 l))
          (f (cubePoint P k l)) := by
  obtain ⟨C, hC, hBound⟩ := absolute_coefficients (ι := TwoLeg) (r := 7) (by norm_num [TwoLeg, Axis])
  refine ⟨C, hC, fun f g D hD hG h0 hDeriv => ?_⟩
  obtain ⟨hs, hb⟩ := hBound f g hD hG h0 hDeriv
  refine ⟨legFrequencyEquiv.summable_iff.mpr hs, ?_, fun P k l => ?_⟩
  · exact (legFrequencyEquiv.tsum_eq (fun n => ‖mFourierCoeff f n‖)).le.trans hb
  · have h := hasSum_mFourier_series_apply_of_summable hs.of_norm (cubePoint P k l)
    apply HasSum.congr_fun (legFrequencyEquiv.hasSum_iff.mpr h)
    intro n
    simp only [Function.comp_apply, smul_eq_mul, character_separates, legCoefficient]

/-- The two physical momentum legs in Cartesian product coordinates. -/
def cartesianPair (k l : Space3) : TwoLeg → ℝ := Sum.elim (fun i => k i) (fun i => l i)

private theorem torusPoint_normalizedPair (P : ℝ) (k l : Space3) :
    torusPoint (P⁻¹ • cartesianPair k l) = cubePoint P k l := by
  funext i
  cases i <;> simp [torusPoint, cubePoint, cartesianPair, div_eq_mul_inv, mul_comm]

/-- A physical Cartesian symbol supported strictly inside a cube of side `P`
has a pointwise separated Fourier expansion throughout the cube. The bound
uses normalized Haar measure for the coefficients and charges `P^7` for
the operator norm of the seventh Fréchet derivative in the Cartesian sup norm. -/
theorem cut_cartesian_symbol_series :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ℝ}, 0 < P → ∀ (F : (TwoLeg → ℝ) → ℂ),
      ContDiff ℝ 7 F → tsupport F ⊆ Metric.ball 0 (P / 2) →
      ∀ {D₀ D₇ : ℝ}, (∀ x, ‖F x‖ ≤ D₀) → (∀ x, ‖iteratedFDeriv ℝ 7 F x‖ ≤ D₇) →
      ∃ a : LegFrequency → ℂ, Summable (fun n => ‖a n‖) ∧
        (∑' n, ‖a n‖) ≤ C * max D₀ (P ^ 7 * D₇) ∧
        ∀ (k l : Space3), cartesianPair k l ∈ Metric.ball 0 (P / 2) →
          HasSum (fun n => a n * (legPhase P n.1 k * legPhase P n.2 l)) (F (cartesianPair k l)) := by
  obtain ⟨C, hC, hseries⟩ := separated_symbol_series
  refine ⟨C, hC, ?_⟩
  intro P hP F hF hSupp D₀ D₇ h₀ h₇
  let L := P • ContinuousLinearMap.id ℝ (TwoLeg → ℝ)
  let F₁ := F ∘ L
  have hF₁ : ContDiff ℝ 7 F₁ := hF.comp L.contDiff
  have hhalf : P * (1 / 2) = P / 2 := by ring
  have hSupp₁ : tsupport F₁ ⊆ Metric.ball 0 (1 / 2) := by
    let e : (TwoLeg → ℝ) ≃ₜ (TwoLeg → ℝ) := Homeomorph.smulOfNeZero P hP.ne'
    change tsupport (F ∘ e) ⊆ _
    rw [tsupport_comp_eq_preimage F e]
    intro x hx
    have he := hSupp hx
    change dist (P • x) 0 < P / 2 at he
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hP] at he
    rw [Metric.mem_ball, dist_zero_right]
    exact (mul_lt_mul_iff_right₀ hP).mp (by simpa only [hhalf] using he)
  have hF₁₀ (x : TwoLeg → ℝ) : ‖F₁ x‖ ≤ max D₀ (P ^ 7 * D₇) :=
    (h₀ (L x)).trans (le_max_left _ _)
  have hL : ‖L‖ ≤ P := by
    rw [show ‖L‖ = ‖P‖ * ‖ContinuousLinearMap.id ℝ (TwoLeg → ℝ)‖ from norm_smul _ _,
      Real.norm_eq_abs, abs_of_pos hP]
    exact mul_le_of_le_one_right hP.le ContinuousLinearMap.norm_id_le
  have hF₁₇ (x : TwoLeg → ℝ) :
      ‖iteratedFDeriv ℝ 7 F₁ x‖ ≤ max D₀ (P ^ 7 * D₇) := by
    rw [L.iteratedFDeriv_comp_right hF x (by norm_num)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply le_trans _ (le_max_right D₀ _)
    rw [mul_comm (P ^ 7)]
    exact mul_le_mul (h₇ _) (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity)
      ((norm_nonneg _).trans (h₇ (L x)))
  obtain ⟨f, g, hmatch, hnorm, hnormG, hG, hDeriv⟩ :=
    cut_cartesian_derivatives F₁ hF₁ hSupp₁ hF₁₀ hF₁₇
  obtain ⟨ha, hBound, hSum⟩ := hseries f g hnorm hnormG hG hDeriv
  refine ⟨legCoefficient f, ha, hBound, fun k l hk => ?_⟩
  have hy : P⁻¹ • cartesianPair k l ∈ Metric.ball 0 (1 / 2) := by
    rw [Metric.mem_ball, dist_zero_right] at hk ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP)]
    apply (mul_lt_mul_iff_right₀ hP).mp
    rwa [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul, hhalf]
  have hEq : f (cubePoint P k l) = F (cartesianPair k l) := by
    rw [← torusPoint_normalizedPair, hmatch _ hy]
    change F (P • (P⁻¹ • cartesianPair k l)) = _
    rw [smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
  rw [← hEq]
  exact hSum P k l

/-- If the installed two-leg coefficient equals the separated symbol on the
chosen bands after extracting the marked wave at the reflected sum momentum,
the expansion multiplies only the two retained legs by pure phases. -/
theorem installed_kernel_expansion {f : C(UnitAddTorus TwoLeg, ℂ)} {P : ℝ}
    (hs : ∀ (k l : Space3),
      HasSum (fun n => legCoefficient f n * (legPhase P n.1 k * legPhase P n.2 l)) (f (cubePoint P k l)))
    (K : Space3 → Space3 → ℂ) (w : Space3 → ℂ) (scale : ℂ) (U V : Set Space3)
    (hK : ∀ k ∈ U, ∀ l ∈ V, K k l = (scale * w (-k-l)) * f (cubePoint P k l)) :
    ∀ k ∈ U, ∀ l ∈ V,
      HasSum (fun n => legCoefficient f n * ((scale * w (-k-l)) *
        (legPhase P n.1 k * legPhase P n.2 l))) (K k l) := by
  intro k hk l hl
  rw [hK k hk l hl]
  exact ((hs k l).mul_left (scale * w (-k-l))).congr_fun (fun n => by ring)


/-- On the retained bands, insert the installed scale and marked wave after expanding
the cut Cartesian symbol. The supplied equality identifies the installed kernel. -/
theorem cut_cartesian_kernel_expansion :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : ℝ}, 0 < P → ∀ (F : (TwoLeg → ℝ) → ℂ),
      ContDiff ℝ 7 F → tsupport F ⊆ Metric.ball 0 (P / 2) →
      ∀ {D₀ D₇ : ℝ}, (∀ x, ‖F x‖ ≤ D₀) → (∀ x, ‖iteratedFDeriv ℝ 7 F x‖ ≤ D₇) →
      ∀ (K : Space3 → Space3 → ℂ) (w : Space3 → ℂ) (scale : ℂ) (U V : Set Space3),
      (∀ k ∈ U, ∀ l ∈ V, cartesianPair k l ∈ Metric.ball 0 (P / 2)) →
      (∀ k ∈ U, ∀ l ∈ V, K k l = (scale * w (-k-l)) * F (cartesianPair k l)) →
      ∃ a : LegFrequency → ℂ, Summable (fun n => ‖a n‖) ∧
        (∑' n, ‖a n‖) ≤ C * max D₀ (P ^ 7 * D₇) ∧
        ∀ k ∈ U, ∀ l ∈ V,
          HasSum (fun n => a n * ((scale * w (-k-l)) *
            (legPhase P n.1 k * legPhase P n.2 l))) (K k l) := by
  obtain ⟨C, hC, hSeries⟩ := cut_cartesian_symbol_series
  refine ⟨C, hC, ?_⟩
  intro P hP F hF hSupp D₀ D₇ h₀ h₇ K w scale U V hBands hK
  obtain ⟨a, ha, hBound, hSum⟩ := hSeries hP F hF hSupp h₀ h₇
  refine ⟨a, ha, hBound, fun k hk l hl => ?_⟩
  rw [hK k hk l hl]
  exact ((hSum k l (hBands k hk l hl)).mul_left (scale * w (-k-l))).congr_fun (fun n => by ring)

end QG.Scalar.Binding.ReceiptFarSymbolSeries
