import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhaseGraph
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberOrdering
import QG.Scalar.Laboratory.Resets.CylinderNumberTransport
import QG.Scalar.Laboratory.Resets.PaddedCubic
import QG.Spectral.Cuts

/-! Ordered white cubic on the original ordinary number graph. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace Topology
open QG.ScalarModel QG.Oscillator QG.Boson QG.Scalar.Laboratory QG.Recognition QG.Spectral
open QG.Canonical.CompactModes (numberGraph)
open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors originalNumber_projection WhiteTensor
  WickGraphBound wickGraphBound_of_coefficients tensorCoeff tensorPoly markedTensor)
open QG.Scalar.Evaporation.TerminalMarkedProjection (shellError)
open private tensorCoeff_of_eval_symm tensorCoeff_cut_symm tensorCoeff_sub_symm
  markedTensor_symm₁ markedTensor_symm₂ from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhaseGraph

namespace QG.Scalar.Evaporation.TerminalWickGraphBound

open private mixedWeight mixed_inv_sq_bound weight_create_shift weight_wickUp_shift
  norm_of_core_pairing from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberCore
open private shifted_level from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberLowering
open private whiteLetter from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberOrdering
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private stdRead stdRead_apply from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private CylinderTests coordinateTest coordinateTest_ae fockTest coordinateChar_total
  coordinateTest_total cylinderVacuumEmbedding cylinderVacuumEmbedding_test
  from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private ordinarySpectrum cylinderNumber_bounded from QG.Scalar.Laboratory.Resets.CylinderNumberTransport

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

set_option maxHeartbeats 400000

private theorem weight_annihilate_shift (f : ℕ → ℝ) (i : Fin n) :
    Oscillator.weight hh U (fun m => f (Oscillator.level m)) * annihilate hbar i =
      annihilate hbar i * Oscillator.weight hh U (fun m => f (Oscillator.level m - 1)) := by
  apply (polyBasis hh U).ext
  intro m
  by_cases hi : m i = 0
  · simp [polyBasis_apply, Module.End.mul_apply, weight_unitPoly, unitPoly_annihilate hh U, hi]
  · simp only [polyBasis_apply, Module.End.mul_apply, weight_unitPoly, map_smul,
      unitPoly_annihilate hh U, shifted_level (Nat.pos_of_ne_zero hi)]
    exact smul_comm _ _ _

private theorem weight_wickMixed_shift (f : ℕ → ℝ) (K : WickKernel n) (p : CorePoly n) :
    Oscillator.weight hh U (fun m => f (Oscillator.level m)) (wickMixed hbar K p) =
      wickMixed hbar K (Oscillator.weight hh U (fun m => f (Oscillator.level m - 1 + 1)) p) := by
  simp only [wickMixed, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro ij _
  have h₁ := LinearMap.congr_fun (weight_create_shift hh U f ij.1) (annihilate hbar ij.2 p)
  have h₂ := LinearMap.congr_fun (weight_annihilate_shift hh U (fun d => f (d + 1)) ij.2) p
  exact congrArg (K ij • ·) (h₁.trans (congrArg (create hbar ij.1) h₂))

private theorem weight_wickDown_shift (f : ℕ → ℝ) (K : WickKernel n) (p : CorePoly n) :
    Oscillator.weight hh U (fun m => f (Oscillator.level m)) (wickDown hbar K p) =
      wickDown hbar K (Oscillator.weight hh U (fun m => f (Oscillator.level m - 1 - 1)) p) := by
  simp only [wickDown, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply,
    map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro ij _
  have h₁ := LinearMap.congr_fun (weight_annihilate_shift hh U f ij.2)
    (annihilate hbar ij.1 p)
  have h₂ := LinearMap.congr_fun (weight_annihilate_shift hh U (fun d => f (d - 1)) ij.1) p
  exact congrArg (K ij • ·) (h₁.trans (congrArg (annihilate hbar ij.2) h₂))

local notation "W" => Oscillator.weight hh U (powerWeight 1)
local notation "W₃" => Oscillator.weight hh U (halfWeight 3)
local notation "M" => Oscillator.weight hh U (fun m => mixedWeight (Oscillator.level m))

private theorem weighted_core_le (s : ℕ → ℕ) (hs : ∀ d, s d ≤ d + 2) (p : CorePoly n) :
    ‖core hh U (W (Oscillator.weight hh U (fun m => mixedWeight (s (Oscillator.level m))) p))‖ ≤
      2 * ‖core hh U (W₃ p)‖ := by
  change ‖core hh U ((W * Oscillator.weight hh U (fun m => mixedWeight (s (Oscillator.level m)))) p)‖ ≤ _
  rw [← weight_mul]
  have h := weight_norm_scaled_le hh U (s := 1) (t := 2)
    (a := fun m => powerWeight 1 m * mixedWeight (s (Oscillator.level m))) (b := halfWeight 3)
    (by norm_num) (fun m => ?_) p
  · simpa only [abs_one, one_mul] using h
  · have hle : (s (Oscillator.level m) : ℝ) ≤ (Oscillator.level m : ℝ) + 2 := by
      exact_mod_cast hs (Oscillator.level m)
    have hr : mixedWeight (s (Oscillator.level m)) ≤ 2 * Real.sqrt (1 + (Oscillator.level m : ℝ)) := by
      unfold mixedWeight
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Oscillator.level m)]
    have hm : 0 ≤ mixedWeight (s (Oscillator.level m)) := Real.sqrt_nonneg _
    rw [one_mul, abs_of_nonneg (mul_nonneg (powerWeight_pos 1 m).le hm),
      powerWeight, pow_one, halfWeight, pow_succ, Real.sq_sqrt (by positivity)]
    calc
      _ ≤ (1 + (Oscillator.level m : ℝ)) * (2 * Real.sqrt (1 + (Oscillator.level m : ℝ))) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring

private theorem weighted_quadratic (K : WickKernel n) (p : CorePoly n) :
    ‖core hh U (M (wickQuadratic hbar K p))‖ ≤
      12 * Real.sqrt (wickKernelSq K) * ‖core hh U (W₃ p)‖ := by
  have hUp : ‖core hh U (M (wickUp hbar K p))‖ ≤
      3 * Real.sqrt (wickKernelSq K) * (2 * ‖core hh U (W₃ p)‖) := by
    rw [weight_wickUp_shift]
    refine (wickUp_bound hh U K _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact weighted_core_le hh U (fun d => d + 1 + 1) (by omega) p
  have hMixed : ‖core hh U (M (wickMixed hbar K p))‖ ≤
      Real.sqrt (wickKernelSq K) * (2 * ‖core hh U (W₃ p)‖) := by
    rw [weight_wickMixed_shift]
    exact (wickMixed_bound hh U K _).trans
      (mul_le_mul_of_nonneg_left (weighted_core_le hh U (fun d => d - 1 + 1) (by omega) p)
        (Real.sqrt_nonneg _))
  have hDown : ‖core hh U (M (wickDown hbar K p))‖ ≤
      Real.sqrt (wickKernelSq K) * (2 * ‖core hh U (W₃ p)‖) := by
    rw [weight_wickDown_shift]
    exact (wickDown_bound hh U K _).trans
      (mul_le_mul_of_nonneg_left (weighted_core_le hh U (fun d => d - 1 - 1) (by omega) p)
        (Real.sqrt_nonneg _))
  simp only [wickQuadratic, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  have hAdd := norm_add_le (core hh U (M (wickUp hbar K p)))
    ((2 : ℂ) • core hh U (M (wickMixed hbar K p)))
  rw [norm_smul, Complex.norm_ofNat] at hAdd
  linarith

private theorem lowering_rows (p : CorePoly n) :
    (∑ i, ‖core hh U (W (annihilate hbar i p))‖ ^ 2) ≤ ‖core hh U (W₃ p)‖ ^ 2 := by
  have h := wick_weighted_lowering_sq hh U (fun d => 1 + (d : ℝ)) p
  have hW : powerWeight (n := n) 1 = fun m => 1 + (Oscillator.level m : ℝ) := by
    funext m
    simp only [powerWeight, pow_one]
  rw [hW]
  rw [h, weight_form, weight_norm_sq]
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [halfWeight_sq, powerWeight]
  have hs : ((Oscillator.level m - 1 : ℕ) : ℝ) ≤ (Oscillator.level m : ℝ) := by exact_mod_cast Nat.sub_le _ _
  have he : 1 + ((Oscillator.level m - 1 : ℕ) : ℝ) ≤ 1 + (Oscillator.level m : ℝ) :=
    by linarith only [hs]
  calc
    _ ≤ (1 + (Oscillator.level m : ℝ)) * (1 + (Oscillator.level m : ℝ)) ^ 2 :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) (pow_le_pow_left₀ (by positivity) he 2)
        (sq_nonneg _) (by positivity)
    _ = _ := by ring

variable (B : Fin n → Fin n → Fin n → ℝ)

private def slice (i : Fin n) : WickKernel n := fun jk => B i jk.1 jk.2

def coefficientSq : ℝ := ∑ i, ∑ j, ∑ k, B i j k ^ 2

private theorem sliceSq_sum : (∑ i, wickKernelSq (slice B i)) = coefficientSq B := by
  simp only [wickKernelSq, slice, Fintype.sum_prod_type, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, coefficientSq]

/-- The ordered cubic as the sum of the two normal placements of the marked slot. -/
def cubicCore (hbar : ℝ) : Module.End ℂ (CorePoly n) :=
  ∑ i, (create hbar i * wickQuadratic hbar (slice B i) +
    wickQuadratic hbar (slice B i) * annihilate hbar i)

private theorem marked_insert (u v : CorePoly n) :
    ⟪core hh U u, core hh U v⟫_ℂ =
      ⟪core hh U (Oscillator.weight hh U (fun m => (mixedWeight (Oscillator.level m))⁻¹) u),
        core hh U (M v)⟫_ℂ := by
  rw [wick_weight_inner hh U, ← Module.End.mul_apply, ← weight_mul]
  have h (m : Occupation n) : (mixedWeight (Oscillator.level m))⁻¹ * mixedWeight (Oscillator.level m) = 1 :=
    inv_mul_cancel₀ ((Real.sqrt_pos.mpr (by positivity : 0 < 2 + (Oscillator.level m : ℝ))).ne')
  simp only [h, weight_one, Module.End.one_apply]

private theorem sum_sq_le {ι : Type*} [Fintype ι] {A : ℝ} (hA : 0 ≤ A)
    {f g : ι → ℝ} (hg : ∀ i, 0 ≤ g i) (h : ∀ i, g i ≤ f i * A) :
    Real.sqrt (∑ i, g i ^ 2) ≤ Real.sqrt (∑ i, f i ^ 2) * A := by
  have he : (∑ i, g i ^ 2) ≤ ∑ i, (f i * A) ^ 2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hg i) (h i) 2
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  simp_rw [mul_pow]
  rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq hA]

/-- Dimension-independent cubic ladder estimate on the finite Hermite core. -/
theorem cubicCore_bound (p : CorePoly n) :
    ‖core hh U (cubicCore B hbar p)‖ ≤
      18 * Real.sqrt (coefficientSq B) * ‖core hh U (W₃ p)‖ := by
  apply norm_of_core_pairing hh U _ (by positivity)
  intro q
  let a (i : Fin n) := core hh U (Oscillator.weight hh U (fun m => (mixedWeight (Oscillator.level m))⁻¹)
    (annihilate hbar i q))
  let b (i : Fin n) := core hh U (M (wickQuadratic hbar (slice B i) p))
  have ha : Real.sqrt (∑ i, ‖a i‖ ^ 2) ≤ ‖core hh U q‖ :=
    (Real.sqrt_le_sqrt (mixed_inv_sq_bound hh U q)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  have hb : Real.sqrt (∑ i, ‖b i‖ ^ 2) ≤
      Real.sqrt (coefficientSq B) * (12 * ‖core hh U (W₃ p)‖) := by
    have he := sum_sq_le (A := 12 * ‖core hh U (W₃ p)‖) (by positivity)
      (f := fun i => Real.sqrt (wickKernelSq (slice B i)))
      (g := fun i => ‖b i‖) (fun _ => norm_nonneg _)
      (fun i => (weighted_quadratic hh U (slice B i) p).trans_eq (by ring))
    have hn (i : Fin n) : (Real.sqrt (wickKernelSq (slice B i))) ^ 2 =
        wickKernelSq (slice B i) := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa only [hn, sliceSq_sum] using he
  have hc : Real.sqrt (∑ i, ‖core hh U (W (annihilate hbar i p))‖ ^ 2) ≤
      ‖core hh U (W₃ p)‖ :=
    (Real.sqrt_le_sqrt (lowering_rows hh U p)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  simp only [cubicCore, LinearMap.sum_apply, LinearMap.add_apply, Module.End.mul_apply,
    map_sum, map_add, inner_sum, inner_add_right, Finset.sum_add_distrib,
    ← core_annihilate_inner]
  rw [show (∑ i, ⟪core hh U (annihilate hbar i q), core hh U (wickQuadratic hbar (slice B i) p)⟫_ℂ)
      = ∑ i, ⟪a i, b i⟫_ℂ from Finset.sum_congr rfl fun i _ => marked_insert hh U _ _]
  have left : ‖∑ i, ⟪a i, b i⟫_ℂ‖ ≤
      ‖core hh U q‖ * (Real.sqrt (coefficientSq B) * (12 * ‖core hh U (W₃ p)‖)) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _).trans
      ((Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _).trans
        (mul_le_mul ha hb (Real.sqrt_nonneg _) (norm_nonneg _))))
  have right :
      ‖∑ i, ⟪core hh U q, core hh U (wickQuadratic hbar (slice B i) (annihilate hbar i p))⟫_ℂ‖ ≤
        ‖core hh U q‖ * (6 * (Real.sqrt (coefficientSq B) * ‖core hh U (W₃ p)‖)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∑ i, 6 * (Real.sqrt (wickKernelSq (slice B i)) *
            ‖core hh U (W (annihilate hbar i p))‖) := Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]
        exact wickQuadratic_core_bound hh U (slice B i) (annihilate hbar i p)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
          (fun i => Real.sqrt (wickKernelSq (slice B i)))
          (fun i => ‖core hh U (W (annihilate hbar i p))‖)
        have hn (i : Fin n) : (Real.sqrt (wickKernelSq (slice B i))) ^ 2 =
            wickKernelSq (slice B i) := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        simp only [hn, sliceSq_sum] at h
        exact h.trans (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add left right).trans_eq ?_)
  ring

private theorem white_apply (i : Fin n) (p : CorePoly n) :
    whiteLetter hbar i p = (scale hbar : ℂ)⁻¹ • (MvPolynomial.X i * p) := by
  simp only [whiteLetter, LinearMap.add_apply, create_apply, sub_add_cancel]

include hh in
private theorem annihilate_white (i j : Fin n) (p : CorePoly n) :
    annihilate hbar i (whiteLetter hbar j p) =
      whiteLetter hbar j (annihilate hbar i p) + (if i = j then p else 0) := by
  simp only [whiteLetter, LinearMap.add_apply, map_add, ladder_commutator hh i j,
    annihilate_commute i j p]
  abel

private def pairEntry (hbar : ℝ) (j k : Fin n) (p : CorePoly n) : CorePoly n :=
  whiteLetter hbar j (whiteLetter hbar k p) - (if j = k then p else 0)

private def tripleEntry (hbar : ℝ) (i j k : Fin n) (p : CorePoly n) : CorePoly n :=
  whiteLetter hbar i (whiteLetter hbar j (whiteLetter hbar k p)) -
    (if i = j then whiteLetter hbar k p else 0) -
    (if i = k then whiteLetter hbar j p else 0) -
    (if j = k then whiteLetter hbar i p else 0)

include hh in
private theorem ordered_entry (i j k : Fin n) (p : CorePoly n) :
    create hbar i (pairEntry hbar j k p) + pairEntry hbar j k (annihilate hbar i p) =
      tripleEntry hbar i j k p := by
  have he (z : CorePoly n) :
      create hbar i z = whiteLetter hbar i z - annihilate hbar i z := by
    rw [white_apply, create_apply]
  rw [he]
  unfold pairEntry tripleEntry
  simp only [map_sub, annihilate_white hh, map_add, apply_ite, map_zero]
  split_ifs <;> abel

include hh in
private theorem quadratic_slice (hB : CubicSymmetric B) (i : Fin n) (p : CorePoly n) :
    wickQuadratic hbar (slice B i) p = ∑ jk, slice B i jk • pairEntry hbar jk.1 jk.2 p := by
  rw [wickQuadratic_polynomial hh _ (fun j k => congrArg Complex.ofReal (hB.2 i j k))]
  apply Finset.sum_congr rfl
  intro jk _
  simp only [pairEntry, white_apply, mul_smul_comm, smul_smul, pow_two]

include hh in
private theorem cubicCore_normal (hB : CubicSymmetric B) (p : CorePoly n) :
    cubicCore B hbar p =
      ∑ i, ∑ jk, slice B i jk • tripleEntry hbar i jk.1 jk.2 p := by
  simp only [cubicCore, LinearMap.sum_apply, LinearMap.add_apply, Module.End.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [quadratic_slice hh B hB i p, quadratic_slice hh B hB i (annihilate hbar i p),
    map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro jk _
  rw [map_smul, ← smul_add, ordered_entry hh]

private theorem realize_white (i : Fin n) (p : CorePoly n) (x : Coord n) :
    realize hbar (whiteLetter hbar i p) x =
      (scale hbar : ℂ)⁻¹ * (x i : ℂ) * realize hbar p x := by
  rw [white_apply, realize_apply, realize_apply]
  simp only [polyAt, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, mul_assoc]

private theorem realize_triple (i j k : Fin n) (p : CorePoly n) (x : Coord n) :
    let y (i : Fin n) := (scale hbar : ℂ)⁻¹ * (x i : ℂ)
    realize hbar (tripleEntry hbar i j k p) x =
      (y i * y j * y k - (if i = j then y k else 0) -
        (if i = k then y j else 0) - (if j = k then y i else 0)) * realize hbar p x := by
  dsimp only
  unfold tripleEntry
  simp only [map_sub]
  change realize hbar (whiteLetter hbar i (whiteLetter hbar j (whiteLetter hbar k p))) x -
    realize hbar (if i = j then whiteLetter hbar k p else 0) x -
    realize hbar (if i = k then whiteLetter hbar j p else 0) x -
    realize hbar (if j = k then whiteLetter hbar i p else 0) x = _
  simp only [realize_white, apply_ite, map_zero]
  split_ifs <;> simp [realize_white] <;> ring

/-- On the variance-one coordinate chart the ordered cubic is the literal
Wick polynomial times the input vector. -/
theorem cubicCore_ae (hB : CubicSymmetric B) (p : CorePoly n) :
    ∀ᵐ x ∂(volume : Measure (Coord n)), U (core hh U (cubicCore B hbar p)) x =
      (wickCubic B (fun i => (scale hbar)⁻¹ * x i) : ℂ) * U (core hh U p) x := by
  filter_upwards [core_rep hh U (cubicCore B hbar p), core_rep hh U p] with x hx hp
  rw [hx, hp, cubicCore_normal hh B hB]
  have he (i : Fin n) : (((scale hbar)⁻¹ * x i : ℝ) : ℂ) =
      (scale hbar : ℂ)⁻¹ * (x i : ℂ) := by simp only [Complex.ofReal_mul, Complex.ofReal_inv]
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, realize_triple,
    wickCubic, wickCubicEntry, Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_sub, he, Finset.sum_mul, slice]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> push_cast <;> ring

section Number

variable {c : Constants} (x : Realized c)

private def numberWeight (e : ℝ) : ℂ := (Real.sqrt (1 + max e 0) ^ 3 : ℝ)

private theorem numberWeight_measurable : Measurable numberWeight := by
  unfold numberWeight
  fun_prop

private theorem numberWeight_nat (k : ℕ) :
    numberWeight (k : ℝ) = (Real.sqrt (1 + (k : ℝ)) ^ 3 : ℝ) := by
  simp only [numberWeight, max_eq_left (Nat.cast_nonneg _)]

private theorem numberWeight_ge_one (e : ℝ) : 1 ≤ Real.sqrt (1 + max e 0) ^ 3 := by
  have h : 1 ≤ Real.sqrt (1 + max e 0) := by
    calc
      1 = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith [le_max_right e (0 : ℝ)])
  exact one_le_pow₀ h

private def inverseWeight (e : ℝ) : ℂ := (numberWeight e)⁻¹

private theorem inverseWeight_bb : IsBoundedBorel inverseWeight := by
  refine ⟨numberWeight_measurable.inv, 1, fun e => ?_⟩
  rw [inverseWeight, norm_inv, numberWeight, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (numberWeight_ge_one e)

private theorem inverseWeight_mul : inverseWeight * numberWeight = 1 := by
  funext e
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (numberWeight_ge_one e)).ne')

private theorem sector_projection_sq (S : Sectors H) (h : ℝ) (v : H.E) (k : ℕ) :
    ‖(S.fock h).number.P {(k : ℝ)} v‖ ^ 2 = (sectorInner (S.wave k v) (S.wave k v)).re := by
  let u := (S.fock h).number.P {(k : ℝ)} v
  have hs := (ShellObservable.mass_sum S u).tsum_eq
  change _ = ‖u‖ ^ 2 at hs
  rw [← hs, tsum_eq_single k, sectorMass_univ (S.valid k u)]
  · have he := ShellObservable.number.spectral_event S {(k : ℝ)} (measurableSet_singleton _) k v
    change ∀ᵐ a ∂volume, S.wave k u a =
      if (k : ℝ) ∈ ({(k : ℝ)} : Set ℝ) then S.wave k v a else 0 at he
    have hu : S.wave k u =ᵐ[volume] S.wave k v :=
      he.mono fun _ ha => by simpa only [Set.mem_singleton_iff, ite_true] using ha
    exact congrArg Complex.re (sectorInner_congr hu hu)
  · intro j hj
    rw [sectorMass_univ (S.valid j u)]
    have he := ShellObservable.number.spectral_event S {(k : ℝ)} (measurableSet_singleton _) j v
    change ∀ᵐ a ∂volume, S.wave j u a =
      if (j : ℝ) ∈ ({(k : ℝ)} : Set ℝ) then S.wave j v a else 0 at he
    have hj' : (j : ℝ) ≠ k := by exact_mod_cast hj
    have hz : S.wave j u =ᵐ[volume] 0 := he.mono fun _ ha => by
      change _ = (0 : Spins j → ℂ)
      simpa only [Set.mem_singleton_iff, ite_eq_right hj'] using ha
    rw [sectorInner_congr hz hz]
    simp [sectorInner]

private theorem symmetric_smul {v : Sector n} (hv : SymmetricSector v) (z : ℂ) :
    SymmetricSector (z • v) := by
  refine ⟨fun i => (hv.1 i).const_mul z, fun σ => ?_, ?_⟩
  · filter_upwards [hv.2.1 σ] with k hk i
    exact congrArg (z * ·) (hk i)
  · filter_upwards [hv.2.2] with k hk i j
    exact screen_smul z (hk i j)

private theorem numberGraph_weight {v : x.H.E} {K : ℝ} (hv : numberGraph x v K) :
    ∃ w, Graph (((originalSectors x).fock c.hbar).number.mult numberWeight) v w ∧ ‖w‖ = K := by
  let S := originalSectors x
  let F (k : ℕ) := numberWeight (k : ℝ) • S.wave k v
  have hf (k : ℕ) : (sectorInner (F k) (F k)).re =
      (1 + (k : ℝ)) ^ 3 * ‖x.F.number.P {(k : ℝ)} v‖ ^ 2 := by
    simp only [F]
    rw [sector_smul_left, sector_smul_right, ← originalNumber_projection x (measurableSet_singleton _),
      sector_projection_sq, numberWeight_nat, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, ← pow_two]
    have he : ((Real.sqrt (1 + (k : ℝ))) ^ 3) ^ 2 = (1 + (k : ℝ)) ^ 3 := by
      calc
        _ = ((Real.sqrt (1 + (k : ℝ))) ^ 2) ^ 3 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]
    rw [he]
  have hs : HasSum (fun k => (sectorInner (F k) (F k)).re) (K ^ 2) :=
    hv.2.congr_fun hf
  obtain ⟨w, hw⟩ := S.full F (fun k => symmetric_smul (S.valid k v) _) hs.summable
  refine ⟨w, (ShellObservable.number.spectral_graph S numberWeight_measurable v w).mpr hw, ?_⟩
  have h : HasSum (fun k => (sectorInner (F k) (F k)).re) (‖w‖ ^ 2) :=
    (ShellObservable.mass_sum S w).congr_fun fun k =>
      ((sectorMass_univ (S.valid k w)).trans (congrArg Complex.re (sectorInner_congr (hw k) (hw k)))).symm
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hv.1).mp (h.unique hs).le)
    ((sq_le_sq₀ hv.1 (norm_nonneg _)).mp (h.unique hs).ge)

end Number

section Cuts

variable {X : Type} [MeasurableSpace X]

/-- Bounds for all bounded sharp cuts give the domain and the quadratic
moment in the same vector's spectral law. -/
theorem moment_of_sharp_cuts (J : ScalarModel.Spectral H X) {p : X → ℝ} (hp : Measurable p)
    (v : H.E) {C : ℝ} (h : ∀ j, ‖J.bounded (cut (fun y => (p y : ℂ)) j) v‖ ≤ C) :
    Integrable (fun y => p y ^ 2) (J.law v) ∧ (∫ y, p y ^ 2 ∂J.law v) ≤ C ^ 2 := by
  let f (y : X) : ℂ := p y
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp hp
  obtain ⟨w, hw, hn⟩ := (sharpCutBound J hf v C).mpr h
  have hi := (J.domain f hf v).mp hw.choose
  have he := (graphNorm J hf hw).symm
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hi he
  exact ⟨hi, he.trans_le hs⟩

end Cuts

section Transport

private def chartProduct {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f)
    (v : Osc n) : Osc n :=
  (bbTimes (bb_comp hf (stdRead n).continuous.measurable) (Lp.memLp v)).toLp _

private theorem chartProduct_ae {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f)
    (v : Osc n) :
    ⇑(chartProduct hf v) =ᵐ[volume] fun y => f (stdRead n y) * v y :=
  (bbTimes (bb_comp hf (stdRead n).continuous.measurable) (Lp.memLp v)).coeFn_toLp

private def chartBounded {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f) :
    Osc n →L[ℂ] Osc n := by
  let A : Osc n →ₗ[ℂ] Osc n :=
    { toFun := chartProduct hf
      map_add' v w := by
        apply Lp.ext
        filter_upwards [chartProduct_ae hf (v + w), chartProduct_ae hf v, chartProduct_ae hf w,
          Lp.coeFn_add v w, Lp.coeFn_add (chartProduct hf v) (chartProduct hf w)]
          with y hy hv hw hvw hright
        rw [hy, hvw, hright, Pi.add_apply, Pi.add_apply, hv, hw, mul_add]
      map_smul' a v := by
        apply Lp.ext
        filter_upwards [chartProduct_ae hf (a • v), chartProduct_ae hf v,
          Lp.coeFn_smul a v, Lp.coeFn_smul a (chartProduct hf v)]
          with y hy hv hav hright
        simp only [RingHom.id_apply]
        rw [hy, hav, hright, Pi.smul_apply, Pi.smul_apply, hv, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
  refine A.mkContinuous hf.2.choose fun v => ?_
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g := v)
  filter_upwards [chartProduct_ae hf v] with y hy
  change ‖chartProduct hf v y‖ ≤ _
  rw [hy, norm_mul]
  exact mul_le_mul_of_nonneg_right (hf.2.choose_spec _) (norm_nonneg _)

private theorem embedding_bounded (S : Sectors H) (b : WhiteBasis)
    {f : (Fin n → ℝ) → ℂ} (hf : IsBoundedBorel f) (v : Osc n) :
    (S.joint b n).bounded f (cylinderVacuumEmbedding S b n v) =
      cylinderVacuumEmbedding S b n (chartBounded hf v) := by
  let E := (cylinderVacuumEmbedding S b n).toContinuousLinearMap
  let A := ((S.joint b n).bounded f).comp E
  let D := E.comp (chartBounded hf)
  have he : A = D := onTotal (coordinateTest_total n) fun g => by
    change (S.joint b n).bounded f (cylinderVacuumEmbedding S b n (coordinateTest g)) =
      cylinderVacuumEmbedding S b n (chartProduct hf (coordinateTest g))
    have hfg : chartProduct hf (coordinateTest g) = coordinateTest ⟨f * g.val, bbMul hf g.property⟩ := by
      apply Lp.ext
      filter_upwards [chartProduct_ae hf (coordinateTest g), coordinateTest_ae g,
        coordinateTest_ae (⟨f * g.val, bbMul hf g.property⟩ : CylinderTests n)] with y h₁ h₂ h₃
      rw [h₁, h₂, h₃, Pi.mul_apply, mul_assoc]
    rw [hfg, cylinderVacuumEmbedding_test, cylinderVacuumEmbedding_test, fockTest,
      boundedMul _ hf g.property]
    rfl
  exact DFunLike.congr_fun he v

private theorem spectral_range_mono (S : Sectors H) (b : WhiteBasis) {m n : ℕ} (h : m ≤ n) :
    (cylinderVacuumEmbedding S b m).toLinearMap.range ≤
      (cylinderVacuumEmbedding S b n).toLinearMap.range := by
  let E := cylinderVacuumEmbedding S b m
  let F := cylinderVacuumEmbedding S b n
  let L := F.toLinearMap.range.comap E.toLinearMap
  have hc : IsClosed (L : Set (Osc m)) :=
    (F.isometry.antilipschitzWith.isClosed_range F.isometry.uniformContinuous).preimage E.continuous
  let u (a : Fin m → ℝ) := coordinateTest ⟨gaussChar a, gaussBB a⟩
  have hu : Submodule.span ℂ (Set.range u) ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨coordinateTest ⟨gaussChar (pad h a), gaussBB _⟩, ?_⟩
    change F (coordinateTest ⟨gaussChar (pad h a), gaussBB _⟩) = E (u a)
    rw [show E (u a) = (S.joint b m).bounded (gaussChar a) S.vac from
      cylinderVacuumEmbedding_test S b _, show F (coordinateTest ⟨gaussChar (pad h a), gaussBB _⟩) =
      (S.joint b n).bounded (gaussChar (pad h a)) S.vac from cylinderVacuumEmbedding_test S b _,
      S.joint_M, S.joint_M, pad_assemble b h a]
  rintro _ ⟨v, rfl⟩
  exact closure_minimal hu hc (((totalSpan u).mp (coordinateChar_total m)) v)

private theorem dense_prefix_ranges (S : Sectors H) (b : WhiteBasis) (n : ℕ) :
    Dense {v : H.E | ∃ m, v ∈ (cylinderVacuumEmbedding S b (n + m)).toLinearMap.range} := by
  let D (m : ℕ) := (cylinderVacuumEmbedding S b (n + m)).toLinearMap.range
  have hmono : Monotone D := fun _ _ h => spectral_range_mono S b (Nat.add_le_add_left h n)
  have he : {v : H.E | ∃ m, v ∈ D m} = (↑(⨆ m, D m) : Set H.E) := by
    ext v
    exact (Submodule.mem_iSup_of_directed D hmono.directed_le).symm
  rw [he]
  apply ((totalSpan _).mp (S.M_total_finite b)).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨m, a⟩, rfl⟩
  apply le_iSup D m
  apply spectral_range_mono S b (show m ≤ n + m by omega)
  exact ⟨coordinateTest ⟨gaussChar a, gaussBB a⟩, cylinderVacuumEmbedding_test S b _⟩

private abbrev chartCore (n : ℕ) : CorePoly n →ₗ[ℂ] Osc n := core one_pos (coordinateId n)

private def inverseOcc (m : Occupation n) : ℝ := (halfWeight 3 m)⁻¹

private theorem ordinaryInverse_core (p : CorePoly n) :
    (ordinarySpectrum n).bounded inverseWeight (chartCore n p) =
      chartCore n (Oscillator.weight one_pos (coordinateId n) inverseOcc p) := by
  let C := chartCore n
  let Dinv := Oscillator.weight one_pos (coordinateId n) inverseOcc
  let A := ((ordinarySpectrum n).bounded inverseWeight).toLinearMap.comp C
  let D := C.comp Dinv
  have he : A = D := by
    apply (polyBasis one_pos (coordinateId n)).ext
    intro m
    change (ordinarySpectrum n).bounded inverseWeight (C (polyBasis one_pos (coordinateId n) m)) =
      C (Dinv (polyBasis one_pos (coordinateId n) m))
    rw [polyBasis_apply, weight_unitPoly, map_smul]
    let e := occupationBasis one_pos (coordinateId n)
    have he : C (unitPoly one_pos (coordinateId n) m) = e m :=
      (occupationBasis_apply one_pos (coordinateId n) m).symm
    have hn : inverseWeight (Oscillator.level m : ℝ) = (inverseOcc m : ℂ) := by
      simp only [inverseWeight, numberWeight_nat, inverseOcc, halfWeight, Complex.ofReal_inv]
    have hBounded : (ordinarySpectrum n).bounded inverseWeight (e m) =
        inverseWeight (Oscillator.level m : ℝ) • e m :=
      (basisDiagonal e (fun j => (Oscillator.level j : ℝ))).boundedAt inverseWeight_bb m
    exact (congrArg (fun u : Osc n => (ordinarySpectrum n).bounded inverseWeight u) he).trans
      (hBounded.trans (congrArg₂ (fun (a : ℂ) (u : Osc n) => a • u) hn he.symm))
  exact LinearMap.congr_fun he p

private theorem weight_inverse_core (p : CorePoly n) :
    Oscillator.weight one_pos (coordinateId n) (halfWeight 3)
      (Oscillator.weight one_pos (coordinateId n) inverseOcc p) = p := by
  change ((Oscillator.weight one_pos (coordinateId n) (halfWeight 3)) *
    Oscillator.weight one_pos (coordinateId n) inverseOcc) p = p
  rw [← weight_mul]
  have h (m : Occupation n) : halfWeight 3 m * inverseOcc m = 1 := by
    apply mul_inv_cancel₀
    unfold halfWeight
    positivity
  simp only [h, weight_one, Module.End.one_apply]

private def wickSymbol (B : Fin n → Fin n → Fin n → ℝ) (y : Fin n → ℝ) : ℂ := wickCubic B y

private theorem wickSymbol_measurable (B : Fin n → Fin n → Fin n → ℝ) :
    Measurable (wickSymbol B) :=
  Complex.continuous_ofReal.measurable.comp (wickCubic_measurable B)

private theorem chart_cut_bound (B : Fin n → Fin n → Fin n → ℝ) (hB : CubicSymmetric B)
    (j : ℕ) (p : CorePoly n) :
    ‖chartBounded (cutBB (wickSymbol_measurable B) j) (chartCore n p)‖ ≤
      18 * Real.sqrt (coefficientSq B) *
        ‖chartCore n (Oscillator.weight one_pos (coordinateId n) (halfWeight 3) p)‖ := by
  refine le_trans ?_ (cubicCore_bound one_pos (coordinateId n) B p)
  apply Lp.norm_le_norm_of_ae_le
  have hs : (scale 1)⁻¹ = Real.sqrt 2 := by
    rw [scale, one_div, Real.sqrt_inv, inv_inv]
  filter_upwards [chartProduct_ae (cutBB (wickSymbol_measurable B) j) (chartCore n p),
    cubicCore_ae one_pos (coordinateId n) B hB p] with y h₁ h₂
  change (chartCore n (cubicCore B 1 p)) y =
    (wickCubic B (fun i => (scale 1)⁻¹ * y i) : ℂ) * (chartCore n p) y at h₂
  simp only [hs, ← stdRead_apply] at h₂
  change (chartCore n (cubicCore B 1 p)) y =
    wickSymbol B (stdRead n y) * (chartCore n p) y at h₂
  change ‖chartProduct (cutBB (wickSymbol_measurable B) j) (chartCore n p) y‖ ≤
    ‖(chartCore n (cubicCore B 1 p)) y‖
  rw [h₁, h₂]
  by_cases hy : stdRead n y ∈ band (wickSymbol B) j
  · rw [Recognition.cut, Set.indicator_of_mem hy]
  · rw [Recognition.cut, Set.indicator_of_notMem hy, zero_mul, norm_zero]
    exact norm_nonneg _

private theorem cut_pad (B : Fin n → Fin n → Fin n → ℝ) (m j : ℕ) :
    Recognition.cut (wickSymbol B) j ∘ initial (Nat.le_add_right n m) =
      Recognition.cut (wickSymbol (padCoordinateCubic m B)) j := by
  have he (y : Fin (n + m) → ℝ) :
      wickSymbol (padCoordinateCubic m B) y = wickSymbol B (initial (Nat.le_add_right n m) y) := by
    unfold wickSymbol
    rw [wickCubic_padCoordinateCubic]
    rfl
  funext y
  change Recognition.cut (wickSymbol B) j (initial (Nat.le_add_right n m) y) = _
  by_cases hy : y ∈ band (wickSymbol (padCoordinateCubic m B)) j
  · have hy' : initial (Nat.le_add_right n m) y ∈ band (wickSymbol B) j := by
      simpa only [band, Set.mem_ofPred_eq, he] using hy
    rw [Recognition.cut, Set.indicator_of_mem hy', Recognition.cut, Set.indicator_of_mem hy, he]
  · have hy' : initial (Nat.le_add_right n m) y ∉ band (wickSymbol B) j := by
      simpa only [band, Set.mem_ofPred_eq, he] using hy
    rw [Recognition.cut, Set.indicator_of_notMem hy', Recognition.cut, Set.indicator_of_notMem hy]

private theorem original_cut_on_inverse (S : Sectors H) (b : WhiteBasis) (h : ℝ)
    (B : Fin n → Fin n → Fin n → ℝ) (hB : CubicSymmetric B) (j : ℕ) (w : H.E) :
    ‖(S.joint b n).bounded (cut (wickSymbol B) j)
      ((S.fock h).number.bounded inverseWeight w)‖ ≤ 18 * Real.sqrt (coefficientSq B) * ‖w‖ := by
  let A := ((S.joint b n).bounded (cut (wickSymbol B) j)).comp ((S.fock h).number.bounded inverseWeight)
  let C := 18 * Real.sqrt (coefficientSq B)
  have hc : IsClosed {v : H.E | ‖A v‖ ≤ C * ‖v‖} :=
    isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)
  apply closure_minimal _ hc (dense_prefix_ranges S b n w)
  rintro _ ⟨m, ⟨u, rfl⟩⟩
  let E := cylinderVacuumEmbedding S b (n + m)
  have heu : IsClosed {v : Osc (n + m) | ‖A (E v)‖ ≤ C * ‖E v‖} :=
    hc.preimage E.continuous
  apply closure_minimal _ heu (dense_core one_pos (coordinateId (n + m)) u)
  rintro _ ⟨p, rfl⟩
  let q := Oscillator.weight one_pos (coordinateId (n + m)) inverseOcc p
  change ‖(S.joint b n).bounded (cut (wickSymbol B) j)
        ((S.fock h).number.bounded inverseWeight (E (chartCore (n + m) p)))‖ ≤
    C * ‖E (chartCore (n + m) p)‖
  have hNumber : (S.fock h).number.bounded inverseWeight (E (chartCore (n + m) p)) =
      E (chartCore (n + m) q) :=
    (cylinderNumber_bounded S b h inverseWeight_bb (chartCore (n + m) p)).trans
      (congrArg E (ordinaryInverse_core p))
  have hJoint : (S.joint b n).bounded (cut (wickSymbol B) j) (E (chartCore (n + m) q)) =
      E (chartBounded (cutBB (wickSymbol_measurable (padCoordinateCubic m B)) j)
        (chartCore (n + m) q)) := by
    rw [S.joint_initial b (Nat.le_add_right n m) (cutBB (wickSymbol_measurable B) j), cut_pad B m j]
    exact embedding_bounded S b (cutBB (wickSymbol_measurable (padCoordinateCubic m B)) j) _
  rw [hNumber, hJoint, E.norm_map, E.norm_map]
  have hp := chart_cut_bound (padCoordinateCubic m B) (padCoordinateCubic_symmetric B hB) j q
  dsimp only [q] at hp
  rw [weight_inverse_core] at hp
  have he : coefficientSq (padCoordinateCubic m B) = coefficientSq B := by
    simpa only [coefficientSq, cubicCoefficientSq_eq] using
      padCoordinateCubic_coefficientSq (m := m) B
  rw [he] at hp
  exact hp

end Transport

section Original

variable {c : Constants} (x : Realized c)

/-- The original state law admits the exact Wick cubic at every finite
prefix. The same constant 18 works for all prefix lengths and tensors. -/
theorem originalWickMoment (b : WhiteBasis) (B : Fin n → Fin n → Fin n → ℝ)
    (hB : CubicSymmetric B) {v : x.H.E} {K : ℝ} (hv : numberGraph x v K) :
    let S := originalSectors x
    Integrable (fun y => wickCubic B y ^ 2) ((S.joint b n).law v) ∧
      (∫ y, wickCubic B y ^ 2 ∂(S.joint b n).law v) ≤
        18 ^ 2 * coefficientSq B * K ^ 2 := by
  let S := originalSectors x
  let N := (S.fock c.hbar).number
  have hex := numberGraph_weight x hv
  let w := hex.choose
  have hw := hex.choose_spec.1
  have hn := hex.choose_spec.2
  have hInv : N.bounded inverseWeight w = v := by
    have hg : Graph (N.mult inverseWeight) w v :=
      (graphProduct numberWeight_measurable inverseWeight_bb.1 hw).mpr
        (by rw [inverseWeight_mul]; exact graphOne N v)
    exact graphUnique (graphBounded N inverseWeight_bb w) hg
  have hcut (j : ℕ) : ‖(S.joint b n).bounded (cut (wickSymbol B) j) v‖ ≤
      18 * Real.sqrt (coefficientSq B) * K := by
    rw [← hInv, ← hn]
    exact original_cut_on_inverse S b c.hbar B hB j w
  have hm := moment_of_sharp_cuts (S.joint b n) (wickCubic_measurable B) v hcut
  have hnonneg : 0 ≤ coefficientSq B :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa only [mul_pow, Real.sq_sqrt hnonneg] using hm

/-- The dimension-independent estimate supplies the phase comparison's
weighted premise for every symmetric Hilbert tensor. -/
theorem originalTensorWickGraphBound (b : WhiteBasis) (T : WhiteTensor)
    (hT : CubicSymmetric (tensorCoeff T b)) : WickGraphBound x (originalSectors x) b T 18 := by
  apply wickGraphBound_of_coefficients b (originalSectors x) T 18
  intro v K hv n
  let B (i j k : Fin n) := tensorCoeff T b i.val j.val k.val
  exact originalWickMoment x b B ⟨fun i j k => hT.1 i.val j.val k.val,
    fun i j k => hT.2 i.val j.val k.val⟩ hv

/-- The exact shell residual of the prescribed marked shear meets the
original-number-graph bound without an additional state hypothesis. -/
theorem markedShellWickGraphBound (b : WhiteBasis) {ι : Type*} [Fintype ι]
    (A : Shear c) (f : ι → realFrameSpace) (Q : realFrameSpace →L[ℝ] realFrameSpace) :
    WickGraphBound x (originalSectors x) b (shellError Q (markedTensor A f)) 18 := by
  let T := markedTensor A f
  have hT := tensorCoeff_of_eval_symm b T (markedTensor_symm₁ A f) (markedTensor_symm₂ A f)
  have hU := tensorCoeff_cut_symm b T Q (markedTensor_symm₁ A f) (markedTensor_symm₂ A f)
  exact originalTensorWickGraphBound x b (shellError Q T) (tensorCoeff_sub_symm b _ _ hT hU)

end Original

end QG.Scalar.Evaporation.TerminalWickGraphBound
