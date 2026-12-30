import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHardHanded
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The normalized hard spin multiplets on disjoint signed shape bands. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Canonical.ReserveFibre
open QG.Scalar.Binding.MovingSpin QG.Scalar.Binding.MovingSpinCover
open scoped Classical ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Binding.MovingHardSpinProfiles

/-- The properties of the signed bands used by the spin construction. -/
structure SignedBands {n : ℕ} (μ : Measure (Shell n)) where
  side : ℕ → Bool → Set (Shell n)
  side_measurable : ∀ q s, MeasurableSet (side q s)
  side_disjoint : ∀ {q r s t}, (q, s) ≠ (r, t) → Disjoint (side q s) (side r t)
  side_act : ∀ q s (R : VacancyRotation) (π : Equiv.Perm (Fin n)) y,
    vacancyAct R π y ∈ side q s ↔ y ∈ side q s
  side_neg : ∀ q s y, -y ∈ side q s ↔ y ∈ side q (!s)
  frame : Shell n → VacancySO3
  frame_measurable : Measurable frame
  frame_act : ∀ {q y}, y ∈ side q true → ∀ R : VacancyRotation,
    frame (vacancyAct R (Equiv.refl _) y) = vacancySpatialRotationMatrix R * frame y
  frame_perm : ∀ {q y}, y ∈ side q true → ∀ π : Equiv.Perm (Fin n), frame (y ∘ π) = frame y
  weight : ℕ → Shell n → ℝ
  weightBound : ℝ
  weight_bound : ∀ q y, ‖weight q y‖ ≤ weightBound
  weight_measurable : ∀ q, Measurable (weight q)
  weight_act : ∀ q (R : VacancyRotation) (π : Equiv.Perm (Fin n)) y,
    weight q (vacancyAct R π y) = weight q y
  weight_neg : ∀ q y, weight q (-y) = weight q y
  positive_mass : ∀ q, 0 < (μ.withDensity fun y => ENNReal.ofReal (weight q y ^ 2)) (side q true)
  frame_haar : ∀ q,
    let ν := μ.withDensity fun y => ENNReal.ofReal (weight q y ^ 2)
    Measure.map frame (ν.restrict (side q true)) = ν (side q true) • vacancySO3Haar
  neg_measure : Measure.map (fun y : Shell n => -y) μ = μ

open private rotationIdentity from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyOrbit

namespace SignedBands

variable {n : ℕ} {μ : Measure (Shell n)} (D : SignedBands μ)

/-- The reference reweighted by the square of the real shape weight. -/
def weightedMeasure (q : ℕ) : Measure (Shell n) :=
  μ.withDensity fun y => ENNReal.ofReal (D.weight q y ^ 2)

/-- The weighted mass of the positive orientation. -/
def mass (q : ℕ) : ℝ≥0∞ := D.weightedMeasure q (D.side q true)

private theorem mass_lt_top [IsFiniteMeasure μ] (q : ℕ) : D.mass q < ⊤ := by
  rw [mass, weightedMeasure, withDensity_apply _ (D.side_measurable q true)]
  calc
    _ ≤ ∫⁻ _ in D.side q true, ENNReal.ofReal (D.weightBound ^ 2) ∂μ := by
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      rw [← sq_abs (D.weight q y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (D.weight_bound q y) 2
    _ < ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ _)

/-- The normalizing factor for the spin column in the weighted positive orientation. -/
def normalization (q J : ℕ) : ℝ :=
  Real.sqrt ((2 * (J : ℝ) + 1) / (D.mass q).toReal)

private def fn (q J : ℕ) (i : Weight (2 * J)) (R : VacancySO3) : ℂ :=
  (D.normalization q J : ℂ) * descended J R i 0

private theorem continuous_fn (q J : ℕ) (i : Weight (2 * J)) : Continuous (D.fn q J i) :=
  continuous_const.mul ((continuous_descended J).matrix_elem i 0)

private def positive (q J : ℕ) (i : Weight (2 * J)) (y : Shell n) : ℂ :=
  (D.side q true).indicator (fun z => (D.weight q z : ℂ) * D.fn q J i (D.frame z)) y

/-- The negative orientation is the conjugated positive profile at inverted momenta. -/
def coefficient (s : Bool) (q J : ℕ) (i : Weight (2 * J)) (y : Shell n) : ℂ :=
  if s then D.positive q J i y else conj (D.positive q J i (-y))

/-- Natural magnetic indexing as used by the frozen product row. -/
def hard (s : Bool) (q J m : ℕ) (y : Shell n) : ℂ :=
  if h : m < 2 * J + 1 then D.coefficient s q J ⟨m, h⟩ y else 0

@[simp] theorem hard_fin (s : Bool) (q J : ℕ) (i : Weight (2 * J)) (y : Shell n) :
    D.hard s q J i.val y = D.coefficient s q J i y := by
  simp [hard, i.isLt]

theorem hard_true_of_mem (q J m : ℕ) {y : Shell n} (hm : m < 2 * J + 1)
    (hy : y ∈ D.side q true) :
    D.hard true q J m y = (D.weight q y : ℂ) * D.normalization q J *
      descended J (D.frame y) ⟨m, hm⟩ 0 := by
  simp [hard, hm, coefficient, positive, hy, fn, mul_assoc]

theorem hard_false_of_mem (q J m : ℕ) {y : Shell n} (hm : m < 2 * J + 1)
    (hy : y ∈ D.side q false) :
    D.hard false q J m y = (D.weight q y : ℂ) * D.normalization q J *
      conj (descended J (D.frame (-y)) ⟨m, hm⟩ 0) := by
  have hn : -y ∈ D.side q true := (D.side_neg q true y).mpr hy
  simp [hard, hm, coefficient, positive, hn, fn, D.weight_neg, mul_assoc]

theorem coefficient_zero_of_not_mem {s : Bool} {q J : ℕ} {i : Weight (2 * J)} {y : Shell n}
    (h : y ∉ D.side q s) : D.coefficient s q J i y = 0 := by
  cases s
  · have hn : -y ∉ D.side q true := fun hy => h ((D.side_neg q true y).mp hy)
    simp [coefficient, positive, hn]
  · simp [coefficient, positive, h]

theorem hard_mem_side {s : Bool} {q J m : ℕ} {y : Shell n}
    (h : D.hard s q J m y ≠ 0) : y ∈ D.side q s := by
  by_contra H
  exact h (by simp [hard, coefficient_zero_of_not_mem D H])

private theorem positive_measurable (q J : ℕ) (i : Weight (2 * J)) :
    Measurable (D.positive q J i) :=
  ((Complex.continuous_ofReal.measurable.comp (D.weight_measurable q)).mul
    ((D.continuous_fn q J i).measurable.comp D.frame_measurable)).indicator (D.side_measurable q true)

theorem coefficient_measurable (s : Bool) (q J : ℕ) (i : Weight (2 * J)) :
    Measurable (D.coefficient s q J i) := by
  cases s
  · exact Complex.continuous_conj.measurable.comp ((D.positive_measurable q J i).comp measurable_neg)
  · exact D.positive_measurable q J i

theorem hard_measurable (s : Bool) (q J m : ℕ) : Measurable (D.hard s q J m) := by
  by_cases h : m < 2 * J + 1
  · rw [show D.hard s q J m = D.coefficient s q J ⟨m, h⟩ from
      funext (D.hard_fin s q J ⟨m, h⟩)]
    exact D.coefficient_measurable s q J _
  · rw [show D.hard s q J m = fun _ => 0 from funext fun _ => by simp [hard, h]]
    exact measurable_const

theorem coefficient_memLp [IsFiniteMeasure μ] (s : Bool) (q J : ℕ) (i : Weight (2 * J)) :
    MemLp (D.coefficient s q J i) 2 μ := by
  obtain ⟨C, hC⟩ := (HasCompactSupport.of_compactSpace (D.fn q J i)).exists_bound_of_continuous
    (D.continuous_fn q J i)
  have h0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hL : 0 ≤ D.weightBound := (norm_nonneg _).trans (D.weight_bound q 0)
  have hp (y : Shell n) : ‖D.positive q J i y‖ ≤ D.weightBound * C := by
    by_cases hy : y ∈ D.side q true
    · rw [positive, Set.indicator_of_mem hy, norm_mul, Complex.norm_real]
      exact mul_le_mul (D.weight_bound q y) (hC (D.frame y)) (norm_nonneg _) hL
    · simpa [positive, hy] using mul_nonneg hL h0
  apply MemLp.of_bound (D.coefficient_measurable s q J i).aestronglyMeasurable (D.weightBound * C)
  apply Filter.Eventually.of_forall
  intro y
  cases s
  · simpa only [coefficient, Bool.false_eq_true, ↓reduceIte, Complex.norm_conj] using hp (-y)
  · exact hp y

theorem hard_memLp [IsFiniteMeasure μ] (s : Bool) (q J m : ℕ) :
    MemLp (D.hard s q J m) 2 μ := by
  by_cases h : m < 2 * J + 1
  · rw [show D.hard s q J m = D.coefficient s q J ⟨m, h⟩ from
      funext (D.hard_fin s q J ⟨m, h⟩)]
    exact D.coefficient_memLp s q J _
  · rw [show D.hard s q J m = fun _ => 0 from funext fun _ => by simp [hard, h]]
    exact MemLp.zero

private theorem positive_perm (q J : ℕ) (i : Weight (2 * J)) (π : Equiv.Perm (Fin n)) (y : Shell n) :
    D.positive q J i (y ∘ π) = D.positive q J i y := by
  have h : y ∘ π ∈ D.side q true ↔ y ∈ D.side q true :=
    D.side_act q true rotationIdentity π y
  by_cases hy : y ∈ D.side q true
  · have hweight : D.weight q (y ∘ π) = D.weight q y := D.weight_act q rotationIdentity π y
    simp [positive, hy, h.mpr hy, hweight, D.frame_perm hy π]
  · simp [positive, hy, h.not.mpr hy]

theorem coefficient_perm (s : Bool) (q J : ℕ) (i : Weight (2 * J))
    (π : Equiv.Perm (Fin n)) (y : Shell n) :
    D.coefficient s q J i (y ∘ π) = D.coefficient s q J i y := by
  cases s
  · exact congrArg conj (D.positive_perm q J i π (-y))
  · exact D.positive_perm q J i π y

theorem hard_perm (s : Bool) (q J m : ℕ) (π : Equiv.Perm (Fin n)) (y : Shell n) :
    D.hard s q J m (y ∘ π) = D.hard s q J m y := by
  by_cases h : m < 2 * J + 1
  · simpa only [hard, dite_eq_left h] using D.coefficient_perm s q J ⟨m, h⟩ π y
  · simp [hard, h]

theorem coefficient_mate (s : Bool) (q J : ℕ) (i : Weight (2 * J)) (y : Shell n) :
    D.coefficient (!s) q J i (-y) = conj (D.coefficient s q J i y) := by
  cases s <;> simp [coefficient]

theorem hard_mate (s : Bool) (q J m : ℕ) (y : Shell n) :
    D.hard (!s) q J m (-y) = conj (D.hard s q J m y) := by
  by_cases h : m < 2 * J + 1
  · simpa only [hard, dite_eq_left h] using D.coefficient_mate s q J ⟨m, h⟩ y
  · simp [hard, h]

private theorem positive_rotate (g : Rotation) (q J : ℕ) (i : Weight (2 * J)) (y : Shell n) :
    D.positive q J i (fun j => g.momentum (y j)) =
      ∑ l : Weight (2 * J), spinEntry g J i.val l.val * D.positive q J l y := by
  let R := physicalRotation g
  have h : (fun j => g.momentum (y j)) ∈ D.side q true ↔ y ∈ D.side q true :=
    D.side_act q true R (Equiv.refl _) y
  by_cases hy : y ∈ D.side q true
  · have hframe := D.frame_act hy R
    change D.frame (fun j => g.momentum (y j)) = vacancySpatialRotationMatrix R * D.frame y at hframe
    have hweight : D.weight q (fun j => g.momentum (y j)) = D.weight q y :=
      D.weight_act q R (Equiv.refl _) y
    simp only [positive, Set.indicator_of_mem hy, Set.indicator_of_mem (h.mpr hy), fn, hframe,
      hweight, descended_mul, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [show R = physicalRotation g from rfl, descended_spinEntry]
    ring
  · simp [positive, hy, h.not.mpr hy]

theorem coefficient_rotate (s : Bool) (g : Rotation) (q J : ℕ) (i : Weight (2 * J)) (y : Shell n) :
    D.coefficient s q J i (fun j => g.momentum (y j)) =
      ∑ l : Weight (2 * J), (if s then spinEntry g J i.val l.val else conj (spinEntry g J i.val l.val)) *
        D.coefficient s q J l y := by
  cases s
  · have hneg : -(fun j => g.momentum (y j)) = fun j => g.momentum ((-y) j) := by
      funext j
      exact (g.momentum.map_neg (y j)).symm
    simp only [coefficient, Bool.false_eq_true, ↓reduceIte, hneg, positive_rotate, map_sum, map_mul]
  · exact D.positive_rotate g q J i y

/-- The exact (left action) covariance field in the frozen product row. -/
theorem hard_rotate (s : Bool) (g : Rotation) (q J m : ℕ) (y : Shell n) (h : m < 2 * J + 1) :
    D.hard s q J m (fun j => g.momentum (y j)) =
      ∑ l : Fin (2 * J + 1), (if s then spinEntry g J m l else conj (spinEntry g J m l)) *
        D.hard s q J l y := by
  rw [show D.hard s q J m = D.coefficient s q J ⟨m, h⟩ from
    funext (D.hard_fin s q J ⟨m, h⟩)]
  simpa only [hard_fin] using D.coefficient_rotate s g q J ⟨m, h⟩ y

private theorem positive_inner_frame (q J K : ℕ) (i : Weight (2 * J)) (k : Weight (2 * K)) :
    (∫ y, conj (D.positive q J i y) * D.positive q K k y ∂μ) =
      ((D.mass q).toReal : ℂ) * ((D.normalization q J : ℂ) * D.normalization q K) *
        (∫ R, descended K R k 0 * star (descended J R i 0) ∂vacancySO3Haar) := by
  let f := fun R => conj (D.fn q J i R) * D.fn q K k R
  have hf : Continuous f :=
    ((D.continuous_fn q J i).star).mul (D.continuous_fn q K k)
  have he : (fun y => conj (D.positive q J i y) * D.positive q K k y) =
      (D.side q true).indicator (fun y => (D.weight q y ^ 2) • f (D.frame y)) := by
    funext y
    by_cases hy : y ∈ D.side q true
    · simp only [positive, Set.indicator_of_mem hy, map_mul, Complex.conj_ofReal,
        RCLike.real_smul_eq_coe_mul]
      change _ = ((D.weight q y ^ 2 : ℝ) : ℂ) * f (D.frame y)
      rw [Complex.ofReal_pow]
      dsimp only [f]
      ring
    · simp [positive, hy]
  have hd : Measurable (fun y => ENNReal.ofReal (D.weight q y ^ 2)) :=
    ((D.weight_measurable q).pow_const 2).ennreal_ofReal
  have hIntegral : (∫ y in D.side q true, (D.weight q y ^ 2) • f (D.frame y) ∂μ) =
      ∫ y, f (D.frame y) ∂(D.weightedMeasure q).restrict (D.side q true) := by
    rw [weightedMeasure, restrict_withDensity (D.side_measurable q true),
      integral_withDensity_eq_integral_toReal_smul hd (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)]
  have hHaar : Measure.map D.frame ((D.weightedMeasure q).restrict (D.side q true)) =
      D.mass q • vacancySO3Haar := D.frame_haar q
  rw [he, integral_indicator (D.side_measurable q true), hIntegral,
    ← integral_map_of_stronglyMeasurable D.frame_measurable hf.stronglyMeasurable,
    hHaar, integral_smul_measure, RCLike.real_smul_eq_coe_mul]
  have hfactor (R : VacancySO3) : f R = ((D.normalization q J : ℂ) * D.normalization q K) *
      (descended K R k 0 * star (descended J R i 0)) := by
    simp only [f, fn, map_mul, Complex.conj_ofReal, Complex.star_def]
    ring
  simp only [hfactor, integral_const_mul, mul_assoc]
  rfl

private theorem normalization_sq (q J : ℕ) :
    ((D.normalization q J : ℂ) * D.normalization q J) =
      (2 * (J : ℂ) + 1) / ((D.mass q).toReal : ℂ) := by
  have h : D.normalization q J * D.normalization q J =
      (2 * (J : ℝ) + 1) / (D.mass q).toReal :=
    Real.mul_self_sqrt (by positivity)
  exact_mod_cast h

private theorem positive_inner_same_band [IsFiniteMeasure μ] (q J K : ℕ)
    (i : Weight (2 * J)) (k : Weight (2 * K)) :
    (∫ y, conj (D.positive q J i y) * D.positive q K k y ∂μ) =
      if J = K ∧ i.val = k.val then (1 : ℂ) else 0 := by
  rw [D.positive_inner_frame]
  by_cases hJK : J = K
  · subst K
    rw [haar_frame_equal, D.normalization_sq]
    by_cases hik : i = k
    · subst k
      have hm : 0 < (D.mass q).toReal :=
        ENNReal.toReal_pos (D.positive_mass q).ne' (D.mass_lt_top q).ne
      have hmC : ((D.mass q).toReal : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hm.ne'
      have hd : (2 * (J : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * J))
      simp only [and_self, ite_true]
      field_simp
    · have hki : k ≠ i := Ne.symm hik
      have hval : i.val ≠ k.val := fun e => hik (Fin.ext e)
      simp [hki, hval]
  · rw [haar_frame_ne (Ne.symm hJK)]
    simp [hJK]

include D in
private theorem integral_neg_conj {f : Shell n → ℂ} (hf : StronglyMeasurable f) :
    (∫ y, conj (f (-y)) ∂μ) = conj (∫ y, f y ∂μ) := by
  rw [integral_conj, ← integral_map_of_stronglyMeasurable measurable_neg hf, D.neg_measure]

/-- Exact Gram matrix on the whole reference, including the two disjoint orientations. -/
theorem coefficient_inner [IsFiniteMeasure μ] (s t : Bool) (q r J K : ℕ)
    (i : Weight (2 * J)) (k : Weight (2 * K)) :
    (∫ y, conj (D.coefficient s q J i y) * D.coefficient t r K k y ∂μ) =
      if (q, s) = (r, t) ∧ J = K ∧ i.val = k.val then (1 : ℂ) else 0 := by
  by_cases h : (q, s) = (r, t)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases s
    · let f := fun y => conj (D.positive q J i y) * D.positive q K k y
      have hf : StronglyMeasurable f := ((Complex.continuous_conj.measurable.comp
        (D.positive_measurable q J i)).mul (D.positive_measurable q K k)).stronglyMeasurable
      have he : (fun y => conj (D.coefficient false q J i y) * D.coefficient false q K k y) =
          fun y => conj (f (-y)) := by
        funext y
        simp [coefficient, f]
      rw [he, D.integral_neg_conj hf, D.positive_inner_same_band]
      by_cases h' : J = K ∧ i.val = k.val <;> simp [h']
    · simpa [coefficient] using D.positive_inner_same_band q J K i k
  · have he (y : Shell n) : conj (D.coefficient s q J i y) * D.coefficient t r K k y = 0 := by
      by_cases hy : y ∈ D.side q s
      · have hyr : y ∉ D.side r t := fun hr => Set.disjoint_left.mp (D.side_disjoint h) hy hr
        simp [D.coefficient_zero_of_not_mem hyr]
      · simp [D.coefficient_zero_of_not_mem hy]
    simp [he, h]

/-- The same hard multiplet in the L² space of the canonical hard reference. -/
def vector [IsFiniteMeasure μ] (s : Bool) (q J : ℕ) (i : Weight (2 * J)) : Lp ℂ 2 μ :=
  (D.coefficient_memLp s q J i).toLp (D.coefficient s q J i)

theorem vector_read [IsFiniteMeasure μ] (s : Bool) (q J : ℕ) (i : Weight (2 * J)) :
    ⇑(D.vector s q J i) =ᵐ[μ] D.coefficient s q J i :=
  (D.coefficient_memLp s q J i).coeFn_toLp

theorem vector_inner [IsFiniteMeasure μ] (s t : Bool) (q r J K : ℕ)
    (i : Weight (2 * J)) (k : Weight (2 * K)) :
    ⟪D.vector s q J i, D.vector t r K k⟫_ℂ =
      if (q, s) = (r, t) ∧ J = K ∧ i.val = k.val then (1 : ℂ) else 0 := by
  rw [MeasureTheory.L2.inner_def, ← D.coefficient_inner]
  apply integral_congr_ae
  filter_upwards [D.vector_read s q J i, D.vector_read t r K k] with y hy hz
  simp only [hy, hz, RCLike.inner_apply']

/-- Both orientation halves, all shape labels and all magnetic indices are orthonormal. -/
theorem orthonormal_vectors [IsFiniteMeasure μ] :
    Orthonormal ℂ (fun a : Bool × ℕ × (Σ J : ℕ, Weight (2 * J)) =>
      D.vector a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨s, q, J, i⟩ ⟨t, r, K, k⟩
  rw [D.vector_inner]
  by_cases h : (q, s) = (r, t)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    by_cases hJK : J = K
    · subst K
      simp [Fin.ext_iff]
    · simp [hJK]
  · have he : (s, q, (⟨J, i⟩ : Σ J : ℕ, Weight (2 * J))) ≠ (t, r, ⟨K, k⟩) := by
      intro e
      exact h (Prod.ext (congrArg (fun a => a.2.1) e) (congrArg Prod.fst e))
    simp [h, he]

end SignedBands
open MovingHardQuotient

/-- The actual eight- and nine-leg signed bands supply the profile interface. -/
def ofHanded (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) : SignedBands (reference c hn) where
  side := MovingHardHanded.side hn F
  side_measurable := MovingHardHanded.side_measurable hn F
  side_disjoint := by
    intro q r s t h
    by_cases hqr : q = r
    · subst r
      have hst : t = !s := by
        cases s <;> cases t <;> simp_all
      rw [hst]
      exact MovingHardHanded.sides_disjoint hn F q s
    · exact (F.apart hqr).mono (MovingHardHanded.side_subset hn F q s)
        (MovingHardHanded.side_subset hn F r t)
  side_act := MovingHardHanded.side_act hn F
  side_neg := MovingHardHanded.side_neg hn F
  frame := MovingHardQuotient.frame
  frame_measurable := MovingHardQuotient.frame_measurable m
  frame_act := fun {q} {y} hy R => MovingHardQuotient.frame_act hn
    (MovingHardHanded.side_subset hn F q true hy) R (Equiv.refl _)
  frame_perm := fun {q} {y} hy π => MovingHardQuotient.frame_perm hn
    (MovingHardHanded.side_subset hn F q true hy) π
  weight := fun _ _ => 1
  weightBound := 1
  weight_bound := fun _ _ => by simp
  weight_measurable := fun _ => measurable_const
  weight_act := fun _ _ _ _ => rfl
  weight_neg := fun _ _ => rfl
  positive_mass := fun q => by simpa using (MovingHardHanded.side_mass c hn F q true).1
  frame_haar := fun q => by simpa using MovingHardHanded.side_haar c hn F q true
  neg_measure := MovingHardHanded.reference_neg c hn

theorem ofHanded_mass (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (q : ℕ) :
    (ofHanded c hn F).mass q = reference c hn (MovingHardHanded.side hn F q true) := by
  simp [SignedBands.mass, SignedBands.weightedMeasure, ofHanded]

theorem ofHanded_hard_mem_patch (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) {s : Bool} {q J i : ℕ} {y : Shell (m + 2)}
    (h : (ofHanded c hn F).hard s q J i y ≠ 0) : y ∈ MovingHardGeometry.patch (m + 2) :=
  F.subset q (MovingHardHanded.side_subset hn F q s ((ofHanded c hn F).hard_mem_side h))

/-- The same normalized Gram matrix holds on every admissible weighted physical recoil fibre. -/
theorem physical_coefficient_inner (c : Constants) {m : ℕ} (hn : m + 2 = 8 ∨ m + 2 = 9)
    (F : Bands (m + 2)) (d : ℝ) (p : Space3) (hp : ‖p‖ < d / 100)
    (s t : Bool) (q r J K : ℕ) (i : Weight (2 * J)) (k : Weight (2 * K)) :
    let P := MovingHardGeometry.densityPatch c (n := m + 1) hn
    let ν := (vacancyMovingFibre c (d, p)).withDensity (fun y => ENNReal.ofReal (P.halfDensity y ^ 2))
    let D := ofHanded c hn F
    (∫ y, conj (D.coefficient s q J i (QG.Canonical.BindingRanges.shape y)) *
      D.coefficient t r K k (QG.Canonical.BindingRanges.shape y) ∂ν) =
      if (q, s) = (r, t) ∧ J = K ∧ i.val = k.val then (1 : ℂ) else 0 := by
  dsimp only
  let D := ofHanded c hn F
  have h : StronglyMeasurable (fun y => conj (D.coefficient s q J i y) * D.coefficient t r K k y) :=
    ((Complex.continuous_conj.measurable.comp (D.coefficient_measurable s q J i)).mul
      (D.coefficient_measurable t r K k)).stronglyMeasurable
  rw [← integral_map_of_stronglyMeasurable (vacancyShape_measurable _) h,
    (MovingHardGeometry.densityPatch c (n := m + 1) hn).fixedShape d p hp]
  let _ := reference_probability c hn
  exact D.coefficient_inner s t q r J K i k

end QG.Scalar.Binding.MovingHardSpinProfiles
