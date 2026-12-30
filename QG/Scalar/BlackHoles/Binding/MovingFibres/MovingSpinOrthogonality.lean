import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpin
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Scalar commutants and probability-Haar normalization for the frozen spin matrices. -/

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped Classical ComplexConjugate ComplexOrder Topology
open QG.Canonical.ReserveFibre QG.Scalar.Binding.MovingSpin

open private zeros weight magnetic mem_magnetic magnetic_nonempty scale scale_ne_zero
  magneticBasis_gram sum_left_basis sum_right_basis from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpin

namespace QG.Scalar.Binding.MovingSpinOrthogonality

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- The exact matrix on the full magnetic range, evaluated on the spin group. -/
def action (d : ℕ) (g : SU2) : Matrix (Weight d) (Weight d) ℂ :=
  symmetricPower d g.val

private theorem action_mul (d : ℕ) (g h : SU2) : action d (g * h) = action d g * action d h :=
  symmetricPower_mul d g.val h.val

private theorem action_unitary (d : ℕ) (g : SU2) :
    (action d g).conjTranspose * action d g = 1 :=
  symmetricPower_unitary d g.val (Matrix.mem_unitaryGroup_iff'.mp g.property.1)

private def diagonalWeight {d : ℕ} (t : Fin 2 → ℂ) (m : Weight d) : ℂ :=
  t 0 ^ m.val * t 1 ^ (d - m.val)

private theorem prod_word {d : ℕ} (t : Fin 2 → ℂ) (u : MovingSpin.Word d) :
    (∏ i, t (u i)) = diagonalWeight t (weight u) := by
  have hcard : (Finset.univ.filter (fun i : Fin d => u i ≠ 0)).card = d - (zeros u).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : Fin d => u i = 0)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    change (zeros u).card + (Finset.univ.filter (fun i : Fin d => u i ≠ 0)).card = d at h
    omega
  have h0 : (∏ i ∈ zeros u, t (u i)) = t 0 ^ (zeros u).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin d => u i ≠ 0), t (u i)) =
      t 1 ^ (Finset.univ.filter (fun i : Fin d => u i ≠ 0)).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Fin.eq_one_of_ne_zero _ (Finset.mem_filter.mp hi).2]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => u i = 0)]
  change (∏ i ∈ zeros u, t (u i)) * _ = _
  rw [h0, h1, hcard]
  rfl

private theorem wordMatrix_diagonal (d : ℕ) (t : Fin 2 → ℂ) :
    wordMatrix d (Matrix.diagonal t) = Matrix.diagonal (fun u => diagonalWeight t (weight u)) := by
  ext u v
  by_cases h : u = v
  · subst v
    simpa [wordMatrix] using prod_word t u
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

private theorem symmetricPower_diagonal (d : ℕ) (t : Fin 2 → ℂ) :
    symmetricPower d (Matrix.diagonal t) = Matrix.diagonal (diagonalWeight (d := d) t) := by
  have hB : (Matrix.diagonal (fun u : MovingSpin.Word d => diagonalWeight t (weight u)) * magneticBasis d :
      Matrix (MovingSpin.Word d) (Weight d) ℂ) = magneticBasis d * Matrix.diagonal (diagonalWeight (d := d) t) := by
    ext u m
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : u ∈ magnetic m
    · rw [(mem_magnetic u m).mp h, mul_comm]
    · simp [magneticBasis, h]
  rw [symmetricPower, wordMatrix_diagonal, hB, ← Matrix.mul_assoc, magneticBasis_gram, Matrix.one_mul]

private def torus (z : ℂ) (hz : ‖z‖ = 1) : SU2 := by
  have hzstar : star z * z = 1 := by
    simp [Complex.conj_mul', hz]
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hs : star z = z⁻¹ := by
    calc
      star z = star z * z * z⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      _ = _ := by rw [hzstar, one_mul]
  refine ⟨Matrix.diagonal ![z, z⁻¹], Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change (Matrix.diagonal ![z, z⁻¹]).conjTranspose * Matrix.diagonal ![z, z⁻¹] = 1
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i
      · simpa using hzstar
      · change star (z⁻¹) * z⁻¹ = 1
        rw [star_inv₀, hs, inv_inv, mul_inv_cancel₀ hz0]
    · simp [h]
  · rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact mul_inv_cancel₀ hz0

private theorem diagonalWeight_torus (d : ℕ) (z : ℂ) (hz : z ≠ 0) (m : Weight d) :
    diagonalWeight ![z, z⁻¹] m * z ^ d = z ^ (2 * m.val) := by
  have hsplit : z ^ d = z ^ (d - m.val) * z ^ m.val := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ m.isLt)]
  simp only [diagonalWeight, Matrix.cons_val_zero, Matrix.cons_val_one, inv_pow]
  calc
    _ = z ^ m.val * ((z ^ (d - m.val))⁻¹ * (z ^ (d - m.val) * z ^ m.val)) := by
      rw [← hsplit, mul_assoc]
    _ = z ^ (2 * m.val) := by
      rw [← mul_assoc (z ^ (d - m.val))⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hz), one_mul, ← pow_add, two_mul]

private theorem exists_separating_diagonal (d : ℕ) :
    ∃ (g : SU2) (χ : Weight d → ℂ), Function.Injective χ ∧ action d g = Matrix.diagonal χ := by
  let k := 2 * d + 1
  have hk : k ≠ 0 := Nat.succ_ne_zero _
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)
  have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
  have hnorm := hz.norm'_eq_one hk
  have hz0 : z ≠ 0 := by
    intro he
    simp [he] at hnorm
  refine ⟨torus z hnorm, diagonalWeight ![z, z⁻¹], ?_, symmetricPower_diagonal d _⟩
  intro i j h
  have hep : z ^ (2 * i.val) = z ^ (2 * j.val) := by
    rw [← diagonalWeight_torus d z hz0, ← diagonalWeight_torus d z hz0, h]
  have hi : 2 * i.val < k := by dsimp [k]; omega
  have hj : 2 * j.val < k := by dsimp [k]; omega
  exact Fin.ext (by have := hz.pow_inj hi hj hep; omega)

private def mixValue : ℂ := (Real.sqrt (1 / 2) : ℝ)

private theorem mixValue_sq : mixValue * mixValue = (1 / 2 : ℂ) := by
  rw [mixValue, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]

private theorem mixValue_ne_zero : mixValue ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'

private theorem star_mixValue : (starRingEnd ℂ) mixValue = mixValue := by simp [mixValue]

private def mixing : SU2 := by
  let A : SpinMatrix := !![mixValue, -mixValue; mixValue, mixValue]
  refine ⟨A, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩⟩
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change A.conjTranspose * A = 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.one_apply, star_mixValue, mixValue_sq]
  · rw [Matrix.det_fin_two]
    norm_num [A, mixValue_sq]

private theorem extreme_word {d : ℕ} {u : MovingSpin.Word d} (h : u ∈ magnetic (Fin.last d)) :
    ∀ i, u i = 0 := by
  intro i
  have hc : (zeros u).card = d := (Finset.mem_filter.mp h).2
  have he : zeros u = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hc])
  exact (Finset.mem_filter.mp (show i ∈ zeros u by rw [he]; exact Finset.mem_univ _)).2

private theorem mixing_column_nonzero (d : ℕ) (i : Weight d) :
    action d mixing i (Fin.last d) ≠ 0 := by
  have hprod (u v : MovingSpin.Word d) (hv : v ∈ magnetic (Fin.last d)) :
      wordMatrix d mixing.val u v = mixValue ^ d := by
    unfold wordMatrix
    have hentry (j : Fin 2) : mixing.val j 0 = mixValue := by fin_cases j <;> rfl
    simp only [extreme_word hv, hentry, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs (u : MovingSpin.Word d) : (wordMatrix d mixing.val * magneticBasis d) u (Fin.last d) =
      ((magnetic (Fin.last d)).card : ℂ) * (mixValue ^ d * (scale (Fin.last d))⁻¹) := by
    rw [sum_right_basis]
    rw [Finset.sum_congr rfl (fun v hv => congrArg (· * (scale (Fin.last d))⁻¹) (hprod u v hv))]
    simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard (m : Weight d) : ((magnetic m).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (magnetic_nonempty m).card_pos.ne'
  rw [action, symmetricPower, sum_left_basis]
  simp_rw [hs]
  simp only [Finset.sum_const, nsmul_eq_mul]
  exact mul_ne_zero (hcard i) (mul_ne_zero (inv_ne_zero (scale_ne_zero i))
    (mul_ne_zero (hcard _) (mul_ne_zero (pow_ne_zero _ mixValue_ne_zero) (inv_ne_zero (scale_ne_zero _)))))

/-- Every matrix commuting with the full spin action is scalar. -/
theorem scalar_commutant (d : ℕ) (X : Matrix (Weight d) (Weight d) ℂ)
    (hX : ∀ g : SU2, action d g * X = X * action d g) :
    ∃ a : ℂ, X = a • 1 := by
  obtain ⟨g, χ, hinj, hg⟩ := exists_separating_diagonal d
  have hd : X = Matrix.diagonal (fun i => X i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      have he : χ i * X i j = X i j * χ j := by
        simpa only [hg, Matrix.diagonal_mul, Matrix.mul_diagonal] using
          congrArg (fun M : Matrix (Weight d) (Weight d) ℂ => M i j) (hX g)
      have hp : (χ i - χ j) * X i j = 0 := by
        rw [sub_mul, he, mul_comm (χ j), sub_self]
      exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (fun h => hij (hinj h)))
  let a := X (Fin.last d) (Fin.last d)
  have hall (i : Weight d) : X i i = a := by
    have he := congrArg (fun M : Matrix (Weight d) (Weight d) ℂ => M i (Fin.last d)) (hX mixing)
    change (action d mixing * X) i (Fin.last d) = (X * action d mixing) i (Fin.last d) at he
    rw [hd, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    apply mul_right_cancel₀ (mixing_column_nonzero d i)
    exact he.symm.trans (mul_comm _ _)
  refine ⟨a, ?_⟩
  rw [hd]
  ext i j
  by_cases h : i = j
  · subst j
    simp [hall]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private theorem action_inv (d : ℕ) (g : SU2) :
    action d g⁻¹ = (action d g).conjTranspose :=
  symmetricPower_conjTranspose d g.val

private theorem adjoint_intertwines {d e : ℕ} {X : Matrix (Weight d) (Weight e) ℂ}
    (hX : ∀ g : SU2, (action d g * X : Matrix (Weight d) (Weight e) ℂ) = X * action e g)
    (g : SU2) :
    (action e g * X.conjTranspose : Matrix (Weight e) (Weight d) ℂ) =
      X.conjTranspose * action d g := by
  simpa only [Matrix.conjTranspose_mul, action_inv, Matrix.conjTranspose_conjTranspose] using
    (congrArg Matrix.conjTranspose (hX g⁻¹)).symm

private theorem intertwiner_eq_zero_of_lt {d e : ℕ} (hde : d < e)
    (X : Matrix (Weight d) (Weight e) ℂ)
    (hX : ∀ g : SU2, (action d g * X : Matrix (Weight d) (Weight e) ℂ) = X * action e g) :
    X = 0 := by
  obtain ⟨a, ha⟩ := scalar_commutant e (X.conjTranspose * X) fun g => by
    rw [← Matrix.mul_assoc, adjoint_intertwines hX g, Matrix.mul_assoc, hX g, ← Matrix.mul_assoc]
  have ha0 : a = 0 := by
    by_contra ha0
    have hrank := Matrix.rank_le_card_height X
    have heq := congrArg Matrix.rank ha
    rw [Matrix.rank_conjTranspose_mul_self,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha0),
      Matrix.rank_one] at heq
    simp only [Fintype.card_fin] at hrank heq
    omega
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  simpa [ha0] using ha

/-- Distinct symmetric degrees admit no nonzero matrix intertwiner. -/
theorem intertwiner_eq_zero {d e : ℕ} (hde : d ≠ e)
    (X : Matrix (Weight d) (Weight e) ℂ)
    (hX : ∀ g : SU2, (action d g * X : Matrix (Weight d) (Weight e) ℂ) = X * action e g) :
    X = 0 := by
  rcases lt_or_gt_of_ne hde with h | h
  · exact intertwiner_eq_zero_of_lt h X hX
  · simpa using congrArg Matrix.conjTranspose
      (intertwiner_eq_zero_of_lt h X.conjTranspose (adjoint_intertwines hX))

private instance : IsTopologicalGroup SU2 where
  continuous_mul := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    apply Continuous.subtype_mk
    change Continuous (fun g : SU2 => g.val.conjTranspose)
    exact continuous_subtype_val.matrix_conjTranspose

private theorem norm_entry_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.conjTranspose * A = 1) (i j : n) :
    ‖A i j‖ ≤ 1 := by
  have hcol := congrArg (fun M : Matrix n n ℂ => M j j) hA
  have hsum : ∑ k, ‖A k j‖ ^ 2 = 1 := by
    have hc : ∑ k, ((‖A k j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_pow] using hcol
    exact_mod_cast hc
  have hi := Finset.single_le_sum (f := fun k => ‖A k j‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hsum] at hi
  nlinarith [norm_nonneg (A i j)]

private instance : CompactSpace SU2 := by
  apply isCompact_iff_compactSpace.mp
  have hcompact : IsCompact ((Metric.closedBall (0 : ℂ) 1).matrix : Set SpinMatrix) :=
    (isCompact_closedBall _ _).matrix
  refine hcompact.of_isClosed_subset ?_ ?_
  · change IsClosed {A : SpinMatrix | A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ}
    have he : {A : SpinMatrix | A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ} =
        {A : SpinMatrix | A.conjTranspose * A = 1 ∧ A.det = 1} := by
      ext A
      exact Matrix.mem_specialUnitaryGroup_iff.trans
        (and_congr_left' Matrix.mem_unitaryGroup_iff')
    rw [he]
    exact (isClosed_eq (continuous_id.matrix_conjTranspose.mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  · intro A hA i j
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      norm_entry_le_one A (Matrix.mem_unitaryGroup_iff'.mp hA.1) i j

private instance : SecondCountableTopology SU2 :=
  @secondCountableTopology_induced SU2 SpinMatrix inferInstance
    (inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))) Subtype.val

private def positiveUniv : PositiveCompacts SU2 :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- Haar measure on the spin group, normalized to total mass one. -/
def haar : Measure SU2 := Measure.haarMeasure positiveUniv

instance : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self (K₀ := positiveUniv)⟩

instance : Measure.IsHaarMeasure haar := Measure.isHaarMeasure_haarMeasure positiveUniv

private theorem continuous_action (d : ℕ) : Continuous (action d) :=
  (continuous_symmetricPower d).comp continuous_subtype_val

private def integrateEntries {m n : Type*} (F : SU2 → Matrix m n ℂ) : Matrix m n ℂ :=
  fun i j => ∫ g, F g i j ∂haar

private theorem integrateEntries_mul_left {l m n : Type*} [Fintype m]
    (A : Matrix l m ℂ) (F : SU2 → Matrix m n ℂ) (hF : Continuous F) :
    (integrateEntries (fun g => A * F g) : Matrix l n ℂ) = A * integrateEntries F := by
  ext i j
  simp only [integrateEntries, Matrix.mul_apply]
  rw [integral_finsetSum Finset.univ (fun k _ =>
    (hF.matrix_elem k j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.const_mul (A i k))]
  simp only [integral_const_mul]

private theorem integrateEntries_mul_right {l m n : Type*} [Fintype m]
    (F : SU2 → Matrix l m ℂ) (A : Matrix m n ℂ) (hF : Continuous F) :
    (integrateEntries (fun g => F g * A) : Matrix l n ℂ) = integrateEntries F * A := by
  ext i j
  simp only [integrateEntries, Matrix.mul_apply]
  rw [integral_finsetSum Finset.univ (fun k _ =>
    (hF.matrix_elem i k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.mul_const (A k j))]
  simp only [integral_mul_const]

private def orbit {d e : ℕ} (X : Matrix (Weight d) (Weight e) ℂ) (g : SU2) :
    Matrix (Weight d) (Weight e) ℂ :=
  (action d g * X) * (action e g).conjTranspose

private theorem continuous_orbit {d e : ℕ} (X : Matrix (Weight d) (Weight e) ℂ) :
    Continuous (orbit X) :=
  ((continuous_action d).matrix_mul continuous_const).matrix_mul
    (continuous_action e).matrix_conjTranspose

private theorem orbit_mul {d e : ℕ} (X : Matrix (Weight d) (Weight e) ℂ) (h g : SU2) :
    orbit X (h * g) = (action d h * orbit X g) * (action e h).conjTranspose := by
  simp only [orbit, action_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem average_intertwines {d e : ℕ} (X : Matrix (Weight d) (Weight e) ℂ) (h : SU2) :
    (action d h * integrateEntries (orbit X) : Matrix (Weight d) (Weight e) ℂ) =
      integrateEntries (orbit X) * action e h := by
  have havg : ((action d h * integrateEntries (orbit X)) * (action e h).conjTranspose :
      Matrix (Weight d) (Weight e) ℂ) = integrateEntries (orbit X) := by
    rw [← integrateEntries_mul_left _ _ (continuous_orbit X),
      ← integrateEntries_mul_right _ _
        (continuous_const.matrix_mul (continuous_orbit X))]
    ext i j
    simp only [integrateEntries, ← orbit_mul]
    exact integral_mul_left_eq_self (fun g => orbit X g i j) h
  calc
    _ = ((action d h * integrateEntries (orbit X)) * (action e h).conjTranspose) *
          action e h := by rw [Matrix.mul_assoc, action_unitary, Matrix.mul_one]
    _ = _ := by rw [havg]

private theorem trace_average {d : ℕ} (X : Matrix (Weight d) (Weight d) ℂ) :
    (integrateEntries (orbit X)).trace = X.trace := by
  change (∑ i, ∫ g, orbit X g i i ∂haar) = _
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    ((continuous_orbit X).matrix_elem i i).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  have htrace (g : SU2) : (orbit X g).trace = X.trace := by
    rw [orbit, Matrix.trace_mul_cycle, action_unitary, Matrix.one_mul]
  change (∫ g, (orbit X g).trace ∂haar) = _
  simp only [htrace, integral_const, probReal_univ, one_smul]

/-- Averaging conjugation yields normalized trace on each spin block. -/
private theorem average_equal {d : ℕ} (X : Matrix (Weight d) (Weight d) ℂ) :
    integrateEntries (orbit X) = (X.trace / (d + 1 : ℂ)) • 1 := by
  obtain ⟨a, ha⟩ := scalar_commutant d _ (average_intertwines X)
  have he := congrArg Matrix.trace ha
  rw [trace_average, Matrix.trace_smul, Matrix.trace_one] at he
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, smul_eq_mul] at he
  have hne : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)
  rw [ha, (div_eq_iff hne).2 he]

private theorem orbit_single {d e : ℕ} (i j : Weight d) (k l : Weight e) (g : SU2) :
    orbit (Matrix.single j l (1 : ℂ)) g i k = action d g i j * star (action e g k l) := by
  have hp (r : Weight e) : (action d g * Matrix.single j l (1 : ℂ)) i r =
      if r = l then action d g i j else 0 := by
    by_cases h : r = l
    · subst r
      simp
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, ite_eq_right h]
  rw [orbit, Matrix.mul_apply]
  simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Matrix.conjTranspose_apply]

/-- Equal-spin coefficient orthogonality, with mass-one Haar normalization. -/
theorem haar_equal (J : ℕ) (i j k l : Weight (2 * J)) :
    (∫ g, action (2 * J) g i j * star (action (2 * J) g k l) ∂haar) =
      if i = k ∧ j = l then (1 : ℂ) / (2 * J + 1 : ℂ) else 0 := by
  have he := congrArg (fun A : Matrix (Weight (2 * J)) (Weight (2 * J)) ℂ => A i k)
    (average_equal (Matrix.single j l (1 : ℂ)))
  by_cases hj : j = l
  · subst l
    simpa [integrateEntries, orbit_single, Matrix.trace_single_eq_same, Matrix.one_apply] using he
  · simpa [integrateEntries, orbit_single, Matrix.trace_single_eq_of_ne j l (1 : ℂ) hj, hj] using he

/-- Coefficients of distinct integer spins are orthogonal in probability Haar. -/
theorem haar_ne {J K : ℕ} (h : J ≠ K) (i j : Weight (2 * J)) (k l : Weight (2 * K)) :
    (∫ g, action (2 * J) g i j * star (action (2 * K) g k l) ∂haar) = 0 := by
  have hdeg : 2 * J ≠ 2 * K := by omega
  let X : Matrix (Weight (2 * J)) (Weight (2 * K)) ℂ := Matrix.single j l 1
  have hz := intertwiner_eq_zero hdeg (integrateEntries (orbit X)) (average_intertwines X)
  simpa only [X, integrateEntries, orbit_single, Matrix.zero_apply] using
    congrArg (fun A : Matrix (Weight (2 * J)) (Weight (2 * K)) ℂ => A i k) hz

/-- The group action uses precisely the frozen spin coefficient of every physical lift. -/
theorem action_eq_spinEntry (R : Rotation) (J : ℕ) (i j : Weight (2 * J)) :
    action (2 * J) ⟨R.spin, Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨Matrix.mem_unitaryGroup_iff'.mpr R.unitary, R.determinant⟩⟩ i j = spinEntry R J i.val j.val :=
  (spinEntry_eq R J i j).symm

end QG.Scalar.Binding.MovingSpinOrthogonality
