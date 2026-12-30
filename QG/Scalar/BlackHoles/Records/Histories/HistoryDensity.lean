import QG.Scalar.BlackHoles.Records.Histories.PathDiscrepancy
import QG.Scalar.BlackHoles.Records.Histories.LoadedPaths
import QG.Scalar.BlackHoles.Records.Histories.MatrixInstrument

/-! The physical prefix matrix on the actual driven internal levels, and
the weighted discrepancy bound for arbitrary finite positive densities. -/

noncomputable section
open scoped Classical ComplexConjugate ComplexOrder Matrix
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The actual amplitude matrix from the input level to the remaining level
of a history at a specified prefix. -/
def prefixMatrix (z : Draw t) (π : Path t) (m : ℕ) :
    Matrix (Fin (D d R (prior t π m))) (Fin (D d R s₀)) ℂ :=
  fun b a => pathVector t z π m (fun i => if i = a.val then 1 else 0) b.val

theorem prefixMatrix_mulVec (z : Draw t) (π : Path t)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (v : Fin (D d R s₀) → ℂ) :
    prefixMatrix t z π m *ᵥ v = fun b => pathVector t z π m (inputColumn v) b.val := by
  funext b
  rw [Matrix.mulVec_apply_eq_sum, pathVector_expand t z π v m hm b.val]
  rfl


private theorem inputColumn_single {n : ℕ} (i : Fin n) :
    inputColumn (Pi.single i (1 : ℂ)) = fun j => if j = i.val then 1 else 0 := by
  funext j
  by_cases h : j = i.val
  · subst j
    simp [inputColumn, i.isLt]
  · by_cases hj : j < n
    · simp [inputColumn, hj, h, Pi.single_eq_of_ne (show (⟨j,hj⟩ : Fin n) ≠ i from
        fun e => h (congrArg Fin.val e))]
    · simp [inputColumn, hj, h]

/-- The Gram sum of the actual prefix matrices. The prefactor is precisely the
number of unused suffixes for each prefix in the fixed full path alphabet. -/
theorem prefixMatrix_complete (hR : 0 < R) (z : Draw t)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds) :
    (∑ π : Path t, (prefixMatrix t z π m)ᴴ * prefixMatrix t z π m) =
      (continuationCount t m : ℂ) • (1 : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) := by
  ext i j
  have he :
      (∑ π : Path t, ((prefixMatrix t z π m)ᴴ * prefixMatrix t z π m) i j) =
        ∑ π, pathPair t z π m (inputColumn (Pi.single j 1)) (inputColumn (Pi.single i 1)) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Matrix.mul_apply, pathPair, levelPair, ← Fin.sum_univ_eq_sum_range,
      inputColumn_single, inputColumn_single]
    simp only [Matrix.conjTranspose_apply, prefixMatrix]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [Matrix.sum_apply, he, pathPair_prefix_sum t hR z _ _ hm, inputColumn_pair,
    Matrix.smul_apply, Matrix.one_apply]
  simp only [continuationCount, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_natCast,
    Complex.ofReal_one, smul_eq_mul]
  congr 1
  rw [Finset.sum_eq_single j]
  · by_cases hij : i = j
    · subst i
      simp
    · simp [hij]
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · simp

/-- The finite rectangular Kraus family for the prefix measurement, indexed by
full paths with their continuation multiplicity divided out. -/
def prefixKraus (z : Draw t) (π : Path t) (m : ℕ) :
    Matrix (Fin (D d R (prior t π m))) (Fin (D d R s₀)) ℂ :=
  ((Real.sqrt (continuationCount t m))⁻¹ : ℝ) • prefixMatrix t z π m

theorem prefixKraus_complete (hR : 0 < R) (z : Draw t)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds) :
    (∑ π : Path t, (prefixKraus t z π m)ᴴ * prefixKraus t z π m) = 1 := by
  let N := continuationCount t m
  have hN : 0 < N := by unfold N continuationCount; positivity
  have he (π : Path t) :
      (prefixKraus t z π m)ᴴ * prefixKraus t z π m =
        (N⁻¹ : ℝ) • ((prefixMatrix t z π m)ᴴ * prefixMatrix t z π m) := by
    simp only [prefixKraus, N, Matrix.conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, inv_pow,
      Real.sq_sqrt hN.le]
  simp_rw [he, ← Finset.smul_sum, prefixMatrix_complete t hR z hm]
  change N⁻¹ • ((N : ℂ) • (1 : Matrix _ _ ℂ)) = _
  rw [← Complex.coe_smul, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀, one_smul]
  exact_mod_cast hN.ne'

/-- The prefix operator composes with the actual rectangular contact and
mixer at the next port. Its row indices use the exact energy subtraction. -/
theorem prefixMatrix_succ (hR : 0 < R) (z : Draw t) (π : Path t) (u : t.Port) :
    Matrix.reindex (finCongr (congrArg (D d R) (prior_succ t π u))) (Equiv.refl _)
      (prefixMatrix t z π (u.val+1)) =
      vacuumContactMatrix t u z (prior t π u.val) (π u).val *
        mixer t u z (prior t π u.val) * prefixMatrix t z π u.val := by
  ext b j
  change pathVector t z π (u.val+1) (fun i => if i = j.val then 1 else 0) b.val = _
  rw [pathVector_succ]
  exact (vacuumContactMatrix_step t hR u z (prior t π u.val) (π u).val
    (pathVector t z π u.val (fun i => if i = j.val then 1 else 0)) b).symm

/-- Occupation probability for a mixed state, using the actual driven
amplitude product, including the canonical shared phases. -/
def matrixHistoryMass (z : Draw t) (π : Path t) (m : ℕ)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) : ℝ :=
  (prefixMatrix t z π m * ρ * (prefixMatrix t z π m)ᴴ).trace.re

theorem matrixHistoryMass_pure (z : Draw t) (π : Path t)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (v : Fin (D d R s₀) → ℂ) :
    matrixHistoryMass t z π m (Matrix.vecMulVec v (fun i => conj (v i))) =
      pathMass t z π m (inputColumn v) := by
  rw [matrixHistoryMass, matrix_rankOne_conjugation, Matrix.trace_vecMulVec]
  change (∑ j, (prefixMatrix t z π m *ᵥ v) j * conj ((prefixMatrix t z π m *ᵥ v) j)).re = _
  rw [prefixMatrix_mulVec t z π hm v, pathMass, pathPair, levelPair, ← Fin.sum_univ_eq_sum_range]

private theorem matrixHistoryMass_mixture {I : Type*} [Fintype I] (z : Draw t) (π : Path t)
    (m : ℕ) (p : I → ℝ) (X : I → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    matrixHistoryMass t z π m (∑ j, (p j : ℂ) • X j) =
      ∑ j, p j * matrixHistoryMass t z π m (X j) := by
  simp only [matrixHistoryMass, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [smul_eq_mul, Complex.mul_re]

private theorem density_eigendecomposition {n : Type*} [Fintype n] (X : Matrix n n ℂ)
    (hX : X.PosSemidef) :
    X = ∑ j, (hX.isHermitian.eigenvalues j : ℂ) • Matrix.vecMulVec
      (fun i => hX.isHermitian.eigenvectorUnitary i j)
      (fun i => conj (hX.isHermitian.eigenvectorUnitary i j)) := by
  let U := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℂ)
  let p := hX.isHermitian.eigenvalues
  have he : X = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := by
    rw [hX.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  ext i k
  conv_lhs => rw [he]
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  rw [show (∑ j, (∑ a, U i a * Matrix.diagonal (fun i => (p i : ℂ)) a j) * star (U k j)) =
    ∑ j, (U i j * (p j : ℂ)) * star (U k j) from Finset.sum_congr rfl fun j _ => by
      rw [← Matrix.mul_apply, Matrix.mul_diagonal]]
  exact Finset.sum_congr rfl fun j _ => by change _ = (p j : ℂ) * (U i j * star (U k j)); ring

private theorem density_eigenvector_mass
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hρ : ρ.PosSemidef)
    (j : Fin (D d R s₀)) :
    levelPair d R s₀ (inputColumn (fun i => hρ.isHermitian.eigenvectorUnitary i j))
      (inputColumn (fun i => hρ.isHermitian.eigenvectorUnitary i j)) = 1 := by
  let e := hρ.isHermitian.eigenvectorBasis j
  rw [inputColumn_pair]
  simp only [Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.mul_conj]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_one]
  apply congrArg Complex.ofReal
  have he : ‖e‖ ^ 2 = 1 := by rw [hρ.isHermitian.eigenvectorBasis.norm_eq_one, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at he
  simpa only [Complex.sq_norm] using he

private theorem pathMass_average (hR : 0 < R) (π : Path t)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (v : ℕ → ℂ)
    (hv : levelPair d R s₀ v v = 1) :
    realAverage (fun z => pathMass t z π m v) = pathLaw t π m := by
  have he (z : Draw t) : (pathMass t z π m v : ℂ) = pathPair t z π m v v := by
    unfold pathMass pathPair levelPair
    simp only [Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.ofReal_sum]
  unfold realAverage
  simp only [he, pathPair_moment t hR π v v hm, hv, mul_one, pathLaw]
  have hf (u : t.Port) :
      (if u.val < m then (contactLaw t u (prior t π u.val) (π u).val : ℂ) else 1) =
      ((if u.val < m then contactLaw t u (prior t π u.val) (π u).val else 1 : ℝ) : ℂ) := by
    by_cases hu : u.val < m <;> simp [hu]
  simp only [hf, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- For every prefix, averaging its actual Born probability over the finite
draw gives its exact numerical path weight, even below the dimension floor. -/
theorem matrixHistoryMass_average (hR : 0 < R) (π : Path t)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    realAverage (fun z => matrixHistoryMass t z π m ρ) = pathLaw t π m := by
  let p := hρ.isHermitian.eigenvalues
  let v (j i : Fin (D d R s₀)) := hρ.isHermitian.eigenvectorUnitary i j
  have hp : ∑ j, p j = 1 := by
    have h : ρ.trace = ∑ j, (p j : ℂ) := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [htr, ← Complex.ofReal_sum, ← Complex.ofReal_one] at h
    exact Complex.ofReal_injective h.symm
  have hmass (z : Draw t) : matrixHistoryMass t z π m ρ =
      ∑ j, p j * pathMass t z π m (inputColumn (v j)) := by
    rw [density_eigendecomposition ρ hρ, matrixHistoryMass_mixture]
    exact Finset.sum_congr rfl fun j _ => congrArg (p j * ·) (matrixHistoryMass_pure t z π hm (v j))
  simp only [realAverage_formula, hmass]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]
  have hmean (j : Fin (D d R s₀)) :
      (∑ z, p j * pathMass t z π m (inputColumn (v j))) / (Fintype.card (Draw t) : ℝ) =
        p j * pathLaw t π m := by
    rw [← Finset.mul_sum, mul_div_assoc, ← realAverage_formula,
      pathMass_average t hR π hm _ (density_eigenvector_mass ρ hρ j)]
  simp_rw [hmean, ← Finset.sum_mul, hp, one_mul]

/-- Weighted ℓ¹ difference from the same classical law, restricted to
prefixes whose end level is at least the fixed floor. -/
def matrixHistoryDiscrepancy (z : Draw t)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (m floor : ℕ) : ℝ :=
  (∑ π : Path t, if floor ≤ prior t π m then |matrixHistoryMass t z π m ρ - pathLaw t π m|
    else 0) / continuationCount t m

private theorem matrixHistoryDiscrepancy_le_mixture (z : Draw t)
    {ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ} (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) {m : ℕ} (hm : m ≤ t.slots*t.rounds) (floor : ℕ) :
    matrixHistoryDiscrepancy t z ρ m floor ≤
      ∑ j, hρ.isHermitian.eigenvalues j *
        historyDiscrepancy t z (inputColumn (fun i => hρ.isHermitian.eigenvectorUnitary i j)) m floor := by
  let p := hρ.isHermitian.eigenvalues
  let v j := inputColumn (fun i => hρ.isHermitian.eigenvectorUnitary i j)
  have hp : ∑ j, p j = 1 := by
    have h : ρ.trace = ∑ j, (p j : ℂ) := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [ht, ← Complex.ofReal_sum, ← Complex.ofReal_one] at h
    exact (Complex.ofReal_injective h).symm
  have hmixture (π : Path t) : matrixHistoryMass t z π m ρ = ∑ j, p j * pathMass t z π m (v j) := by
    conv_lhs => rw [density_eigendecomposition ρ hρ]
    rw [matrixHistoryMass_mixture]
    exact Finset.sum_congr rfl fun j _ => congrArg (p j * ·) (matrixHistoryMass_pure t z π hm _)
  have h (π : Path t) :
      |matrixHistoryMass t z π m ρ - pathLaw t π m| ≤
        ∑ j, p j * |pathMass t z π m (v j) - pathLaw t π m| := by
    have hd : matrixHistoryMass t z π m ρ - pathLaw t π m =
        ∑ j, p j * (pathMass t z π m (v j) - pathLaw t π m) := by
      simp only [hmixture, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    rw [hd]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_mul, abs_of_nonneg (hρ.eigenvalues_nonneg j)]
  change (∑ π : Path t, if floor ≤ prior t π m then |matrixHistoryMass t z π m ρ - pathLaw t π m|
      else 0) / continuationCount t m ≤
    ∑ j, p j * ((∑ π : Path t, if floor ≤ prior t π m then
      |pathMass t z π m (v j) - pathLaw t π m| else 0) / continuationCount t m)
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  refine div_le_div_of_nonneg_right ?_ (by unfold continuationCount; positivity)
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (D d R s₀)))) (t := (Finset.univ : Finset (Path t)))]
  refine Finset.sum_le_sum fun π _ => ?_
  by_cases hf : floor ≤ prior t π m
  · simpa only [ite_eq_left hf] using h π
  · simp [hf]

private theorem finiteRms_weighted_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (f : I → Ω → ℝ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    finiteRms (fun z => ∑ j, p j * f j z) ≤ ∑ j, p j * finiteRms (f j) := by
  rw [show (fun z => ∑ j, p j * f j z) = ∑ j, p j • f j from by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
  simp only [finiteRms, WithLp.toLp_sum, WithLp.toLp_smul, ← mul_div_assoc, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp j)])

/-- The weighted path bound on an arbitrary positive trace-one matrix on the
canonical input level. The estimate is on the same draw and floor as the
pure-vector theorem. -/
theorem matrixHistoryDiscrepancy_rms (hR : 0 < R)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) (floor : ℕ) :
    finiteRms (fun z => matrixHistoryDiscrepancy t z ρ m floor) ≤
      m * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ)) := by
  let p := hρ.isHermitian.eigenvalues
  let v j := inputColumn (fun i => hρ.isHermitian.eigenvectorUnitary i j)
  let C := m * Real.sqrt (2 * (s₀ + 1) / (D d R floor : ℝ))
  have hpt : ∑ j, p j = 1 := by
    have h : ρ.trace = ∑ j, (p j : ℂ) := hρ.isHermitian.trace_eq_sum_eigenvalues
    rw [ht, ← Complex.ofReal_sum, ← Complex.ofReal_one] at h
    exact (Complex.ofReal_injective h).symm
  have hnonneg (z) : 0 ≤ matrixHistoryDiscrepancy t z ρ m floor := by
    unfold matrixHistoryDiscrepancy
    refine div_nonneg (Finset.sum_nonneg fun π _ => ?_) (by unfold continuationCount; positivity)
    split_ifs
    · exact abs_nonneg _
    · rfl
  calc
    _ ≤ finiteRms (fun z => ∑ j, p j * historyDiscrepancy t z (v j) m floor) :=
      finiteRms_mono hnonneg (fun z => matrixHistoryDiscrepancy_le_mixture t z hρ ht hm floor)
    _ ≤ ∑ j, p j * finiteRms (fun z => historyDiscrepancy t z (v j) m floor) :=
      finiteRms_weighted_sum _ p (fun j => hρ.eigenvalues_nonneg j)
    _ ≤ ∑ j, p j * C := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (historyDiscrepancy_rms t hR (v j) (density_eigenvector_mass ρ hρ j) hm floor)
      (hρ.eigenvalues_nonneg j)
    _ = _ := by rw [← Finset.sum_mul, hpt, one_mul]

/-- Every normalized matrix density induces a normalized prefix law. The
unnormalized sum here counts the unused continuations. -/
theorem matrixHistoryMass_sum (hR : 0 < R) (z : Draw t)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (ht : ρ.trace = 1)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds) :
    (∑ π, matrixHistoryMass t z π m ρ) = continuationCount t m := by
  simp only [matrixHistoryMass, ← Complex.re_sum]
  have h (π : Path t) : Matrix.trace (prefixMatrix t z π m * ρ * (prefixMatrix t z π m)ᴴ) =
      Matrix.trace (ρ * ((prefixMatrix t z π m)ᴴ * prefixMatrix t z π m)) := by
    rw [Matrix.trace_mul_cycle (prefixMatrix t z π m),
      Matrix.trace_mul_comm ((prefixMatrix t z π m)ᴴ * prefixMatrix t z π m)]
  simp only [h, ← Matrix.trace_sum, ← Matrix.mul_sum, prefixMatrix_complete t hR z hm,
    Matrix.mul_smul, Matrix.trace_smul, ht, smul_eq_mul, mul_one, Complex.ofReal_re]

/-- An arbitrary positive input matrix gives nonnegative probabilities
at every reached prefix. -/
theorem matrixHistoryMass_nonneg (z : Draw t) (π : Path t) (m : ℕ)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hρ : ρ.PosSemidef) :
    0 ≤ matrixHistoryMass t z π m ρ := by
  let K := prefixMatrix t z π m
  have hp := hρ.mul_mul_conjTranspose_same K
  exact Complex.nonneg_iff.mp hp.trace_nonneg |>.1

private theorem finite_discrepancy_with_tail {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (h : ∑ i, p i = ∑ i, q i)
    (good : I → Prop) [DecidablePred good] :
    (∑ i, |p i - q i|) ≤ 2 * (∑ i, if good i then |p i - q i| else 0) +
      2 * ∑ i, if good i then 0 else q i := by
  let G := Finset.univ.filter good
  let B := Finset.univ.filter fun i => ¬ good i
  have hsplit (f : I → ℝ) : (∑ i ∈ G, f i) + (∑ i ∈ B, f i) = ∑ i, f i :=
    Finset.sum_filter_add_sum_filter_not (s := Finset.univ) good _
  have hdev : (∑ i ∈ G, (q i - p i)) ≤ ∑ i ∈ G, |p i - q i| := by
    exact Finset.sum_le_sum fun i _ => by rw [← abs_sub_comm]; exact le_abs_self _
  rw [Finset.sum_sub_distrib] at hdev
  have hbelow : (∑ i ∈ B, p i) - ∑ i ∈ B, q i ≤ ∑ i ∈ G, |p i - q i| := by
    linarith [hsplit p, hsplit q]
  have habs : (∑ i ∈ B, |p i - q i|) ≤ (∑ i ∈ B, p i) + ∑ i ∈ B, q i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hp i), abs_of_nonneg (hq i)])
  have hgood : (∑ i, if good i then |p i - q i| else 0) = ∑ i ∈ G, |p i - q i| :=
    (Finset.sum_filter ..).symm
  have hbad : (∑ i, if good i then 0 else q i) = ∑ i ∈ B, q i := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases hg : good i <;> simp [hg]
  rw [hgood, hbad, ← hsplit (fun i => |p i - q i|)]
  linarith

/-- The same comparison controls the whole law when the classical probability
below the floor is small. The bound counts both laws' omitted tails. -/
theorem matrixHistoryDiscrepancy_full_le (hR : 0 < R) (z : Draw t)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) {m : ℕ} (hm : m ≤ t.slots*t.rounds) (floor : ℕ) :
    matrixHistoryDiscrepancy t z ρ m 0 ≤ 2 * matrixHistoryDiscrepancy t z ρ m floor +
      2 * ((∑ π : Path t, if floor ≤ prior t π m then 0 else pathLaw t π m) /
        continuationCount t m) := by
  simp only [matrixHistoryDiscrepancy, Nat.zero_le, ite_true]
  simp only [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold continuationCount; positivity)
  exact finite_discrepancy_with_tail (fun π => matrixHistoryMass t z π m ρ)
    (fun π => pathLaw t π m) (fun π => matrixHistoryMass_nonneg t z π m ρ hρ)
    (fun π => pathLaw_nonneg t hR π m)
    ((matrixHistoryMass_sum t hR z ρ ht hm).trans (pathLaw_sum t hR hm).symm)
    (fun π => floor ≤ prior t π m)

/-- The design failure bound for a mixed input at a specified prefix. -/
theorem matrixHistoryDiscrepancy_failure (hR : 0 < R)
    (ρ : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) {m : ℕ} (hm : m ≤ t.slots*t.rounds) (floor : ℕ)
    {η : ℝ} (hη : 0 < η) :
    probabilityOf (fun z => η ≤ matrixHistoryDiscrepancy t z ρ m floor) ≤
      ((m : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ))) / η ^ 2 := by
  have h0 (z : Draw t) : 0 ≤ matrixHistoryDiscrepancy t z ρ m floor := by
    unfold matrixHistoryDiscrepancy
    refine div_nonneg (Finset.sum_nonneg fun π _ => ?_) (by unfold continuationCount; positivity)
    split_ifs
    · exact abs_nonneg _
    · rfl
  have h := probabilityOf_abs_markov (fun z => matrixHistoryDiscrepancy t z ρ m floor) hη
  simp only [abs_of_nonneg (h0 _)] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg η))
  rw [← realAverage_formula, ← finiteRms_sq]
  have hr (f : Draw t → ℝ) : 0 ≤ finiteRms f :=
    div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
  refine (pow_le_pow_left₀ (hr _) (matrixHistoryDiscrepancy_rms t hR ρ hρ ht hm floor) _).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]

/-- A common good setting event for all cuts through a chosen depth and
every member of a prescribed finite family of mixed states. -/
theorem matrixHistoryDiscrepancy_simultaneous (hR : 0 < R) {I : Type} [Fintype I]
    (ρ : I → Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef) (ht : ∀ i, (ρ i).trace = 1)
    {n : ℕ} (hn : n ≤ t.slots * t.rounds) (floor : ℕ) {η : ℝ} (hη : 0 < η) :
    1 - (Fintype.card I : ℝ) * (n+1) *
      ((n : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) / η ^ 2) ≤
        probabilityOf (fun z => ∀ i : I, ∀ m : Fin (n+1),
          matrixHistoryDiscrepancy t z (ρ i) m.val floor < η) := by
  let : NeZero t.modulus := ⟨(Nat.zero_lt_of_lt t.layers.choose_spec.2.1).ne'⟩
  let K := (n : ℝ) ^ 2 * (2 * (s₀ + 1) / (D d R floor : ℝ)) / η ^ 2
  let good (p : I × Fin (n+1)) (z : Draw t) := matrixHistoryDiscrepancy t z (ρ p.1) p.2.val floor < η
  have h (p : I × Fin (n+1)) : probabilityOf (fun z => ¬ good p z) ≤ K := by
    have hp : p.2.val ≤ n := Nat.le_of_lt_succ p.2.isLt
    simpa only [good, not_lt] using
      (matrixHistoryDiscrepancy_failure t hR (ρ p.1) (hρ p.1) (ht p.1) (hp.trans hn) floor hη).trans
        (by dsimp [K]; gcongr)
  have he := probabilityOf_forall_fintype_lower (Ω := Draw t) (ι := I × Fin (n+1))
    good (fun _ => K) h (ε := (Fintype.card I : ℝ) * (n+1) * K)
    (by simp [Fintype.card_prod, Nat.cast_mul])
  simpa only [good, Prod.forall, K] using he

/-- The complete prefix instrument contracts the sum of branch trace norms
for arbitrary complex matrix inputs on the actual starting level. -/
theorem prefixKraus_traceNorm_sum_le (hR : 0 < R) (z : Draw t)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds)
    (X : Matrix (Fin (D d R s₀)) (Fin (D d R s₀)) ℂ) :
    (∑ π : Path t, matrixTraceNorm (prefixKraus t z π m * X * (prefixKraus t z π m)ᴴ)) ≤
      matrixTraceNorm X := by
  apply matrixInstrument_traceNorm_sum_le
  rw [prefixKraus_complete t hR z hm, sub_self]
  exact Matrix.PosSemidef.zero

open scoped Kronecker in
/-- The same prefix instrument acts as the identity on any finite reference
space, with the same trace-norm budget. -/
theorem prefixKraus_traceNorm_sum_le_idle (hR : 0 < R) (z : Draw t)
    {m : ℕ} (hm : m ≤ t.slots*t.rounds) {β : Type*} [Fintype β] [DecidableEq β]
    (X : Matrix (Fin (D d R s₀) × β) (Fin (D d R s₀) × β) ℂ) :
    (∑ π : Path t, matrixTraceNorm ((prefixKraus t z π m ⊗ₖ (1 : Matrix β β ℂ)) * X *
      (prefixKraus t z π m ⊗ₖ (1 : Matrix β β ℂ))ᴴ)) ≤ matrixTraceNorm X := by
  apply matrixInstrument_traceNorm_sum_le_idle
  rw [prefixKraus_complete t hR z hm, sub_self]
  exact Matrix.PosSemidef.zero

end QG.Scalar.Records
