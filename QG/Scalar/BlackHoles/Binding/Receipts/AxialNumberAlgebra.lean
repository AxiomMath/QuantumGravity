import QG.Scalar.BlackHoles.Binding.Receipts.AxialNumberSplit
import QG.Scalar.BlackHoles.Binding.Receipts.AxialTerminalFrame
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Spectral.Compact

/-! The local Weyl algebra of the five-mode number split in Volume IV. -/

noncomputable section

open Filter QG.ScalarModel QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.NumberRails QG.Scalar.Fields QG.Approximation
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.AxialNumberAlgebra

variable {c : Constants} {x : Realized c} {w : Field x}
variable (T : OscFrame w (Fin 5))

/-- Bounded operators commuting with a physical line preserve its maximal Stone graph. -/
private theorem graph_commutes {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone A U) {B : Op H} (hB : ∀ t, Commute B (unitaryOp (U t)))
    {v y : H.E} (hy : Graph A.operator v y) :
    Graph A.operator (B v) (B y) := by
  apply (hU.2 _ _).mp
  have h := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hU.2 _ _).mpr hy)
  have hc (t : ℝ) : B (U t v) = U t (B v) := DFunLike.congr_fun (hB t).eq v
  change HasDerivAt (fun t => B (U t v)) (B (Complex.I • y)) 0 at h
  simpa only [hc, map_smul] using h

/-- Matrix entries in the full five-mode frame with its original multiplicity. -/
def matrixEntry (B : Op x.H) (n m : Fin 5 → ℕ) (u v : T.rem.E) :=
  ⟪T.V n u, B (T.V m v)⟫_ℂ

private theorem matrix_ladders (B : Op x.H) (i : Fin 5)
    (hq : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i))))
    (hp : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))
    (n m : Fin 5 → ℕ) (u v : T.rem.E) :
    (↑(Real.sqrt ((n i : ℝ) + 1)) * matrixEntry T B (changeNumber n i (n i + 1)) m u v =
      ↑(Real.sqrt (m i)) * matrixEntry T B n (changeNumber m i (m i - 1)) u v) ∧
    (↑(Real.sqrt (n i)) * matrixEntry T B (changeNumber n i (n i - 1)) m u v =
      ↑(Real.sqrt ((m i : ℝ) + 1)) * matrixEntry T B n (changeNumber m i (m i + 1)) u v) := by
  obtain ⟨hqn, hpn⟩ := T.numbers i n u
  obtain ⟨hqm, hpm⟩ := T.numbers i m v
  have eqQ := QG.Spectral.symmetricPair (realSymmetric (w.Φ (T.q i)) measurable_id)
    hqn (graph_commutes (w.physical _ (T.skew.1 i).1) hq hqm)
  have eqP := QG.Spectral.symmetricPair (realSymmetric (w.Φ (T.p i)) measurable_id)
    hpn (graph_commutes (w.physical _ (T.skew.1 i).2) hp hpm)
  simp only [← Complex.coe_smul, map_smul, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_add_right, Complex.conj_ofReal] at eqQ
  simp only [← Complex.coe_smul, map_smul, map_sub, inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, Complex.conj_ofReal, map_div₀, Complex.conj_I] at eqP
  let a := ((Real.sqrt 2 : ℝ) : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hQ := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))))) eqQ
  change (-Complex.I / a) * (_ - _) = (Complex.I / a) * (_ - _) at eqP
  rw [neg_div, neg_mul] at eqP
  have hP := mul_left_cancel₀ (div_ne_zero Complex.I_ne_zero ha)
    (by simpa only [mul_neg] using eqP : (Complex.I / a) * -(_ - _) = (Complex.I / a) * (_ - _))
  dsimp only [matrixEntry]
  constructor
  · linear_combination (hQ - hP) / 2
  · linear_combination (hQ + hP) / 2

@[simp] private theorem changeNumber_same (n : Fin 5 → ℕ) (i : Fin 5) (k : ℕ) :
    changeNumber n i k i = k :=
  @Function.update_self (Fin 5) (fun _ => ℕ) (Classical.decEq _) i k n

private theorem changeNumber_other (n : Fin 5 → ℕ) {i j : Fin 5} (k : ℕ) (h : j ≠ i) :
    changeNumber n i k j = n j :=
  @Function.update_of_ne (Fin 5) (fun _ => ℕ) (Classical.decEq _) j i h k n

@[simp] private theorem changeNumber_id (n : Fin 5 → ℕ) (i : Fin 5) :
    changeNumber n i (n i) = n :=
  @Function.update_eq_self _ _ (Classical.decEq _) i n

@[simp] private theorem changeNumber_twice (n : Fin 5 → ℕ) (i : Fin 5) (k l : ℕ) :
    changeNumber (changeNumber n i k) i l = changeNumber n i l := by
  let _ : DecidableEq (Fin 5) := Classical.decEq _
  exact Function.update_idem ..

private theorem matrix_axis (B : Op x.H) (i : Fin 5)
    (hq : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i))))
    (hp : ∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))
    (n m : Fin 5 → ℕ) (u v : T.rem.E) :
    matrixEntry T B n m u v = if n i = m i then
      matrixEntry T B (changeNumber n i 0) (changeNumber m i 0) u v else 0 := by
  let F (k l : ℕ) := matrixEntry T B (changeNumber n i k) (changeNumber m i l) u v
  have hstep (k l : ℕ) :
      (↑(Real.sqrt ((k : ℝ) + 1)) : ℂ) * F (k + 1) l =
      ↑(Real.sqrt (l : ℝ)) * F k (l - 1) := by
    simpa only [F, changeNumber_same, changeNumber_twice] using
      (matrix_ladders T B i hq hp (changeNumber n i k) (changeNumber m i l) u v).1
  have hzero (l : ℕ) : F 0 (l + 1) = 0 := by
    have h := (matrix_ladders T B i hq hp (changeNumber n i 0) (changeNumber m i l) u v).2
    simp only [changeNumber_same, changeNumber_twice, Nat.cast_zero, Real.sqrt_zero,
      Complex.ofReal_zero, zero_mul] at h
    change 0 = ↑(Real.sqrt ((l : ℝ) + 1)) * F 0 (l + 1) at h
    have hz : (↑(Real.sqrt ((l : ℝ) + 1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
    exact (mul_eq_zero.mp h.symm).resolve_left hz
  have hF (k l : ℕ) : F k l = if k = l then F 0 0 else 0 := by
    induction k generalizing l with
    | zero =>
      cases l with
      | zero => simp
      | succ l => simpa using hzero l
    | succ k ih =>
      have hz : (↑(Real.sqrt ((k : ℝ) + 1)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
      cases l with
      | zero =>
        have h := hstep k 0
        simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul] at h
        simp only [Nat.succ_ne_zero, ite_false]
        exact (mul_eq_zero.mp h).resolve_left hz
      | succ l =>
        change F (k + 1) (l + 1) = if k + 1 = l + 1 then F 0 0 else 0
        have h := hstep k (l + 1)
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
        by_cases he : k = l
        · subst l
          simpa only [ih k, ite_true] using mul_left_cancel₀ hz h
        · rw [ih l, ite_eq_right he, mul_zero] at h
          rw [ite_eq_right (Nat.succ_inj.not.mpr he)]
          exact (mul_eq_zero.mp h).resolve_left hz
  simpa only [F, changeNumber_id] using hF (n i) (m i)

private def clear (I : Finset (Fin 5)) (n : Fin 5 → ℕ) : Fin 5 → ℕ :=
  fun i => if i ∈ I then 0 else n i

private theorem clear_insert {I : Finset (Fin 5)} (i : Fin 5) (n : Fin 5 → ℕ) :
    clear I (changeNumber n i 0) = clear (insert i I) n := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [clear]
  · simp [clear, hji, changeNumber_other _ 0 hji]

private theorem matrix_clear (B : Op x.H) (I : Finset (Fin 5))
    (hc : ∀ i ∈ I, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i)))))
    (n m : Fin 5 → ℕ) (u v : T.rem.E) :
    matrixEntry T B n m u v =
      if ∀ i ∈ I, n i = m i then matrixEntry T B (clear I n) (clear I m) u v else 0 := by
  induction I using Finset.induction_on generalizing n m with
  | empty =>
    have h (a : Fin 5 → ℕ) : clear ∅ a = a := by funext j; simp [clear]
    simp [h]
  | @insert i I hi ih =>
    have hsmall := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have haxis := hc i (Finset.mem_insert_self i I)
    rw [matrix_axis T B i haxis.1 haxis.2 n m u v]
    by_cases he : n i = m i
    · rw [ite_eq_left he, ih hsmall, clear_insert, clear_insert]
      have heq :
          (∀ j ∈ I, changeNumber n i 0 j = changeNumber m i 0 j) ↔
          ∀ j ∈ insert i I, n j = m j := by
        simp only [Finset.mem_insert, forall_eq_or_imp, he, true_and]
        exact forall₂_congr fun j hj => by
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [changeNumber_other _ 0 hji, changeNumber_other _ 0 hji]
      exact if_congr heq rfl rfl
    · rw [ite_eq_right he, ite_eq_right (fun h => he (h i (Finset.mem_insert_self i I)))]

/-- Physical Weyl operators supported on one mode in the designated index set. -/
def generators (I : Set (Fin 5)) : Algebra x.H :=
  {B | ∃ i ∈ I, ∃ a b : ℝ, B = unitaryOp (w.W (a • T.q i + b • T.p i))}

private theorem line_commutes {I : Set (Fin 5)} (B : Op x.H)
    (hB : B ∈ commutant (generators T I)) (i : Fin 5) (hi : i ∈ I) :
    (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
      (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i)))) := by
  exact ⟨fun t => hB _ ⟨i, hi, t, 0, by rw [zero_smul, add_zero]⟩,
    fun t => hB _ ⟨i, hi, 0, t, by rw [zero_smul, zero_add]⟩⟩

private theorem columnTotal : Total (fun p : (Fin 5 → ℕ) × T.rem.E => T.V p.1 p.2) := by
  apply (totalSpan _).mpr
  apply T.total.mono
  apply Submodule.span_mono
  intro z hz
  obtain ⟨n, v, rfl⟩ := Set.mem_iUnion.mp hz
  exact ⟨(n, v), rfl⟩

private theorem basis_inner (p q : Pattern) :
    ⟪basis p, basis q⟫_ℂ = if p = q then 1 else 0 := by
  rw [basis, basis, lp.inner_single_left, lp.single_apply]
  by_cases h : p = q
  · subst q
    simp
  · simp [h]

variable (rails : Fin 2 ↪ Fin 5)

private def railSet : Finset (Fin 5) := Finset.univ.filter (· ∈ Set.range rails)

@[simp] private theorem mem_railSet (i : Fin 5) :
    i ∈ railSet rails ↔ i ∈ Set.range rails := by simp [railSet]

private theorem rail_equal (n m : Fin 5 → ℕ) :
    (∀ i ∈ railSet rails, n i = m i) ↔ n ∘ rails = m ∘ rails := by
  constructor
  · intro h
    funext j
    exact h (rails j) ((mem_railSet rails _).mpr ⟨j, rfl⟩)
  · intro h i hi
    obtain ⟨j, rfl⟩ := (mem_railSet rails i).mp hi
    exact congrFun h j

private abbrev J := AxialNumberSplit.split T rails

private theorem clear_rail_column (n : Fin 5 → ℕ) (v : T.rem.E) :
    T.V (clear (railSet rails) n) v =
      (J T rails).pair (basis 0) (AxialNumberSplit.rest T rails (fun j => n j.val) v) := by
  rw [← AxialNumberSplit.columns T rails]
  have ha : clear (railSet rails) n ∘ rails = 0 := by
    funext j
    have hj : (rails j : Fin 5) ∈ Set.range rails := ⟨j, rfl⟩
    simp [clear, hj]
  have hb : (fun j : Others rails => clear (railSet rails) n j.val) =
      (fun j : Others rails => n j.val) := by
    funext j
    simp [clear, j.property]
  rw [ha, hb]

/-- Commuting with the physical rail Weyls forces an operator to act entirely
on the spectator occupations and the original frame multiplicity. -/
theorem right_of_rail_commutes (B : Op x.H)
    (hB : B ∈ commutant (generators T (Set.range rails))) :
    B ∈ Set.range (J T rails).right.pull := by
  let P := pairWith (swapLegs (J T rails)) (basis 0)
  refine ⟨sandwich P B, ?_⟩
  apply onTotal (columnTotal T)
  rintro ⟨m, v⟩
  apply eqByTotal (columnTotal T)
  rintro ⟨n, u⟩
  change ⟪T.V n u, (J T rails).right.pull (sandwich P B) (T.V m v)⟫_ℂ =
    matrixEntry T B n m u v
  rw [matrix_clear T B (railSet rails)
    (fun i hi => line_commutes T B hB i ((mem_railSet rails i).mp hi)) n m u v]
  simp only [rail_equal]
  conv_lhs =>
    rw [← AxialNumberSplit.columns T rails n u, ← AxialNumberSplit.columns T rails m v,
      (J T rails).second, (J T rails).inner, basis_inner, sandwichEntry]
  by_cases h : n ∘ rails = m ∘ rails
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
    rw [matrixEntry, clear_rail_column, clear_rail_column]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- The left pull of the exact number split belongs to the physical rail algebra. -/
theorem left_subset_axes :
    Set.range (J T rails).left.pull ⊆ T.axes (Set.range rails) := by
  rintro _ ⟨X, rfl⟩ B hB
  have hb : B ∈ commutant (generators T (Set.range rails)) :=
    fun A hA => hB A (Or.inl hA)
  obtain ⟨Y, rfl⟩ := right_of_rail_commutes T rails B hb
  exact split_commute (J T rails) X Y

private theorem rem_unit : ∃ v : T.rem.E, ‖v‖ = 1 := by
  have hne : ∃ v : T.rem.E, v ≠ 0 := by
    by_contra! hz
    have he : x.o = 0 := by
      apply eqByTotal (columnTotal T)
      rintro ⟨n, v⟩
      simp [hz v]
    have hn := QG.Cutoffs.vacuumNorm x.D
    change ‖x.o‖ = 1 at hn
    simp [he] at hn
  obtain ⟨v, hv⟩ := hne
  exact ⟨(‖v‖⁻¹ : ℝ) • v, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

/-- It suffices to identify the local Weyl generators as operators on the
left number factor. The bicommutant equality then follows. -/
theorem algebra_of_generators
    (h : generators T (Set.range rails) ⊆ Set.range (J T rails).left.pull) :
    Set.range (J T rails).left.pull = T.axes (Set.range rails) := by
  apply Set.Subset.antisymm (left_subset_axes T rails)
  intro B hB
  obtain ⟨v, hv⟩ := rem_unit T
  let r := AxialNumberSplit.rest T rails 0 v
  have hr : ‖r‖ = 1 := ((AxialNumberSplit.rest T rails 0).norm_map v).trans hv
  have hc (Y : Op (AxialNumberSplit.remainder T rails)) :
      Commute B ((J T rails).right.pull Y) := by
    apply hB
    rintro Z (hZ | ⟨W, hW, rfl⟩)
    · obtain ⟨X, rfl⟩ := h hZ
      exact (split_commute (J T rails) X Y).symm
    · obtain ⟨X, rfl⟩ := h hW
      dsimp only
      rw [← pullAdjoint]
      exact (split_commute (J T rails) X.adjoint Y).symm
  exact ⟨_, left_of_commute (J T rails) r hr B hc⟩

private def spectatorSet : Finset (Fin 5) := Finset.univ.filter (· ∉ Set.range rails)

@[simp] private theorem mem_spectatorSet (i : Fin 5) :
    i ∈ spectatorSet rails ↔ i ∉ Set.range rails := by simp [spectatorSet]

private theorem spectator_equal (n m : Fin 5 → ℕ) :
    (∀ i ∈ spectatorSet rails, n i = m i) ↔
      (fun i : Others rails => n i.val) = (fun i : Others rails => m i.val) := by
  constructor
  · intro h
    funext j
    exact h j.val ((mem_spectatorSet rails j.val).mpr j.property)
  · intro h i hi
    exact congrFun h (⟨i, (mem_spectatorSet rails i).mp hi⟩ : Others rails)

private theorem clear_spectator_column (n : Fin 5 → ℕ) (v : T.rem.E) :
    T.V (clear (spectatorSet rails) n) v =
      (J T rails).pair (basis (n ∘ rails)) (AxialNumberSplit.rest T rails 0 v) := by
  rw [← AxialNumberSplit.columns T rails]
  have ha : clear (spectatorSet rails) n ∘ rails = n ∘ rails := by
    funext j
    have hj : (rails j : Fin 5) ∈ Set.range rails := ⟨j, rfl⟩
    simp [clear, hj]
  have hb : (fun j : Others rails => clear (spectatorSet rails) n j.val) = 0 := by
    funext j
    simp [clear, j.property]
  rw [ha, hb]

private theorem rest_inner (p q : AxialNumberSplit.Spectator rails) (u v : T.rem.E) :
    ⟪AxialNumberSplit.rest T rails p u, AxialNumberSplit.rest T rails q v⟫_ℂ =
      if p = q then ⟪u, v⟫_ℂ else 0 := by
  rw [AxialNumberSplit.rest_apply, AxialNumberSplit.rest_apply, lp.inner_single_left, lp.single_apply]
  by_cases h : p = q
  · subst q
    simp
  · simp [h]

/-- Scalar action on the frame multiplicity, together with commutation with
the spectator Weyls, identifies an operator as a left pull. -/
theorem left_of_spectator_commutes (B : Op x.H)
    (hB : B ∈ commutant (generators T (Set.range rails)ᶜ))
    (hscalar : ∃ f : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℂ, ∀ n m (u v : T.rem.E),
      matrixEntry T B n m u v = f n m * ⟪u, v⟫_ℂ) :
    B ∈ Set.range (J T rails).left.pull := by
  obtain ⟨f, hf⟩ := hscalar
  obtain ⟨z, hz⟩ := rem_unit T
  have hz' : ⟪z, z⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, hz]
  let P := pairWith (J T rails) (AxialNumberSplit.rest T rails 0 z)
  refine ⟨sandwich P B, ?_⟩
  apply onTotal (columnTotal T)
  rintro ⟨m, v⟩
  apply eqByTotal (columnTotal T)
  rintro ⟨n, u⟩
  change ⟪T.V n u, (J T rails).left.pull (sandwich P B) (T.V m v)⟫_ℂ =
    matrixEntry T B n m u v
  rw [matrix_clear T B (spectatorSet rails)
    (fun i hi => line_commutes T B hB i ((mem_spectatorSet rails i).mp hi)) n m u v]
  simp only [spectator_equal]
  conv_lhs =>
    rw [← AxialNumberSplit.columns T rails n u, ← AxialNumberSplit.columns T rails m v,
      (J T rails).first, (J T rails).inner, rest_inner, sandwichEntry]
  by_cases h : (fun j : Others rails => n j.val) = (fun j : Others rails => m j.val)
  · rw [ite_eq_left h, ite_eq_left h]
    have he (a : Fin 5 → ℕ) : P (basis (a ∘ rails)) = T.V (clear (spectatorSet rails) a) z :=
      (clear_spectator_column T rails a z).symm
    rw [he, he]
    change matrixEntry T B (clear (spectatorSet rails) n) (clear (spectatorSet rails) m) z z *
      ⟪u, v⟫_ℂ = _
    rw [hf, hf, hz', mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

private def modePoint (i : Fin 5) (a b : ℝ) : PhaseSpace 5 :=
  WithLp.toLp 2 (EuclideanSpace.single i a, EuclideanSpace.single i b)

private theorem modePoint_amp (q p : Fin 5 → Amp) (i : Fin 5) (a b : ℝ) :
    planeAmp q p (modePoint i a b) = a • q i + b • p i := by
  classical
  simp [modePoint, planeAmp, ite_smul, Finset.sum_add_distrib]

private theorem modePoint_skew {i j : Fin 5} (hij : i ≠ j) (a b d e : ℝ) :
    ⟪quarter (modePoint i a b), modePoint j d e⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪-EuclideanSpace.single i b, EuclideanSpace.single j d⟫_ℝ +
    ⟪EuclideanSpace.single i a, EuclideanSpace.single j e⟫_ℝ = 0
  simp [inner_neg_left, EuclideanSpace.inner_single_left, hij]

section Boundary

open QG.Boson QG.Oscillator

variable (shear : Shear c) (S : Sectors x.H) (b : WhiteBasis)
  (hx : x.θ.boundary = shear.boundary S b)
  {q p : Fin 5 → Amp} (h : Shift q p)

include hx h in
private theorem weyl_cross {i j : Fin 5} (hij : i ≠ j) (a b' d e : ℝ) :
    Commute (unitaryOp (w.W (a • q i + b' • p i)))
      (unitaryOp (w.W (d • q j + e • p j))) := by
  let A := physicalPlane shear S b hx w h
  let z := modePoint i a b'
  let y := modePoint j d e
  rw [← modePoint_amp q p i a b', ← modePoint_amp q p j d e]
  apply ContinuousLinearMap.ext
  intro v
  change A.W z (A.W y v) = A.W y (A.W z v)
  rw [A.mul, A.mul, modePoint_skew hij, modePoint_skew hij.symm, add_comm z y]

variable (B : Resolution 5 0)

private abbrev oscCarrier := oscillatorSpace 5

private def oscIdentity : oscCarrier.E ≃ₗᵢ[ℂ] Osc (5 + 0) :=
  LinearIsometryEquiv.refl ℂ _

/-- The canonical columns of the actual finite physical plane, with their
simultaneous oscillator generator identities. -/
abbrev planeFrame : OscFrame w (Fin 5) where
  toColumns := (physicalPlane shear S b hx w h).columns (K := oscCarrier) B oscIdentity
    (hermiteKet_total one_pos B oscIdentity)
  q := q
  p := p
  skew := h
  numbers i := by
    let A := physicalPlane shear S b hx w h
    apply A.ladder (K := oscCarrier) B oscIdentity i
    · simpa only [PlaneAction.point_q_axis, A, physicalPlane, planeAmp_q_axis] using
        w.physical (q i) (h.1 i).1
    · simpa only [PlaneAction.point_p_axis, A, physicalPlane, planeAmp_p_axis] using
        w.physical (p i) (h.1 i).2

private theorem coordinateScalar {H K : Hilbert} (A : PlaneAction H (5 + 0))
    (B : Resolution 5 0) (U : K.E ≃ₗᵢ[ℂ] Osc (5 + 0))
    (ht : Total (QG.Approximation.ket one_pos B U)) (a : PhaseSpace 5) :
    ∃ f : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℂ, ∀ n m (u v : A.spectator.E),
      ⟪(A.columns B U ht).V n u, A.W a ((A.columns B U ht).V m v)⟫_ℂ =
        f n m * ⟪u, v⟫_ℂ := by
  obtain ⟨z, rfl⟩ := PlaneAction.point_onto B a
  let e := occupationBasis one_pos U
  let D := disp one_pos B U z
  refine ⟨fun n m => ⟪e n, D (e m)⟫_ℂ, ?_⟩
  intro n m u v
  rw [A.column_apply B U ht n u, A.column_apply B U ht m v]
  have he := A.intertwine B U ht v z (e m)
  change ⟪A.copy B U u (e n), A.W (PlaneAction.point B z) (A.copy B U v (e m))⟫_ℂ = _
  rw [← he]
  exact A.copy_inner B U ht u v (e n) (D (e m))

private theorem plane_scalar (a : PhaseSpace 5) :
    ∃ f : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℂ, ∀ n m
      (u v : (planeFrame (w := w) shear S b hx h B).rem.E),
      matrixEntry (planeFrame (w := w) shear S b hx h B) (unitaryOp (w.W (planeAmp q p a))) n m u v =
        f n m * ⟪u, v⟫_ℂ := by
  let A := physicalPlane shear S b hx w h
  obtain ⟨f, hf⟩ := coordinateScalar A B oscIdentity (hermiteKet_total one_pos B oscIdentity) a
  exact ⟨f, fun n m u v => hf n m u v⟩

/-- The rail Weyl algebra on the installed finite plane is exactly the left
pull of the number tensor split with the three spectator occupations. -/
theorem planeFrame_algebra :
    Set.range (AxialNumberSplit.split (planeFrame (w := w) shear S b hx h B) rails).left.pull =
      (planeFrame (w := w) shear S b hx h B).axes (Set.range rails) := by
  apply algebra_of_generators
  rintro _ ⟨i, hi, a, b', rfl⟩
  apply left_of_spectator_commutes
  · rintro _ ⟨j, hj, d, e, rfl⟩
    have hij : i ≠ j := by
      intro he
      subst j
      exact hj hi
    exact weyl_cross (w := w) shear S b hx h hij a b' d e
  · change ∃ f : (Fin 5 → ℕ) → (Fin 5 → ℕ) → ℂ, ∀ n m
      (u v : (planeFrame (w := w) shear S b hx h B).rem.E),
      matrixEntry (planeFrame (w := w) shear S b hx h B)
        (unitaryOp (w.W (a • q i + b' • p i))) n m u v = f n m * ⟪u, v⟫_ℂ
    simpa only [modePoint_amp] using plane_scalar (w := w) shear S b hx h B (modePoint i a b')

/-- Install the exact number split and readout on the physical finite plane. -/
def planePhysical : Physical (planeFrame (w := w) shear S b hx h B) rails :=
  AxialNumberSplit.physical _ rails (planeFrame_algebra (w := w) rails shear S b hx h B)

include hx h in
/-- Produce the physical two-rail number split from the installed finite
plane, with the specified quadratures and their complete number columns. -/
theorem exists_physical :
    ∃ T : OscFrame w (Fin 5), T.q = q ∧ T.p = p ∧ Nonempty (Physical T rails) := by
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm 5 0
  let T := planeFrame (w := w) shear S b hx h B
  exact ⟨T, rfl, rfl, ⟨planePhysical (w := w) rails shear S b hx h B⟩⟩

end Boundary

section Terminal

open QG.Boson QG.ScalarModel.BH QG.ScalarModel.Null

variable {f : Factors x} {J₀ : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J₀ F}
  {L : QG.Canonical.BH.Strip B} {i : Bool} {R κ : ℝ}

/-- The positive-radius odd terminal axes admit the exact physical number
split and its normal two-rail readout on the installed boundary. -/
theorem exists_terminal_physical (shear : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = shear.boundary S b) (hR : 0 < R)
    (h : canonical (QG.Canonical.BH.oddAxes L i true κ)) :
    ∃ T : OscFrame w (Fin 5), Nonempty (Physical T rails) ∧
      ∀ j, T.q j = dilate (length c R) (QG.Canonical.BH.oddAxes L i true κ j false) ∧
        T.p j = dilate (length c R) (QG.Canonical.BH.oddAxes L i true κ j true) := by
  have hd : 0 < length c R :=
    mul_pos hR (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  obtain ⟨T, hq, hp, hT⟩ := exists_physical (w := w) rails shear S b hx
    (AxialTerminalFrame.canonical_dilate h hd)
  exact ⟨T, hT, fun j => ⟨congrFun hq j, congrFun hp j⟩⟩

end Terminal
end QG.Scalar.Binding.AxialNumberAlgebra
