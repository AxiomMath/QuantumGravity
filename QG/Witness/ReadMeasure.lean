import QG.Witness.Idle

/-! Weak measurability and countable additivity on normal states.
Extend from diagonals to arbitrary bounded matrix elements. -/

noncomputable section
open Filter MeasureTheory NormedSpace
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition

variable {F H K : Hilbert} {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y]

theorem readMassBound (M : Operation H K) (ρ : Density H.E) (T : Op K) :
    ‖ρ.read (M.pull T)‖ ≤ ‖T‖ * M.probability ρ := by
  obtain ⟨v,hs,_,he⟩ := operationMass M ρ
  rw [he]
  exact (Summable.of_norm_bounded (hs.summable.mul_left ‖T‖) (fun n =>
    diagonalBound (T := T) le_rfl (v n))).hasSum.norm_le_of_bounded
    (hs.mul_left _) (fun n => diagonalBound (T := T) le_rfl (v n))

/-- A bounded change of input preserves positive normal readings,
with an arbitrary change of mass. Include the zero space. -/
theorem changeInput (ρ : Density F.E) (V : Between F H) :
    (∀ T : Op H, ρ.read (sandwich V T) = 0) ∨
      ∃ (c : ℂ) (τ : Density H.E), ∀ T, ρ.read (sandwich V T) = c * τ.read T := by
  let v := V ∘ ρ.vec
  have hs : Summable (fun n => ‖v n‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (ρ.trace_one.summable.mul_left (‖V‖ ^ 2))
    intro n
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (V.le_opNorm _) _
  by_cases h : ∀ n, v n = 0
  · left
    intro T
    rw [← (sandwichSum ρ V T).tsum_eq]
    simp only [show ∀ n, V (ρ.vec n) = 0 from h, inner_zero_left, tsum_zero]
  right
  push Not at h
  obtain ⟨n,hn⟩ := h
  let m := ∑' i, ‖v i‖ ^ 2
  have hm : 0 < m := lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
    (hs.le_tsum n (fun _ _ => sq_nonneg _))
  let a := (Real.sqrt m)⁻¹
  have ha : a ^ 2 * m = 1 := by
    unfold a
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  let τ : Density H.E := {
    vec i := (a : ℂ) • v i
    trace_one := by
      have h' := hs.hasSum.mul_left (a ^ 2)
      rw [ha] at h'
      simpa only [normScaled] using h' }
  refine ⟨m, τ, fun T => ?_⟩
  rw [← (sandwichSum ρ V T).tsum_eq]
  change _ = (m : ℂ) * ∑' i, ⟪(a : ℂ) • v i,T ((a : ℂ) • v i)⟫_ℂ
  simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, tsum_mul_left,
    ← mul_assoc, ← sq, ← Complex.ofReal_pow]
  rw [← Complex.ofReal_mul, mul_comm m, ha, Complex.ofReal_one, one_mul]
  rfl

omit [StandardBorelSpace S] in
theorem entryOfRead {A : S → Op H} (hr : ∀ ρ : Density H.E, Measurable fun s => ρ.read (A s))
    (x y : H.E) : Measurable fun s => ⟪x,A s y⟫_ℂ := by
  have hm (v : H.E) : Measurable fun s => ⟪v,A s v⟫_ℂ := by
    by_cases h : v = 0
    · simp [h,measurable_const]
    simp_rw [normalizedEntry v h]
    exact measurable_const.mul (hr _)
  have he (s) : ⟪x,A s y⟫_ℂ = _ := polarPair x y (A s x) (A s y)
  simp only [← map_add, ← map_sub, ← map_smul] at he
  simp_rw [he]
  exact ((hm _ |>.sub (hm _)).sub (measurable_const.mul ((hm _).sub (hm _)))).div_const _

variable (I : Instrument H K S Y)

theorem eventEntryMeasurable (D : Set Y) (hd : MeasurableSet D) (T : Op K) (x y : H.E) :
    Measurable fun s => ⟪x,(I.event s D).pull T y⟫_ℂ :=
  entryOfRead (fun ρ => I.settings D hd ρ T) x y

theorem eventPairSum (s : S) (D : ℕ → Set Y) (hd : ∀ i, MeasurableSet (D i))
    (h : Pairwise (fun i j => Disjoint (D i) (D j))) (T : Op K)
    (ρ : Density F.E) (V W : Between F H) :
    HasSum (fun i => ρ.read (V.adjoint.comp (((I.event s (D i)).pull T).comp W)))
      (ρ.read (V.adjoint.comp (((I.event s (⋃ i, D i)).pull T).comp W))) := by
  let A := fun (D : Set Y) => (I.event s D).pull T
  have hs (U : Between F H) :
      HasSum (fun i => ρ.read (sandwich U (A (D i))))
        (ρ.read (sandwich U (A (⋃ i, D i)))) := by
    rcases changeInput ρ U with hz | ⟨c,τ,he⟩
    · simp only [hz]
      exact hasSum_zero
    simp_rw [he]
    exact (I.countable s D hd h τ T).mul_left c
  have he (B : Op H) : V.adjoint.comp (B.comp W) = (4 : ℂ)⁻¹ •
      ((sandwich (V + W) B - sandwich (V - W) B) -
      Complex.I • (sandwich (V + Complex.I • W) B - sandwich (V - Complex.I • W) B)) := by
    apply operatorDiag
    intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      smul_apply, sub_apply, inner_smul_right, inner_sub_right, sandwichEntry,
      add_apply, map_add, map_sub, map_smul]
    rw [polarPair (V x) (W x) (B (V x)) (B (W x)), div_eq_inv_mul]
    simp only [inner_sub_right, inner_smul_right]
  change HasSum (fun i => readFunctional ρ (V.adjoint.comp ((A (D i)).comp W)))
    (readFunctional ρ (V.adjoint.comp ((A (⋃ i, D i)).comp W)))
  simp only [he, map_smul, map_sub]
  exact (((hs _).sub (hs _)).sub (((hs _).sub (hs _)).const_smul _)).const_smul _

end QG.Witness
