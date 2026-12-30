import QG.Scalar.Fields.Operators.MixedLadders
import QG.Cutoffs.Trial
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Basic.Denumerable

/-! The normalized shifted ground and clock state on the installed
occupation columns, with the vacuum marginal on the untouched factor. -/

noncomputable section
open scoped InnerProductSpace ENNReal ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab QG.Canonical Timing InstalledSupply

private theorem coherentCoefficient_norm_sq (a : ℝ) (n : ℕ) :
    ‖coherentCoefficient a n‖ ^ 2 =
      Real.exp (-(a ^ 2 / 2)) * (a ^ 2 / 2) ^ n / n.factorial := by
  simp only [coherentCoefficient, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n.factorial), ← pow_mul]
  rw [Nat.mul_comm n 2, pow_mul (Real.sqrt 2) 2 n, pow_mul a 2 n,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [pow_two (Real.exp _), ← Real.exp_add,
    show -a ^ 2 / 4 + -a ^ 2 / 4 = -(a ^ 2 / 2) by ring]

theorem coherentCoefficient_norm_hasSum (a : ℝ) :
    HasSum (fun n => ‖coherentCoefficient a n‖ ^ 2) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (a ^ 2 / 2)).mul_left
    (Real.exp (-(a ^ 2 / 2)))
  simp only [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  simpa only [coherentCoefficient_norm_sq, mul_div_assoc] using h

private theorem finiteProduct_hasSum_one {n : ℕ} (f : Fin n → ℕ → ℝ)
    (h : ∀ i, HasSum (f i) 1) (hp : ∀ i k, 0 ≤ f i k) :
    HasSum (fun b : Fin n → ℕ => ∏ i, f i (b i)) 1 := by
  induction n with
  | zero =>
      convert hasSum_unique (fun b : Fin 0 → ℕ => ∏ i, f i (b i)) using 1
      simp
  | succ n ih =>
      have ht := ih (fun i => f i.succ) (fun i => h i.succ) (fun i => hp i.succ)
      have hs := (h 0).summable.mul_of_nonneg ht.summable (hp 0)
        (fun b => Finset.prod_nonneg fun i _ => hp i.succ (b i))
      have hm := (h 0).mul ht hs
      apply (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).hasSum_iff.mp
      simpa [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv] using hm

private theorem coherentProduct_hasSum {ι : Type} [Fintype ι] (a : ι → ℝ) :
    HasSum (fun b : ι → ℕ => ‖∏ i, coherentCoefficient (a i) (b i)‖ ^ 2) 1 := by
  classical
  let e := Fintype.equivFin ι
  have h := finiteProduct_hasSum_one (fun i k => ‖coherentCoefficient (a (e.symm i)) k‖ ^ 2)
    (fun i => coherentCoefficient_norm_hasSum (a (e.symm i))) (fun _ _ => sq_nonneg _)
  let E : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) :=
    Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  apply E.hasSum_iff.mp
  convert h using 1
  funext b
  simp only [Function.comp_apply, norm_prod, Finset.prod_pow]
  congr 1
  apply Fintype.prod_equiv e
  intro i
  simp [E, Equiv.arrowCongr_apply]

private theorem columnsHilbertSum {H : Hilbert} {α : Type} (T : Columns H α) :
    IsHilbertSum ℂ (fun _ : α => T.rem.E) T.V := by
  refine IsHilbertSum.mk T.orthogonal ?_
  have hs : Submodule.span ℂ (⋃ i, Set.range (T.V i)) ≤
      ⨆ i, LinearMap.range (T.V i).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨i, u, rfl⟩
    exact Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self _ u)
  have ht := T.total.closure_eq
  rw [← SetLike.coe_subset_coe]
  exact (Set.subset_univ _).trans (ht.symm.subset.trans (closure_mono hs))

theorem columnCoefficients_hasSum {H : Hilbert} {α : Type} (T : Columns H α) (x : H.E) :
    HasSum (fun i => ‖(T.V i).toContinuousLinearMap.adjoint x‖ ^ 2) (‖x‖ ^ 2) := by
  classical
  let U := (columnsHilbertSum T).linearIsometryEquiv.symm
  let y := U.symm x
  have hcoord (i : α) : (T.V i).toContinuousLinearMap.adjoint x = y i := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    have hi : U (lp.single 2 i v) = T.V i v :=
      (columnsHilbertSum T).linearIsometryEquiv_symm_apply_single v
    change ⟪T.V i v, x⟫_ℂ = ⟪v, y i⟫_ℂ
    calc
      _ = ⟪U (lp.single 2 i v), U y⟫_ℂ := by rw [hi]; simp [y]
      _ = _ := by
        rw [U.inner_map_map, lp.inner_eq_tsum, tsum_eq_single i]
        · simp [lp.single_apply]
        · intro j hj
          simp [lp.single_apply, hj]
  simpa only [hcoord, ENNReal.toReal_ofNat, Real.rpow_two, y, U.symm.norm_map] using
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) y)

private theorem clockCoefficient_hasSum {c : Constants} {x : Realized c}
    {w : Field x} {ι : Type} [Fintype ι] {A : OscFrame w ι} {D : Ordinary A}
    {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)} {r : ℕ}
    (H : Timing.Circle D S ε y g t) (hw : 0 < H.weight r) :
    HasSum (fun k : Frequency r => ‖H.initial k / (H.weight r : ℂ)‖ ^ 2) 1 := by
  suffices (∑ k : Frequency r, ‖H.initial k / (H.weight r : ℂ)‖ ^ 2) = 1 by
    rw [← this]
    exact hasSum_fintype _
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le, div_pow]
  rw [← Finset.sum_div]
  have hsq : H.weight r ^ 2 = ∑ k : Frequency r, ‖H.initial k‖ ^ 2 := by
    unfold Timing.Circle.weight
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hsq, div_self (pow_ne_zero _ hw.ne')]

private theorem occupied_injective {ι : Type} {m r : ℕ} (s : Preset) :
    Function.Injective (fun p : (ι → ℕ) × Frequency r => occupied (m := m) s p.2 p.1) := by
  classical
  intro p q hpq
  apply Prod.ext
  · funext i
    exact congrFun hpq (.inl (.inl (.inl i)))
  · have hk := congrFun hpq (.inl (.inr ((s, p.2), false)))
    simpa [occupied, eq_comm] using hk

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι : Type} [Fintype ι] {A : OscFrame w ι} {j m order : ℕ} {ε : ℝ}
  {U : Timing.StockBand A j ε} {F : Spares.Frame U.D m} (P : Frame U F order)
  {S : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}
  (H : Timing.Circle U.D S ε y g t) (s : Preset)

private def shiftWeight (p : (ι → ℕ) × Frequency U.r) : ℂ :=
  (∏ i, coherentCoefficient (y i (-1)) (p.1 i)) * (H.initial p.2 / H.weight U.r)

private theorem shiftWeight_hasSum (hw : 0 < H.weight U.r) :
    HasSum (fun p => ‖shiftWeight H p‖ ^ 2) 1 := by
  have ha := coherentProduct_hasSum (fun i => y i (-1))
  have hd := clockCoefficient_hasSum H hw
  simpa only [shiftWeight, norm_mul, mul_pow, one_mul] using
    ha.mul hd (ha.summable.mul_of_nonneg hd.summable (fun _ => sq_nonneg _) (fun _ => sq_nonneg _))

private theorem shiftedColumn_expansion (hw : 0 < H.weight U.r) (v : P.rem.E) :
    let α := (ι → ℕ) × Frequency U.r
    HasSum (fun p : α => shiftWeight H p • P.V (occupied s p.2 p.1) v)
      (P.shiftedColumn H s v) ∧ ‖P.shiftedColumn H s v‖ = ‖v‖ := by
  classical
  let α := (ι → ℕ) × Frequency U.r
  let V : α → P.rem.E →ₗᵢ[ℂ] x.H.E := fun p => P.V (occupied s p.2 p.1)
  have hV : OrthogonalFamily ℂ (fun _ : α => P.rem.E) V :=
    fun p q hpq => P.orthogonal _ _ (fun he => hpq (occupied_injective s he))
  let f : α → P.rem.E := fun p => shiftWeight H p • v
  have hSq : HasSum (fun p => ‖f p‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [f, norm_smul, mul_pow, one_mul] using
      (shiftWeight_hasSum H hw).mul_right (‖v‖ ^ 2)
  let z : lp (fun _ : α => P.rem.E) 2 :=
    ⟨f, memℓp_gen (by simpa using hSq.summable)⟩
  have hSum := hV.hasSum_linearIsometry z
  have hEq : hV.linearIsometry z = P.shiftedColumn H s v := by
    rw [← hSum.tsum_eq, Frame.shiftedColumn, hSum.summable.tsum_prod']
    · apply tsum_congr
      intro b
      rw [tsum_fintype, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp [V, z, f, shiftWeight, mul_smul]
    · exact fun _ => (hasSum_fintype _).summable
  have hNorm : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (by norm_num) z
    norm_num at h
    exact h.trans hSq.tsum_eq
  refine ⟨?_, ?_⟩
  · rw [← hEq]
    change HasSum (fun p => V p (shiftWeight H p • v)) _ at hSum
    simpa only [V, map_smul] using hSum
  · rw [← hEq, hV.linearIsometry.norm_map]
    nlinarith [norm_nonneg z, norm_nonneg v]

/-- The installed displacement and a nonzero clock pulse preserve the
whole untouched factor's norm, with the spares empty and all forty high
packets occupied in every summand. -/
theorem shiftedColumn_norm (hw : 0 < H.weight U.r) (v : P.rem.E) :
    ‖P.shiftedColumn H s v‖ = ‖v‖ :=
  (shiftedColumn_expansion P H s hw v).2

omit [Fintype ι] in
private theorem occupied_adjoint (a b : Occupations ι m U.r) (v : P.rem.E) :
    (P.V a).toContinuousLinearMap.adjoint (P.V b v) =
      @ite _ (a = b) (Classical.propDecidable _) v 0 := by
  classical
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  by_cases h : a = b
  · subst b
    rw [ite_eq_left rfl]
    exact (P.V a).inner_map_map u v
  · rw [ite_eq_right h, inner_zero_right]
    exact P.orthogonal a b h u v

private theorem shiftedColumn_coordinate (hw : 0 < H.weight U.r)
    (b : ι → ℕ) (k : Frequency U.r) (v : P.rem.E) :
    (P.V (occupied s k b)).toContinuousLinearMap.adjoint (P.shiftedColumn H s v) =
      shiftWeight H (b, k) • v := by
  classical
  have hSum := (shiftedColumn_expansion P H s hw v).1
  let T := (P.V (occupied s k b)).toContinuousLinearMap.adjoint
  change T (P.shiftedColumn H s v) = _
  rw [← hSum.tsum_eq, T.map_tsum hSum.summable, tsum_eq_single (b, k)]
  · simp [T, occupied_adjoint]
  · intro p hp
    have hne : occupied (m := m) s k b ≠ occupied s p.2 p.1 :=
      fun he => hp (occupied_injective s he).symm
    simp [T, occupied_adjoint, hne]

/-- The whole occupation matrix on the selected physical clock agrees
with the coherent coefficients, including the relative phases and any
observable on the untouched vacuum factor. -/
theorem preparedStock_read_with_remainder (hw : 0 < H.weight U.r)
    {ρ : State x.H} (hρ : P.prepared H s ρ) (b b' : ι → ℕ)
    (k k' : Frequency U.r) (D : Op P.rem) :
    ρ.read ((P.V (occupied s k b)).toContinuousLinearMap.comp
      (D.comp (P.V (occupied s k' b')).toContinuousLinearMap.adjoint)) =
    (conj ((∏ i, coherentCoefficient (y i (-1)) (b i)) * (H.initial k / H.weight U.r)) *
      ((∏ i, coherentCoefficient (y i (-1)) (b' i)) * (H.initial k' / H.weight U.r))) *
    ∑' a, ev ((P.V a).toContinuousLinearMap.adjoint x.o) D := by
  let V := (P.V (occupied s k b)).toContinuousLinearMap
  let W := (P.V (occupied s k' b')).toContinuousLinearMap
  let u := fun a => (P.V a).toContinuousLinearMap.adjoint x.o
  change ρ.read (V.comp (D.comp W.adjoint)) = _
  rw [hρ]
  have hRead (a : Occupations ι m U.r) :
      ev (P.shiftedColumn H s (u a)) (V.comp (D.comp W.adjoint)) =
        (conj (shiftWeight H (b, k)) * shiftWeight H (b', k')) * ev (u a) D := by
    simp only [ev, ContinuousLinearMap.comp_apply, ← V.adjoint_inner_left, V, W,
      shiftedColumn_coordinate P H s hw, map_smul, inner_smul_left, inner_smul_right, mul_assoc]
    ring
  change (∑' a, ev (P.shiftedColumn H s (u a)) (V.comp (D.comp W.adjoint))) = _
  simp_rw [hRead]
  rw [tsum_mul_left]
  rfl

/-- The readings of installed occupation projections are the exact
coherent-state weights times the exact normalized clock weights,
including when a preset is used as a standby or missed branch. -/
theorem preparedStock_read_occupied (hw : 0 < H.weight U.r)
    {ρ : State x.H} (hρ : P.prepared H s ρ) (b : ι → ℕ) (k : Frequency U.r) :
    P.read ρ (occupied s k b) (occupied s k b) =
      (‖(∏ i, coherentCoefficient (y i (-1)) (b i)) *
        (H.initial k / H.weight U.r)‖ ^ 2 : ℝ) := by
  let V := (P.V (occupied s k b)).toContinuousLinearMap
  let u := fun a => (P.V a).toContinuousLinearMap.adjoint x.o
  have hu : HasSum (fun a => ‖u a‖ ^ 2) 1 := by
    simpa only [u, QG.Cutoffs.vacuumNorm x.D, one_pow] using
      columnCoefficients_hasSum P.toColumns x.o
  change ρ.read (V.comp V.adjoint) = _
  rw [hρ]
  have hRead (a : Occupations ι m U.r) :
      ev (P.shiftedColumn H s (u a)) (V.comp V.adjoint) =
        (((‖shiftWeight H (b, k)‖ ^ 2) * ‖u a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [ev, ContinuousLinearMap.comp_apply, ← V.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, V,
      shiftedColumn_coordinate P H s hw, norm_smul]
    rw [← Complex.ofReal_pow, mul_pow]
  simp only [u] at hRead
  simp_rw [hRead]
  change (∑' a, (((‖shiftWeight H (b, k)‖ ^ 2) * ‖u a‖ ^ 2 : ℝ) : ℂ)) = _
  have h := hu.mul_left (‖shiftWeight H (b, k)‖ ^ 2)
  rw [mul_one] at h
  exact (Complex.hasSum_ofReal.mpr h).tsum_eq

/-- The exact canonical prepared reading is a normal state. It retains
the true vacuum marginal for the complementary factor. A separate
admission proof is needed for its preparation as a physical action. -/
theorem exists_preparedStock (hw : 0 < H.weight U.r) :
    ∃ ρ : State x.H, P.prepared H s ρ := by
  classical
  let α := Occupations ι m U.r
  have : Infinite α := Infinite.of_injective (fun n : ℕ => (fun _ => n) : ℕ → α)
    (fun _ _ h => congrFun h (.inr 0))
  have : Finite Preset := QG.Scalar.Fields.preset_finite
  have : Countable α := by
    dsimp [α, Occupations, Low, Clock]
    infer_instance
  let e : ℕ ≃ α := Classical.choice inferInstance
  let f : α → x.H.E := fun a =>
    P.shiftedColumn H s ((P.V a).toContinuousLinearMap.adjoint x.o)
  have hSq : HasSum (fun a => ‖f a‖ ^ 2) 1 := by
    simpa only [f, shiftedColumn_norm P H s hw, QG.Cutoffs.vacuumNorm x.D, one_pow]
      using columnCoefficients_hasSum P.toColumns x.o
  let ρ : State x.H :=
    ⟨f ∘ e, e.hasSum_iff.mpr hSq⟩
  exact ⟨ρ, fun B => e.tsum_eq (fun a => ev (f a) B)⟩

end QG.Scalar.Laboratory
