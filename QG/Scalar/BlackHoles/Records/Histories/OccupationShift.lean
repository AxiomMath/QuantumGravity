import QG.Scalar.BlackHoles.Records.Histories.GuideShift
import QG.Scalar.BlackHoles.Records.Histories.OffsetGuide
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-! Lift the guide's shift estimates through the finite occupation encoding. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Driven QG.ScalarModel.RecordTape
open QG.Canonical.BodyLaunch QG.Canonical.GuideOffset
open Function Set

section Product

variable {ι κ E G : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [NormedAddCommGroup G] [NormedSpace ℂ G]

private def occupationProduct (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] :
    MultilinearMap ℂ (fun _ : ι => EuclideanSpace ℂ κ) (EuclideanSpace ℂ (ι → κ)) :=
  (WithLp.linearEquiv 2 ℂ ((ι → κ) → ℂ)).symm.toLinearMap.compMultilinearMap
    ((MultilinearMap.mkPiAlgebra ℂ ι ((ι → κ) → ℂ)).compLinearMap
      (fun i => LinearMap.pi fun b => PiLp.projₗ 2 (fun _ : κ => ℂ) (b i)))

private theorem occupationProduct_apply (x : ι → EuclideanSpace ℂ κ) (p : ι → κ) :
    occupationProduct ι κ x p = ∏ i, x i (p i) := by
  change (∏ i, fun q : ι → κ => x i (q i)) p = _
  rw [Finset.prod_apply]

private theorem occupationProduct_inner (x y : ι → EuclideanSpace ℂ κ) :
    ⟪occupationProduct ι κ x, occupationProduct ι κ y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', occupationProduct_apply, map_prod,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => conj (x i j) * y i j)).symm

private theorem occupationProduct_norm (x : ι → EuclideanSpace ℂ κ) :
    ‖occupationProduct ι κ x‖ = ∏ i, ‖x i‖ := by
  have h := congrArg Complex.re (occupationProduct_inner x x)
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_prod, Complex.ofReal_re] at h
  rw [Finset.prod_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp h

private theorem occupationProduct_first (T : MultilinearMap ℂ (fun _ : ι => E) G)
    (hT : ∀ x, ‖T x‖ ≤ ∏ i, ‖x i‖) (x y : ι → E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    {b : ℝ} (hd : ∀ i, ‖x i - y i‖ ≤ b) :
    ‖T x - T y‖ ≤ (Fintype.card ι : ℝ) * b := by
  have h := T.norm_image_sub_le_of_bound' (C := 1) zero_le_one
    (fun x => by simpa only [one_mul] using hT x) x y
  rw [one_mul] at h
  refine h.trans ?_
  have hb (i : ι) :
      (∏ j, if j = i then ‖x i - y i‖ else max ‖x j‖ ‖y j‖) ≤ b := by
    calc
      _ ≤ ∏ j, update (fun _ : ι => (1 : ℝ)) i b j := by
        apply Finset.prod_le_prod₀
        · intro j _
          split <;> positivity
        · intro j _
          by_cases hj : j = i
          · simp [hj, hd]
          · simp [hj, hx, hy]
      _ = b := by simp [Finset.prod_update_of_mem]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hb i)

private theorem occupationProduct_update (T : MultilinearMap ℂ (fun _ : ι => E) G)
    (hT : ∀ x, ‖T x‖ ≤ ∏ i, ‖x i‖) (x y : ι → E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hd : ∀ i, ‖x i - y i‖ ≤ b) (i : ι) (v : E) :
    ‖T (update x i v) - T (update y i v)‖ ≤ (Fintype.card ι : ℝ) * b * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have hv' : (‖v‖ : ℂ) • e = v := by
    dsimp only [e]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
  have hmap (z : ι → E) : T (update z i v) = (‖v‖ : ℂ) • T (update z i e) := by
    nth_rw 1 [← hv']
    rw [T.map_update_smul]
  have hfirst : ‖T (update x i e) - T (update y i e)‖ ≤ (Fintype.card ι : ℝ) * b := by
    apply occupationProduct_first T hT
    · intro j; by_cases hj : j = i <;> simp [hj, he, hx]
    · intro j; by_cases hj : j = i <;> simp [hj, he, hy]
    · intro j; by_cases hj : j = i <;> simp [hj, hb, hd]
  rw [hmap x, hmap y, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hn.le, mul_comm ‖v‖]
  exact mul_le_mul_of_nonneg_right hfirst hn.le

private theorem occupationProduct_second (T : MultilinearMap ℂ (fun _ : ι => E) G)
    (hT : ∀ x, ‖T x‖ ≤ ∏ i, ‖x i‖) (x y z : ι → E)
    (hx : ∀ i, ‖x i‖ ≤ 1) (hy : ∀ i, ‖y i‖ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1)
    {b c : ℝ} (hb : 0 ≤ b) (hxb : ∀ i, ‖x i - z i‖ ≤ b) (hyb : ∀ i, ‖y i - z i‖ ≤ b)
    (hc : ∀ i, ‖x i + y i - 2 • z i‖ ≤ c) :
    ‖T x + T y - 2 • T z‖ ≤ (Fintype.card ι : ℝ) * (c + 2 * Fintype.card ι * b ^ 2) := by
  let n : ℝ := Fintype.card ι
  let r := c + 2 * n * b ^ 2
  let p (s : Finset ι) := s.piecewise x z
  let q (s : Finset ι) := s.piecewise y z
  have hstep (z' : ι → E) (hz' : ∀ i, ‖z' i‖ ≤ 1) (hb' : ∀ i, ‖z' i - z i‖ ≤ b)
      (s : Finset ι) (i : ι) (v : E) (hv : ‖v‖ ≤ b) :
      ‖T (update (s.piecewise z' z) i v) - T (update z i v)‖ ≤ n * b ^ 2 := by
    refine (occupationProduct_update T hT (s.piecewise z' z) z ?_ hz hb ?_ i v).trans ?_
    · intro j; by_cases hjs : j ∈ s <;> simp [Finset.piecewise, hjs, hz', hz]
    · intro j; by_cases hjs : j ∈ s <;> simp [Finset.piecewise, hjs, hb', hb]
    · rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hv (mul_nonneg (by positivity) hb)
  have hlocal (i : ι) : ‖T (update z i (x i + y i - 2 • z i))‖ ≤ c := by
    refine (hT _).trans ?_
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
    simp only [update_self]
    have hrest : (∏ j ∈ Finset.univ \ {i}, ‖update z i (x i + y i - 2 • z i) j‖) ≤ 1 := by
      apply Finset.prod_le_one₀
      · intro j _; positivity
      · intro j hj
        rw [update_of_ne (by simpa using hj)]
        exact hz j
    exact (mul_le_of_le_one_right (norm_nonneg _) hrest).trans (hc i)
  have hind (s : Finset ι) : ‖T (p s) + T (q s) - 2 • T z‖ ≤ (s.card : ℝ) * r := by
    induction s using Finset.induction_on with
    | empty => simp [p, q, two_nsmul]
    | @insert i s his ih =>
      let vx := x i - z i
      let vy := y i - z i
      have hp : update (p s) i (z i) = p s := by
        rw [show z i = p s i by simp [p, his], update_eq_self]
      have hq : update (q s) i (z i) = q s := by
        rw [show z i = q s i by simp [q, his], update_eq_self]
      have hdec :
          T (p (insert i s)) + T (q (insert i s)) - 2 • T z =
            (T (p s) + T (q s) - 2 • T z) +
            T (update z i (x i + y i - 2 • z i)) +
            (T (update (p s) i vx) - T (update z i vx)) +
            (T (update (q s) i vy) - T (update z i vy)) := by
        rw [show p (insert i s) = update (p s) i (x i) from s.piecewise_insert _ _ _,
          show q (insert i s) = update (q s) i (y i) from s.piecewise_insert _ _ _]
        simp only [vx, vy, two_nsmul, T.map_update_sub, T.map_update_add, hp, hq, update_eq_self]
        abel
      rw [hdec, Finset.card_insert_of_notMem his, Nat.cast_add, Nat.cast_one]
      have h₁ := hstep x hx hxb s i vx (hxb i)
      have h₂ := hstep y hy hyb s i vy (hyb i)
      calc
        _ ≤ ‖T (p s) + T (q s) - 2 • T z‖ +
            ‖T (update z i (x i + y i - 2 • z i))‖ +
            ‖T (update (p s) i vx) - T (update z i vx)‖ +
            ‖T (update (q s) i vy) - T (update z i vy)‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le]
        _ ≤ (s.card : ℝ) * r + c + n * b ^ 2 + n * b ^ 2 :=
          add_le_add (add_le_add (add_le_add ih (hlocal i)) h₁) h₂
        _ = ((s.card : ℝ) + 1) * r := by dsimp only [r]; ring
  simpa only [p, q, Finset.piecewise_univ, Finset.card_univ, r, n] using hind Finset.univ

end Product

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}

private theorem occupationShift_unitCoefficient_zero (D₀ : Receiver t L P) (u : t.Port)
    (m : Mode R) : unitCoefficient D₀ u 0 m = if m = 0 then 1 else 0 := by
  have hweight : QG.Canonical.GuideOffset.weight D₀ u 0 = 1 := by
    unfold QG.Canonical.GuideOffset.weight
    simp only [coefficient_zero, apply_ite norm, norm_one, norm_zero, apply_ite (· ^ (2 : ℕ)),
      one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [unitCoefficient, hweight, Real.sqrt_one, Complex.ofReal_one, div_one, coefficient_zero]

private theorem occupationShift_coefficient_zero (D₀ : Receiver t L P) (u : t.Port)
    (n : ℕ) (j : Mode R → ℕ) :
    occupationCoefficient (unitCoefficient D₀ u 0) n j =
      if ∀ m, j m = if m = 0 then n else 0 then 1 else 0 := by
  by_cases hzero : ∀ m : Mode R, m ≠ 0 → j m = 0
  · have hsum : ∑ m, j m = j 0 :=
      Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun m _ hm => hzero m hm
    have htest : (∀ m, j m = if m = 0 then n else 0) ↔ j 0 = n := by
      constructor
      · intro hh
        simpa only [ite_true, eq_self] using hh 0
      · intro hh m
        by_cases hm : m = 0
        · subst m
          simpa only [ite_true, eq_self] using hh
        · simp [hm, hzero m hm]
    unfold occupationCoefficient
    simp only [hsum, htest]
    by_cases h : j 0 = n
    · simp only [ite_eq_left h]
      have hprod :
          (∏ m, unitCoefficient D₀ u 0 m ^ j m / (Real.sqrt ((j m).factorial : ℝ) : ℂ)) =
            (Real.sqrt (n.factorial : ℝ) : ℂ)⁻¹ := by
        rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
        · simp only [occupationShift_unitCoefficient_zero, eq_self, ite_true, one_pow, h, one_div]
        · intro m _ hm
          rw [hzero m hm]
          norm_num
      rw [hprod, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos n)).ne')]
    · simp only [ite_eq_right h]
  · push Not at hzero
    obtain ⟨m, hm, hj⟩ := hzero
    have hn : ¬ ∀ k : Mode R, j k = if k = 0 then n else 0 := by
      intro h
      exact hj (by simpa only [ite_eq_right hm] using h m)
    unfold occupationCoefficient
    rw [ite_eq_right hn]
    split
    · rw [Finset.prod_eq_zero (Finset.mem_univ m)]
      · simp
      · simp [occupationShift_unitCoefficient_zero, hm, hj]
    · rfl

private theorem occupationShift_pathCoefficient_zero (D₀ : Receiver t L P)
    (π : Path t) (b : P.String) :
    pathCoefficient D₀ 0 π b = if letter D₀ π b then 1 else 0 := by
  unfold pathCoefficient
  simp_rw [occupationShift_coefficient_zero]
  by_cases hl : letter D₀ π b
  · rw [ite_eq_left hl]
    apply Finset.prod_eq_one
    intro u _
    apply ite_eq_left
    intro m
    simpa only [Fin.val_eq_zero_iff] using hl u m
  · rw [ite_eq_right hl]
    have hh : ∃ u : t.Port, ¬ ∀ m : Mode R,
        (b (D₀.fresh u m)).val = if m = 0 then (π u).val else 0 := by
      by_contra! h
      exact hl (fun u m => by simpa only [Fin.val_eq_zero_iff] using h u m)
    obtain ⟨u, hu⟩ := hh
    exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)

private theorem occupationShift_offsetGuide_coeff {M : Hilbert} {ε : ℝ}
    (D₀ : Receiver t L P) (old : Iso M (OldRegister D₀)) (W : Window D₀ ε)
    {ρ : ℝ} (hρ : ρ ∈ Icc (-width R) (width R)) (π : Path t) (v : M.E) (b : P.String) :
    ⟪ket b, offsetGuide D₀ old W ρ π v⟫_ℂ =
      pathCoefficient D₀ ρ π b * ⟪ket (oldPart D₀ b), old v⟫_ℂ := by
  by_cases h : ρ = 0
  · subst ρ
    rw [offsetGuide_zero, guideFromOld_coeff, occupationShift_pathCoefficient_zero]
    split <;> simp
  · exact offsetGuide_coeff D₀ old W hρ h π v b

/-- Different whole-guide counts remain orthogonal even across two offsets. -/
theorem offsetGuide_occupation_cross {M : Hilbert} {ε ρ σ : ℝ}
    (D₀ : Receiver t L P) (old : Iso M (OldRegister D₀)) (W : Window D₀ ε)
    (hρ : ρ ∈ Icc (-width R) (width R)) (hσ : σ ∈ Icc (-width R) (width R))
    {π τ : Path t} (hne : π ≠ τ) (v w : M.E) :
    ⟪offsetGuide D₀ old W ρ π v, offsetGuide D₀ old W σ τ w⟫_ℂ = 0 := by
  apply inner_eq_zero_of_ket_support
  intro b
  rw [occupationShift_offsetGuide_coeff D₀ old W hρ,
    occupationShift_offsetGuide_coeff D₀ old W hσ]
  by_cases hb : pathCoefficient D₀ ρ π b = 0
  · rw [hb, zero_mul]
    exact Or.inl rfl
  · right
    have ht : pathCoefficient D₀ σ τ b = 0 := by
      by_contra ht
      apply hne
      funext u
      exact Fin.ext ((guideOffset_coefficient_support D₀ hb u).symm.trans
        (guideOffset_coefficient_support D₀ ht u))
    rw [ht, zero_mul]

/-- For a fixed path, the tape overlap factors into the old-vector overlap and the
one-particle overlaps, raised to the actual occupations at each port. -/
theorem offsetGuide_occupation_gram {M : Hilbert} {ε : ℝ}
    (D₀ : Receiver t L P) (old : Iso M (OldRegister D₀)) (W : Window D₀ ε)
    {ρ σ : ℝ} (hρ : ρ ∈ Icc (-width R) (width R)) (hσ : σ ∈ Icc (-width R) (width R))
    (π : Path t) (v w : M.E) :
    ⟪offsetGuide D₀ old W ρ π v, offsetGuide D₀ old W σ π w⟫_ℂ =
      ⟪v,w⟫_ℂ * ∏ u : t.Port,
        (∑ m, conj (unitCoefficient D₀ u ρ m) * unitCoefficient D₀ u σ m) ^ (π u).val := by
  let oldPair (b : OldString D₀) := conj ⟪ket b, old v⟫_ℂ * ⟪ket b, old w⟫_ℂ
  let occ (η : ℝ) (u : t.Port) (b : ∀ m : Mode R, Fin (P.digits (D₀.fresh u m))) :=
    occupationCoefficient (unitCoefficient D₀ u η) (π u).val (fun m => (b m).val)
  let freshPair (b : FreshString D₀) := ∏ u : t.Port, conj (occ ρ u (b u)) * occ σ u (b u)
  have hold : ∑ b : OldString D₀, oldPair b = ⟪v,w⟫_ℂ := by
    rw [← old.inner_map_map v w, ← (EuclideanSpace.basisFun (OldString D₀) ℂ).sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro b _
    change conj ⟪ket b, old v⟫_ℂ * ⟪ket b, old w⟫_ℂ =
      ⟪old v, ket b⟫_ℂ * ⟪ket b, old w⟫_ℂ
    rw [inner_conj_symm]
  have hfresh : ∑ b : FreshString D₀, freshPair b =
      ∏ u : t.Port, (∑ m, conj (unitCoefficient D₀ u ρ m) * unitCoefficient D₀ u σ m) ^ (π u).val := by
    change (∑ b : FreshString D₀, ∏ u : t.Port, conj (occ ρ u (b u)) * occ σ u (b u)) = _
    rw [← Fintype.prod_sum (fun u b => conj (occ ρ u b) * occ σ u b)]
    exact Finset.prod_congr rfl fun u _ =>
      occupationCoefficient_pair _ _ (fun m => (π u).isLt.trans_le (D₀.units u m)) _ _
  let pair (b : OldString D₀ × FreshString D₀) := oldPair b.1 * freshPair b.2
  calc
    _ = ∑ b : P.String, pair (guideTapeCoordinates D₀ b) := by
      rw [← (EuclideanSpace.basisFun P.String ℂ).sum_inner_mul_inner]
      apply Finset.sum_congr rfl
      intro b _
      change ⟪offsetGuide D₀ old W ρ π v, ket b⟫_ℂ *
        ⟪ket b, offsetGuide D₀ old W σ π w⟫_ℂ =
          pair (oldPart D₀ b, fun u m => b (D₀.fresh u m))
      rw [← inner_conj_symm (offsetGuide D₀ old W ρ π v) (ket b),
        occupationShift_offsetGuide_coeff D₀ old W hρ,
        occupationShift_offsetGuide_coeff D₀ old W hσ, map_mul]
      simp only [pair, oldPair, freshPair, occ, pathCoefficient, map_prod,
        Finset.prod_mul_distrib]
      ring
    _ = _ := by
      rw [Equiv.sum_comp, Fintype.sum_prod_type]
      simp only [pair, ← Finset.mul_sum, ← Finset.sum_mul, hold, hfresh]

private theorem occupationShift_norm_of_gram {ι E G : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (f : ι → E) (g : ι → G) {c : ℝ} (hc : 0 ≤ c)
    (hgram : ∀ i j, ⟪f i, f j⟫_ℂ = ((c ^ 2 : ℝ) : ℂ) * ⟪g i, g j⟫_ℂ)
    (z : ι → ℂ) :
    ‖∑ i, z i • f i‖ = c * ‖∑ i, z i • g i‖ := by
  let X := ∑ i, z i • f i
  let Y := ∑ i, z i • g i
  have hinner : ⟪X,X⟫_ℂ = ((c ^ 2 : ℝ) : ℂ) * ⟪Y,Y⟫_ℂ := by
    simp only [X, Y, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hgram, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsq := congrArg Complex.re hinner
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re, ← mul_pow] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hsq

private theorem occupationShift_unitCoefficient_norm (D₀ : Receiver t L P)
    {ε ρ : ℝ} (W : Window D₀ ε) (hρ : ρ ∈ Icc (-width R) (width R)) (u : t.Port) :
    ‖(WithLp.toLp 2 (unitCoefficient D₀ u ρ) : EuclideanSpace ℂ (Mode R))‖ = 1 := by
  let v : EuclideanSpace ℂ (Mode R) := WithLp.toLp 2 (unitCoefficient D₀ u ρ)
  have hv : ⟪v,v⟫_ℂ = 1 := by
    simpa only [PiLp.inner_apply, RCLike.inner_apply'] using
      unitCoefficient_pair_self D₀ u ρ (W ρ hρ u).1
  have hs : ‖v‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hv, RCLike.one_re]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hs)

set_option maxHeartbeats 800000 in
/-- The offset bounds lift to one actual path, uniformly in the supplied old input.
The same photon count governs the first difference and its square the symmetric difference. -/
theorem offsetGuide_occupation_shift_bounds {M : Hilbert} {ε ρ : ℝ}
    (D₀ : Receiver t L P) (old : Iso M (OldRegister D₀)) (W : Window D₀ ε)
    (hR : 0 < R) (hgap : 1 < guideWidth d R * gap d R)
    (hρ : ρ ∈ Icc (-width R) (width R)) (π : Path t) (v : M.E) :
    let n := (∑ u : t.Port, (π u).val : ℕ)
    let V := fun σ => offsetGuide D₀ old W σ π v
    ‖V ρ - V 0‖ ≤ 2 * n * (|ρ| / guideWidth d R) * ‖v‖ ∧
      ‖V (-ρ) - V 0‖ ≤ 2 * n * (|ρ| / guideWidth d R) * ‖v‖ ∧
      ‖V ρ + V (-ρ) - 2 • V 0‖ ≤ 11 * (n : ℝ) ^ 2 * (ρ / guideWidth d R) ^ 2 * ‖v‖ := by
  let ι := Σ u : t.Port, Fin (π u).val
  let n := (∑ u : t.Port, (π u).val : ℕ)
  let s := |ρ| / guideWidth d R
  let V (σ : ℝ) := offsetGuide D₀ old W σ π v
  let x (σ : ℝ) (i : ι) : EuclideanSpace ℂ (Mode R) :=
    WithLp.toLp 2 (unitCoefficient D₀ i.1 σ)
  let T := occupationProduct ι (Mode R)
  let Y (σ : ℝ) := T (x σ)
  have hnc : Fintype.card ι = n := by
    simp only [ι, n, Fintype.card_sigma, Fintype.card_fin]
  have hs : 0 ≤ s := div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hR _).le
  have hw : 0 ≤ width R := Real.rpow_nonneg hR.le _
  have h0 : (0 : ℝ) ∈ Icc (-width R) (width R) := ⟨neg_nonpos.mpr hw, hw⟩
  have hn : -ρ ∈ Icc (-width R) (width R) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hunit (σ : ℝ) (hσ : σ ∈ Icc (-width R) (width R)) (i : ι) : ‖x σ i‖ ≤ 1 :=
    (occupationShift_unitCoefficient_norm D₀ W hσ i.1).le
  have hbase (i : ι) : x 0 i = EuclideanSpace.single 0 1 := by
    apply PiLp.ext
    intro m
    change unitCoefficient D₀ i.1 0 m = (Pi.single (0 : Mode R) 1 : Mode R → ℂ) m
    rw [occupationShift_unitCoefficient_zero]
    simp [Pi.single_apply]
  have hlocal (i : ι) : ‖x ρ i - x 0 i‖ ≤ 2 * s ∧
      ‖x (-ρ) i - x 0 i‖ ≤ 2 * s ∧
      ‖x ρ i + x (-ρ) i - 2 • x 0 i‖ ≤ 3 * s ^ 2 := by
    rw [hbase]
    have hs2 : (ρ / guideWidth d R) ^ 2 = s ^ 2 := by
      change (ρ / guideWidth d R) ^ 2 = (|ρ| / guideWidth d R) ^ 2
      rw [div_pow, div_pow, sq_abs]
    simpa only [hs2] using unitCoefficient_shift_bounds D₀ hR hgap W hρ i.1
  have hT (q : ι → EuclideanSpace ℂ (Mode R)) : ‖T q‖ ≤ ∏ i, ‖q i‖ :=
    (occupationProduct_norm q).le
  have hY₁ : ‖Y ρ - Y 0‖ ≤ (n : ℝ) * (2 * s) := by
    rw [← hnc]
    exact occupationProduct_first T hT (x ρ) (x 0) (hunit ρ hρ) (hunit 0 h0) (fun i => (hlocal i).1)
  have hY₂ : ‖Y (-ρ) - Y 0‖ ≤ (n : ℝ) * (2 * s) := by
    rw [← hnc]
    exact occupationProduct_first T hT (x (-ρ)) (x 0) (hunit (-ρ) hn) (hunit 0 h0)
      (fun i => (hlocal i).2.1)
  have hY₃ : ‖Y ρ + Y (-ρ) - 2 • Y 0‖ ≤ (n : ℝ) * (3 * s ^ 2 + 2 * n * (2 * s) ^ 2) := by
    rw [← hnc]
    exact occupationProduct_second T hT (x ρ) (x (-ρ)) (x 0) (hunit ρ hρ) (hunit (-ρ) hn)
      (hunit 0 h0) (mul_nonneg (by norm_num) hs) (fun i => (hlocal i).1)
      (fun i => (hlocal i).2.1) (fun i => (hlocal i).2.2)
  have hGram (α β : ℝ) (hα : α ∈ Icc (-width R) (width R)) (hβ : β ∈ Icc (-width R) (width R)) :
      ⟪V α, V β⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) * ⟪Y α, Y β⟫_ℂ := by
    rw [show ⟪V α, V β⟫_ℂ = _ from offsetGuide_occupation_gram D₀ old W hα hβ π v v,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
    congr 1
    change _ = ⟪occupationProduct ι (Mode R) (x α), occupationProduct ι (Mode R) (x β)⟫_ℂ
    rw [occupationProduct_inner]
    simp only [ι, Fintype.prod_sigma, PiLp.inner_apply, RCLike.inner_apply', x,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let offsets : Fin 3 → ℝ := ![ρ, -ρ, 0]
  have hoff (i : Fin 3) : offsets i ∈ Icc (-width R) (width R) := by
    fin_cases i
    · exact hρ
    · exact hn
    · exact h0
  have hNorm := occupationShift_norm_of_gram (fun i => V (offsets i)) (fun i => Y (offsets i))
    (norm_nonneg v) (fun i j => hGram _ _ (hoff i) (hoff j))
  have hN₁ : ‖V ρ - V 0‖ = ‖v‖ * ‖Y ρ - Y 0‖ := by
    simpa [offsets, Fin.sum_univ_succ, sub_eq_add_neg] using hNorm (![1, 0, -1] : Fin 3 → ℂ)
  have hN₂ : ‖V (-ρ) - V 0‖ = ‖v‖ * ‖Y (-ρ) - Y 0‖ := by
    simpa [offsets, Fin.sum_univ_succ, sub_eq_add_neg] using hNorm (![0, 1, -1] : Fin 3 → ℂ)
  have hN₃ : ‖V ρ + V (-ρ) - 2 • V 0‖ = ‖v‖ * ‖Y ρ + Y (-ρ) - 2 • Y 0‖ := by
    simpa [offsets, Fin.sum_univ_succ, sub_eq_add_neg, two_nsmul, two_smul, ← add_assoc] using
      hNorm (![1, 1, -2] : Fin 3 → ℂ)
  change ‖V ρ - V 0‖ ≤ 2 * n * s * ‖v‖ ∧ ‖V (-ρ) - V 0‖ ≤ 2 * n * s * ‖v‖ ∧
    ‖V ρ + V (-ρ) - 2 • V 0‖ ≤ 11 * (n : ℝ) ^ 2 * (ρ / guideWidth d R) ^ 2 * ‖v‖
  refine ⟨?_, ?_, ?_⟩
  · rw [hN₁]
    exact (mul_le_mul_of_nonneg_left hY₁ (norm_nonneg _)).trans_eq (by ring)
  · rw [hN₂]
    exact (mul_le_mul_of_nonneg_left hY₂ (norm_nonneg _)).trans_eq (by ring)
  · rw [hN₃]
    refine (mul_le_mul_of_nonneg_left hY₃ (norm_nonneg _)).trans ?_
    have hn₂ : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    have hs2 : (ρ / guideWidth d R) ^ 2 = s ^ 2 := by
      change (ρ / guideWidth d R) ^ 2 = (|ρ| / guideWidth d R) ^ 2
      rw [div_pow, div_pow, sq_abs]
    rw [hs2]
    calc
      _ = (3 * n + 8 * (n : ℝ) ^ 2) * s ^ 2 * ‖v‖ := by ring
      _ ≤ _ := by gcongr; linarith


end QG.Scalar.Records
