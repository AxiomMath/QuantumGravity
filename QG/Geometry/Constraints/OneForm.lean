import QG.Geometry.Constraints.Gauge

/-! Pullback of the canonical one-form. The sole estimate on Y used here
is finiteness of its stated weighted norm, together with regularity. -/

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace QG.Geometry
open ScalarModel

theorem weighted_entry {f : Function3} {d : ℝ} {j n : ℕ}
    (h : weightedNorm j d f < ∞) (hn : n ≤ j) {a : Fin n → Axis} (ha : Monotone a) :
    eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ ((n : ℝ) - d - 3/4) *
      spatialDerivative f (List.ofFn a) x) 4 volume < ∞ := by
  have hj := ENNReal.sum_lt_top.mp h n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  simpa only [ite_eq_left ha] using ENNReal.sum_lt_top.mp hj a (Finset.mem_univ _)

theorem potential_memLp {f : Function3} (hf : ContDiff ℝ 1 f)
    (h : weightedNorm 8 (-3/4) f < ∞) :
    MemLp f 4 volume ∧ ∀ i, MemLp (partialD f i) 4 volume := by
  have hf' (i : Axis) : Continuous (partialD f i) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  constructor
  · have hl := weighted_entry h (show 0 ≤ 8 by decide)
      (a := fun _ => 0) monotone_const
    norm_num [spatialDerivative] at hl
    exact hl
  · intro i
    have hmeas := (hf' i).aestronglyMeasurable (μ := volume)
    have hl := weighted_entry h (show 1 ≤ 8 by decide)
      (a := fun _ => i) monotone_const
    have hex : ((1 : ℕ) : ℝ) - -3/4 - 3/4 = 1 := by norm_num
    simp only [hex, Real.rpow_one, List.ofFn_succ, List.ofFn_zero] at hl
    refine lt_of_le_of_lt (eLpNorm_mono hmeas fun x => ?_) hl
    change ‖partialD f i x‖ ≤ ‖Real.sqrt (1 + ‖x‖ ^ 2) * partialD f i x‖
    rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_sqrt.mpr (by simp))

theorem test_product {f : Function3} (hf : MemLp f 4 volume) (g : Test) :
    Integrable (fun x => f x * g x) := by
  have : ENNReal.HolderConjugate 4 (ENNReal.conjExponent 4) :=
    ENNReal.HolderConjugate.conjExponent (by norm_num)
  exact hf.integrable_mul (g.memLp (ENNReal.conjExponent 4))

theorem flat_integrable (u v : Slice) :
    Integrable (fun x => u.2 x * v.2 x + ∑ i, ∑ j, u.1.val i j x * v.1.val i j x) :=
  (test_product (u.2.memLp 4) v.2).fun_add
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      test_product ((u.1.val i j).memLp 4) (v.1.val i j))

/-- One of the two equal gradient terms in the longitudinal pairing. -/
def gradientPair (Y : Vector3) (q : TT) (x : Space3) : ℝ :=
  ∑ j, ∑ i, partialD (Y j) i x * q.val i j x

theorem gradientPair_zero {p : Potentials} (hp : RegularPotential p)
    (hn : potentialNorm p < ∞) (q : TT) :
    Integrable (gradientPair p.Y q) ∧ ∫ x, gradientPair p.Y q x = 0 := by
  have hY j := potential_memLp (f := p.Y j) (by simpa using hp.2.1 j 1)
    (ENNReal.sum_lt_top.mp (ENNReal.add_lt_top.mp hn).2 j (Finset.mem_univ _))
  have hL (i j : Axis) := test_product ((hY j).2 i) (q.val i j)
  have hR (i j : Axis) := test_product (hY j).1 (testD i (q.val i j))
  have hsum (j : Axis) : Integrable (fun x => ∑ i, partialD (p.Y j) i x * q.val i j x) :=
    integrable_finsetSum _ fun i _ => hL i j
  refine ⟨integrable_finsetSum _ (fun j _ => hsum j), ?_⟩
  unfold gradientPair
  rw [integral_finsetSum _ (fun j _ => hsum j)]
  apply Finset.sum_eq_zero
  intro j _
  have ibp (i : Axis) : ∫ x, partialD (p.Y j) i x * q.val i j x =
      -∫ x, p.Y j x * testD i (q.val i j) x := by
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := p.Y j) (g := ⇑(q.val i j)) (v := axis i) (hL i j) (hR i j)
      (test_product (hY j).1 (q.val i j))
      (fun x _ => (hp.2.1 j 1).differentiable (by simp) x)
      (fun _ _ => SchwartzMap.differentiableAt _)
    exact (neg_eq_iff_eq_neg.mp he.symm)
  rw [integral_finsetSum _ (fun i _ => hL i j)]
  simp_rw [ibp, Finset.sum_neg_distrib, ← integral_finsetSum _ (fun i _ => hR i j),
    ← Finset.mul_sum, ← sum_apply, tt_div]
  simp

/-- The trace variation is arbitrary. It cancels before integration. -/
def canonicalDensity (c : Constants) (z : Label) (p : Potentials) (v : Slice)
    (du : Function3) (x : Space3) : ℝ :=
  z.2.2 x * v.2 x + ∑ i, ∑ j, piTensor c z p x i j *
    (du x * kr i j + c.kappa * v.1.val i j x)

theorem canonicalDensity_eq (c : Constants) (z : Label) (p : Potentials) (v : Slice)
    (du : Function3) (x : Space3) :
    canonicalDensity c z p v du x =
      (z.2.2 x * v.2 x + ∑ i, ∑ j, z.2.1.val i j x * v.1.val i j x) +
        (2 * c.kappa) * gradientPair p.Y v.1 x := by
  have ht : (∑ i, ∑ j, piTensor c z p x i j * (du x * kr i j)) = 0 := by
    simp [kr, ← Finset.sum_mul, trace_piTensor]
  have htr : (∑ i, ∑ j, 2 / 3 * kr i j * (∑ k, partialD (p.Y k) k x) *
      (c.kappa * v.1.val i j x)) = 0 := by
    simp [kr, ← Finset.mul_sum, (tt_spec v.1).2.1]
  have hpair (i j : Axis) : z.2.1.val i j x / c.kappa * (c.kappa * v.1.val i j x) =
      z.2.1.val i j x * v.1.val i j x := by
    rw [← mul_assoc, div_mul_cancel₀ _ (kappa_pos c).ne']
  have hswap : (∑ i, ∑ j, partialD (p.Y j) i x * v.1.val i j x) =
      gradientPair p.Y v.1 x := Finset.sum_comm
  have hsym : (∑ i, ∑ j, partialD (p.Y i) j x * v.1.val i j x) =
      gradientPair p.Y v.1 x := by
    unfold gradientPair
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [(tt_spec v.1).1 i j]
  unfold canonicalDensity
  simp only [mul_add, Finset.sum_add_distrib, ht, zero_add]
  simp only [piTensor, Matrix.of_apply, sub_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, htr, sub_zero, hpair]
  simp only [mul_left_comm _ c.kappa, ← Finset.mul_sum, hswap, hsym]
  ring

theorem one_form (c : Constants) (z : Label) {p : Potentials} (hp : RegularPotential p)
    (hn : potentialNorm p < ∞) (v : Slice) (du : Function3) :
    Integrable (canonicalDensity c z p v du) ∧
      ∫ x, canonicalDensity c z p v du x = flat z.2 v := by
  obtain ⟨hi, hz⟩ := gradientPair_zero hp hn v.1
  have he := funext (canonicalDensity_eq c z p v du)
  rw [he]
  refine ⟨(flat_integrable _ _).fun_add (hi.const_mul _), ?_⟩
  rw [integral_add (flat_integrable _ _) (hi.const_mul _), integral_const_mul, hz,
    mul_zero, add_zero]
  rfl

end QG.Geometry
