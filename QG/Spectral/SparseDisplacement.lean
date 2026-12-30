import QG.Spectral.Commutator
import QG.Spectral.Displacement

/-! Propagation of diagonal weights by a Stone group with sparse generator.
The relative commutator bound follows from the logarithmic increments on
the nonzero entries. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {ι : Type} {b : HilbertBasis ι ℂ H.E} {T : ι → ι → ℂ}
    {G : Spectrum H} {U : ℝ → Unitary H H} {N : ℕ} {d : ι → ℝ} {C L p : ℝ} {x y : H.E}

/-- The group action on the generator domain, with the Stone sign at all dates. -/
theorem stoneAlong (hu : Stone G U) (hy : Graph G.operator x y) (t : ℝ) :
    Graph G.operator (U t x) (U t y) ∧
    HasDerivAt (fun s => U s x) (Complex.I • U t y) t := by
  have he : ∀ s v, U s v = G.bounded (wave s) v := hu.1
  have hg : Graph G.operator (U t x) (U t y) := by
    rw [he, he]
    exact boundedPreserves freqMeas (waveBB t) hy
  refine ⟨hg, ?_⟩
  have hl := (hu.2 _ _).mpr hg
  rw [hasDerivAt_iff_tendsto_slope_zero] at hl ⊢
  have hadd (s : ℝ) : U s (U t x) = U (t + s) x := by
    rw [he, he, he, boundedMul _ (waveBB s) (waveBB t), waveAdd, mul_comm]
  simpa only [zero_add, hadd, add_zero] using hl

theorem cutRepr (b : HilbertBasis ι ℂ H.E) (hd : ∀ i, 1 ≤ d i) (hp : 0 ≤ p)
    (n : ℕ) (v : H.E) (i : ι) :
    b.repr (displacementPowerCut (weightSpectrum b d) p n v) i =
      (↑(min (d i ^ p) (n : ℝ)) : ℂ) * b.repr v i := by
  rw [b.repr_apply_apply, b.repr_apply_apply, displacementPowerCut,
    (basisDiagonal b (fun i => d i - 1)).boundedCoeff (displacementCutSymbol_bb hp n)]
  simp only [displacementCutSymbol, abs_of_nonneg (sub_nonneg.mpr (hd i)),
    add_comm (1 : ℝ), sub_add_cancel]

private theorem cutConstant (ht : Tendsto d cofinite atTop) (hp : 0 ≤ p) (n : ℕ) :
    ∃ r : ℝ, ∀ᶠ i in cofinite, min (d i ^ p) (n : ℝ) = r := by
  rcases hp.eq_or_lt with rfl | h
  · exact ⟨min 1 n, Eventually.of_forall fun i => by rw [Real.rpow_zero]⟩
  · refine ⟨n, ?_⟩
    filter_upwards [((tendsto_rpow_atTop h).comp ht).eventually_ge_atTop (n : ℝ)] with i hi
    exact min_eq_right hi

theorem SparseMatrix.cutCommutator (h : SparseMatrix T N)
    (hc : MatrixColumns G.operator b T) (hd : ∀ i, 1 ≤ d i) (ht : Tendsto d cofinite atTop)
    (hp : 0 ≤ p) (hC : 0 ≤ C)
    (he : ∀ i j, T i j ≠ 0 → |d i ^ p / d j ^ p - 1| * ‖T i j‖ ≤ C)
    {n : ℕ} (hn : 0 < n) (hy : Graph G.operator x y) :
    ∃ z, Graph G.operator (displacementPowerCut (weightSpectrum b d) p n x) z ∧
      ‖displacementPowerCut (weightSpectrum b d) p n y - z‖ ≤
        N * C * ‖displacementPowerCut (weightSpectrum b d) p n x‖ := by
  obtain ⟨_, hr⟩ := cutConstant ht hp n
  obtain ⟨z, hz⟩ := graphExists.mp (hc.cutDomain (cutRepr b hd hp n) hr hy)
  refine ⟨z, hz, h.commutator (realSymmetric G (f := id) measurable_id) hc
    (cutRepr b hd hp n) hC ?_ hy hz⟩
  intro i j hij
  have ha (k : ι) : 0 < d k ^ p := Real.rpow_pos_of_pos (zero_lt_one.trans_le (hd k)) _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : 0 ≤ min (d j ^ p) (n : ℝ) := le_min (ha j).le hn'.le
  rw [abs_of_nonneg hw, mul_comm C]
  exact (mul_le_mul_of_nonneg_right (truncation_relative _ _ _ (ha i) (ha j) hn')
    (norm_nonneg _)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (he i j hij) hw)

/-- The bound holds on every input of the maximal weight graph. Only the
individual columns of the generator are required to start the differentiation. -/
theorem SparseMatrix.displacement (h : SparseMatrix T N) (hu : Stone G U)
    (hc : MatrixColumns G.operator b T) (hd : ∀ i, 1 ≤ d i) (ht : Tendsto d cofinite atTop)
    (hp : 0 ≤ p) (hC : 0 ≤ C)
    (he : ∀ i j, T i j ≠ 0 → |d i ^ p / d j ^ p - 1| * ‖T i j‖ ≤ C)
    (hy : Graph ((weightSpectrum b d).power p) x y) :
    (weightSpectrum b d).graphBound p (U 1 x) (Real.exp (N * C) * ‖y‖) := by
  have hs := weightNonnegative b d hd
  apply extendGraphBound (weightCore b d p) (powerClosed (weightSpectrum b d) p)
    (U 1).toContinuousLinearEquiv.toContinuousLinearMap (Real.exp_nonneg _) _ hy
  intro v hv w hw
  obtain ⟨s, f, rfl⟩ := exists_basis_sum b hv
  obtain ⟨z, hz, _⟩ := hc.action s f
  have hline := stoneAlong hu hz
  have hu0 (u : H.E) : U 0 u = u := by
    rw [hu.1]
    exact (show G.bounded (wave 0) u = u by rw [waveZero, boundedOne])
  choose! a ha hb using fun (n : ℕ) (hn : 0 < n) (t : ℝ) =>
    h.cutCommutator hc hd ht hp hC he hn (hline t).1
  exact displacementPowerGraphBound _ hs hp (realSymmetric G (f := id) measurable_id)
    (fun t _ => (hline t).2.hasDerivWithinAt) (z := a)
    (fun n hn t _ => ha n hn t) (fun n hn t _ => hb n hn t) (by rwa [hu0])

private theorem absExpSubOne (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| * |x| := by
  have h1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg _)
  apply abs_le.mpr
  constructor
  · have h := le_mul_of_one_le_left (abs_nonneg x) h1
    linarith [Real.add_one_le_exp x, neg_le_abs x]
  · have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
    calc
      _ ≤ Real.exp x * x := by linarith
      _ ≤ Real.exp x * |x| := mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self _)) (abs_nonneg _)

/-- On a ladder the logarithmic difference cancels the growing entry.
Both hypotheses are local to actual shifts. -/
theorem powerRatioOfLog {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u)
    (hp : 0 ≤ p) (hl : |Real.log a - Real.log b| ≤ L)
    (hc : |Real.log a - Real.log b| * u ≤ C) :
    |a ^ p / b ^ p - 1| * u ≤ Real.exp (p * L) * p * C := by
  let t := p * (Real.log a - Real.log b)
  have ht : |t| = p * |Real.log a - Real.log b| := by simp only [t, abs_mul, abs_of_nonneg hp]
  have ht' : |t| ≤ p * L := ht.le.trans (mul_le_mul_of_nonneg_left hl hp)
  have he : a ^ p / b ^ p = Real.exp t := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_sub]
    congr 1
    unfold t
    ring
  rw [he]
  calc
    _ ≤ Real.exp |t| * |t| * u := mul_le_mul_of_nonneg_right (absExpSubOne t) hu
    _ ≤ Real.exp (p * L) * |t| * u := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht') (abs_nonneg _)) hu
    _ = Real.exp (p * L) * p * (|Real.log a - Real.log b| * u) := by rw [ht]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (mul_nonneg (Real.exp_nonneg _) hp)

theorem SparseMatrix.displacementLog (h : SparseMatrix T N) (hu : Stone G U)
    (hc : MatrixColumns G.operator b T) (hd : ∀ i, 1 ≤ d i) (ht : Tendsto d cofinite atTop)
    (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hl : ∀ i j, T i j ≠ 0 → |Real.log (d i) - Real.log (d j)| ≤ L)
    (he : ∀ i j, T i j ≠ 0 → |Real.log (d i) - Real.log (d j)| * ‖T i j‖ ≤ C)
    (hy : Graph ((weightSpectrum b d).power p) x y) :
    (weightSpectrum b d).graphBound p (U 1 x)
      (Real.exp (N * (Real.exp (p * L) * p * C)) * ‖y‖) :=
  h.displacement hu hc hd ht hp (by positivity) (fun i j hij => powerRatioOfLog
    (zero_lt_one.trans_le (hd i)) (zero_lt_one.trans_le (hd j)) (norm_nonneg _)
    hp (hl i j hij) (he i j hij)) hy

end QG.Spectral
