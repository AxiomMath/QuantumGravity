import QG.Scalar.Fields.Occupation.GuardDiagonals
import QG.Scalar.Fields.Operators.PlateauFit

/-! The cut free term of the regular energy fit on the installed sectors. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel BH Boson Recognition

open private measurable_sumEnergy frequency_nonneg from QG.Scalar.Fields.Occupation.Rounding

private def regularFitFreeObservable (c : Constants) (band scale : ℝ) (taper : ℝ → ℝ)
    (htaper : Measurable taper) : ShellObservable (ℝ × ℝ) where
  value n k := ((activeObservable c band scale).value n k,
    sumEnergy c k (fun u => (u / scale) * taper u ^ 2))
  measurable n := (activeObservable c band scale).measurable n |>.prodMk
    (measurable_sumEnergy c ((measurable_id.div_const scale).mul (htaper.pow_const 2)))
  perm n σ k := by
    refine Prod.ext ((activeObservable c band scale).perm n σ k) ?_
    change sumEnergy c (k ∘ σ) (fun u => (u / scale) * taper u ^ 2) =
      sumEnergy c k (fun u => (u / scale) * taper u ^ 2)
    simp only [sumEnergy, Function.comp_apply]
    exact Equiv.sum_comp σ fun i => (frequency c (k i) / scale) * taper (frequency c (k i)) ^ 2

private def regularFitFreeSymbol (b : Plateau) (j : ℕ) (z : ℝ × ℝ) : ℂ :=
  (((1 - b.taper j z.1) ^ 2 * min (2 * b.edge j) (max 0 z.2) : ℝ) : ℂ)

private theorem regularFitFreeSymbol_borel (b : Plateau) (j : ℕ) :
    IsBoundedBorel (regularFitFreeSymbol b j) := by
  have ht : Measurable (fun z : ℝ × ℝ => b.taper j z.1) :=
    ((b.smooth j).2.2.1 0).continuous.measurable.comp measurable_fst
  have hpos := (b.smooth j).1
  refine ⟨((measurable_const.sub ht).pow_const 2 |>.mul
    (measurable_const.min (measurable_const.max measurable_snd))).complex_ofReal,
    2 * b.edge j, fun z => ?_⟩
  have hq : 0 ≤ min (2 * b.edge j) (max 0 z.2) := le_min (by positivity) (le_max_left _ _)
  have hp := step_bounds (b.smooth j).2 z.1
  rw [regularFitFreeSymbol, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hq)]
  exact (mul_le_of_le_one_left hq (pow_le_one₀ (sub_nonneg.mpr hp.2) (sub_le_self _ hp.1))).trans
    (min_le_left _ _)

/-- The active-energy-cut quadratic free term. The bounded joint multiplier
represents the shell symbol exactly when its free one-leg term is dominated by
its active-energy one-leg term. -/
def regularCoherentFitFree {H : Hilbert} (S : Sectors H) (c : Constants) (band scale : ℝ)
    (h : ℝ → ℝ) (hh : Measurable h) (b : Plateau) (j : ℕ) : Op H :=
  ((regularFitFreeObservable c band scale h hh).spectral S).bounded (regularFitFreeSymbol b j)

theorem regularCoherentFitFree_selfAdjoint {H : Hilbert} (S : Sectors H) (c : Constants)
    (band scale : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (b : Plateau) (j : ℕ) :
    IsSelfAdjoint (regularCoherentFitFree S c band scale h hh b j) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', regularCoherentFitFree,
    boundedAdj _ (regularFitFreeSymbol_borel b j)]
  congr 1
  funext z
  exact Complex.conj_ofReal _

/-- Exact active cutoff and free tapered energy on each sector of the original carrier. -/
theorem regularCoherentFitFree_wave {H : Hilbert} (S : Sectors H) (c : Constants)
    (band scale : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (b : Plateau) (j n : ℕ) (v : H.E)
    (hnonneg : ∀ k : Space3, 0 ≤ (frequency c k / scale) * h (frequency c k) ^ 2)
    (hdom : ∀ k : Space3, (frequency c k / scale) * h (frequency c k) ^ 2 ≤
      scaledEdge band scale (frequency c k)) :
    ∀ᵐ k ∂volume, S.wave n (regularCoherentFitFree S c band scale h hh b j v) k =
      Complex.ofReal ((1 - b.taper j (sumEnergy c k (scaledEdge band scale))) ^ 2 *
        sumEnergy c k (fun u => (u / scale) * h u ^ 2)) • S.wave n v k := by
  filter_upwards [(regularFitFreeObservable c band scale h hh).spectral_bounded S
    (regularFitFreeSymbol_borel b j) n v] with k hk
  rw [regularCoherentFitFree, hk]
  congr 1
  let u := sumEnergy c k (scaledEdge band scale)
  let q := sumEnergy c k (fun u => (u / scale) * h u ^ 2)
  change (((1 - b.taper j u) ^ 2 * min (2 * b.edge j) (max 0 q) : ℝ) : ℂ) = _
  have hq : 0 ≤ q := Finset.sum_nonneg fun i _ => hnonneg (k i)
  have hqu : q ≤ u := Finset.sum_le_sum fun i _ => hdom (k i)
  by_cases hu : u ≤ 2 * b.edge j
  · rw [max_eq_right hq, min_eq_right (hqu.trans hu)]
  · rw [(b.smooth j).2.2.2.2.2 _ (le_of_not_ge hu)]
    simp


/-- A unit taper supported inside the active band supplies both domination
conditions of the exact sector formula. -/
theorem regularCoherentFitFree_leg_bounds (c : Constants) {band scale : ℝ} (hscale : 0 < scale)
    (h : ℝ → ℝ) (hunit : ∀ u, 0 ≤ h u ∧ h u ≤ 1)
    (hband : ∀ u, band ^ 2 < scale * u → h u = 0) (k : Space3) :
    0 ≤ (frequency c k / scale) * h (frequency c k) ^ 2 ∧
    (frequency c k / scale) * h (frequency c k) ^ 2 ≤ scaledEdge band scale (frequency c k) := by
  have hq := div_nonneg (frequency_nonneg c k) hscale.le
  refine ⟨mul_nonneg hq (sq_nonneg _), ?_⟩
  unfold scaledEdge
  split_ifs with hk
  · exact mul_le_of_le_one_right hq (pow_le_one₀ (hunit _).1 (hunit _).2)
  · rw [hband _ (lt_of_not_ge hk), zero_pow (by decide), mul_zero]


/-- The common active spectrum makes the narrow sandwich of the wide free
term exactly the narrowly cutoff free term. -/
theorem regularCoherentFitFree_narrow {H : Hilbert} (S : Sectors H) (c : Constants)
    (band scale : ℝ) (h : ℝ → ℝ) (hh : Measurable h) (small wide : Plateau) (j : ℕ)
    (hedge : 2 * small.edge j ≤ wide.edge j)
    (hnonneg : ∀ k : Space3, 0 ≤ (frequency c k / scale) * h (frequency c k) ^ 2)
    (hdom : ∀ k : Space3, (frequency c k / scale) * h (frequency c k) ^ 2 ≤
      scaledEdge band scale (frequency c k)) :
    let T := small.window ((activeObservable c band scale).spectral S) j 1
    T * regularCoherentFitFree S c band scale h hh wide j * T =
      regularCoherentFitFree S c band scale h hh small j := by
  let D := activeObservable c band scale
  let T := small.window (D.spectral S) j 1
  let Q := regularCoherentFitFree S c band scale h hh wide j
  apply ContinuousLinearMap.ext
  intro v
  apply S.ext
  intro n
  have hT (w : H.E) : ∀ᵐ k ∂volume, S.wave n (T w) k =
      Complex.ofReal (1 - small.taper j (D.value n k)) • S.wave n w k := by
    simpa only [T, Plateau.window, div_one] using
      D.spectral_bounded S (plateauWindow_borel small j 1) n w
  change S.wave n (T (Q (T v))) =ᵐ[volume] _
  filter_upwards [hT (Q (T v)), hT v,
    regularCoherentFitFree_wave S c band scale h hh wide j n (T v) hnonneg hdom,
    regularCoherentFitFree_wave S c band scale h hh small j n v hnonneg hdom]
    with k hu hv hw hs
  rw [hu, show S.wave n (Q (T v)) k = _ from hw, hv, hs, smul_smul, smul_smul]
  let a := D.value n k
  let e := sumEnergy c k (fun u => (u / scale) * h u ^ 2)
  change (Complex.ofReal (1 - small.taper j a) *
      Complex.ofReal ((1 - wide.taper j a) ^ 2 * e) *
      Complex.ofReal (1 - small.taper j a)) • S.wave n v k =
      Complex.ofReal ((1 - small.taper j a) ^ 2 * e) • S.wave n v k
  congr 1
  by_cases ha : a ≤ wide.edge j
  · simp only [(wide.smooth j).2.2.2.2.1 a ha, sub_zero, one_pow, one_mul,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · have ha' := hedge.trans (le_of_not_ge ha)
    simp [(small.smooth j).2.2.2.2.2 a ha']

end QG.Scalar.Fields
