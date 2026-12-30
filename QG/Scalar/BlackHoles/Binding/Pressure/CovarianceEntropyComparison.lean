import QG.Scalar.BlackHoles.Binding.Pressure.GeometricRanks
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Entropy comparison for the first modes in `sp:IV:rapid-rank`. -/

noncomputable section

open Filter Set
open scoped BigOperators

namespace QG.Scalar.Binding.CovarianceEntropyComparison

open Records

/-- Bosonic entropy of the geometric occupation law as a function of its mean. -/
def geometricEntropyOfMean (x : ℝ) : ℝ :=
  (1 + x) * Real.log (1 + x) - x * Real.log x

@[simp] theorem geometricEntropyOfMean_zero : geometricEntropyOfMean 0 = 0 := by
  simp [geometricEntropyOfMean]

/-- The geometric survival parameter associated with a nonnegative mean is admissible. -/
theorem geometricParameterOfMean_mem_Ico {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ∈ Ico (0 : ℝ) 1 :=
  ⟨div_nonneg hx (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- The mean formula agrees with the occupation entropy, including the vacuum. -/
theorem geometricOccupationEntropy_eq_ofMean {x : ℝ} (hx : 0 ≤ x) :
    geometricOccupationEntropy (x / (1 + x)) = geometricEntropyOfMean x := by
  rcases hx.eq_or_lt with hzero | hx
  · simp [← hzero, geometricOccupationEntropy]
  have hd : 0 < 1 + x := by positivity
  have hgap : 1 - x / (1 + x) = (1 + x)⁻¹ := by
    field_simp
    ring
  rw [geometricOccupationEntropy, hgap, Real.log_inv, div_inv_eq_mul,
    div_mul_cancel₀ _ hd.ne', Real.log_div hx.ne' hd.ne']
  unfold geometricEntropyOfMean
  ring

private theorem continuous_geometricEntropyOfMean : Continuous geometricEntropyOfMean :=
  (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).sub Real.continuous_mul_log

private theorem hasDerivAt_geometricEntropyOfMean {x : ℝ} (hx : 0 < x) :
    HasDerivAt geometricEntropyOfMean (Real.log (1 + x) - Real.log x) x := by
  have h := ((Real.hasDerivAt_mul_log (x := 1 + x) (by positivity : 1 + x ≠ 0)).comp x
    ((hasDerivAt_id x).const_add 1)).sub (Real.hasDerivAt_mul_log hx.ne')
  convert h using 1
  · rfl
  · ring

private theorem deriv_geometricEntropyOfMean {x : ℝ} (hx : 0 < x) :
    deriv geometricEntropyOfMean x = Real.log (1 + x⁻¹) := by
  rw [(hasDerivAt_geometricEntropyOfMean hx).deriv,
    show 1 + x⁻¹ = (1 + x) / x by field_simp; ring,
    Real.log_div (by positivity) hx.ne']

private theorem differentiableOn_geometricEntropyOfMean :
    DifferentiableOn ℝ geometricEntropyOfMean (interior (Ici 0)) := by
  intro x hx
  rw [interior_Ici] at hx
  exact (hasDerivAt_geometricEntropyOfMean hx).differentiableAt.differentiableWithinAt

private theorem monotoneOn_geometricEntropyOfMean : MonotoneOn geometricEntropyOfMean (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) continuous_geometricEntropyOfMean.continuousOn
    differentiableOn_geometricEntropyOfMean fun x hx => ?_
  rw [interior_Ici] at hx
  change 0 < x at hx
  rw [deriv_geometricEntropyOfMean hx]
  exact Real.log_nonneg (by have := inv_nonneg.mpr hx.le; linarith)

private theorem concaveOn_geometricEntropyOfMean : ConcaveOn ℝ (Ici 0) geometricEntropyOfMean := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    continuous_geometricEntropyOfMean.continuousOn differentiableOn_geometricEntropyOfMean ?_
  intro x hx y hy hxy
  rw [interior_Ici] at hx hy
  change 0 < x at hx
  change 0 < y at hy
  rw [deriv_geometricEntropyOfMean hx, deriv_geometricEntropyOfMean hy]
  exact Real.log_le_log (by positivity) (add_le_add_right (inv_anti₀ hx hxy) 1)

private theorem geometricEntropyOfMean_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    geometricEntropyOfMean (x + y) ≤ geometricEntropyOfMean x + geometricEntropyOfMean y := by
  rcases (add_nonneg hx hy).eq_or_lt with hzero | hpos
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0]
  let a := x / (x + y)
  let b := y / (x + y)
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, div_self hpos.ne']
  have ha : 0 ≤ a := div_nonneg hx hpos.le
  have hb : 0 ≤ b := div_nonneg hy hpos.le
  have hax : a * (x + y) = x := div_mul_cancel₀ _ hpos.ne'
  have hby : b * (x + y) = y := div_mul_cancel₀ _ hpos.ne'
  have h1 := concaveOn_geometricEntropyOfMean.2 (show x + y ∈ Ici 0 from hpos.le)
    (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) ha hb hab
  have h2 := concaveOn_geometricEntropyOfMean.2 (show x + y ∈ Ici 0 from hpos.le)
    (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) hb ha (by rwa [add_comm])
  simp only [smul_eq_mul, mul_zero, add_zero, geometricEntropyOfMean_zero, hax, hby] at h1 h2
  rw [← one_mul (geometricEntropyOfMean (x + y)), ← hab, add_mul]
  exact add_le_add h1 h2

private theorem log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * √x := by
  have hs : 0 < 1 + √x := by positivity
  calc
    _ ≤ Real.log ((1 + √x) ^ 2) := Real.log_le_log (by positivity)
      (by nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x])
    _ = 2 * Real.log (1 + √x) := by rw [pow_two, Real.log_mul hs.ne' hs.ne']; ring
    _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos hs]

private theorem geometricEntropyOfMean_le_four_sqrt {x : ℝ} (hx : 0 ≤ x) :
    geometricEntropyOfMean x ≤ 4 * √x := by
  rcases hx.eq_or_lt with hzero | hx
  · simp [← hzero]
  have hrewrite : 1 + x⁻¹ = (1 + x) / x := by field_simp; ring
  have hs : x * √x⁻¹ = √x := by
    rw [Real.sqrt_inv, ← div_eq_mul_inv]
    exact (div_eq_iff (Real.sqrt_pos.2 hx).ne').mpr (Real.mul_self_sqrt hx.le).symm
  calc
    _ = Real.log (1 + x) + x * Real.log (1 + x⁻¹) := by
      rw [geometricEntropyOfMean, hrewrite, Real.log_div (by positivity) hx.ne']
      ring
    _ ≤ 2 * √x + x * (2 * √x⁻¹) := add_le_add (log_one_add_le_two_sqrt hx.le)
      (mul_le_mul_of_nonneg_left (log_one_add_le_two_sqrt (inv_nonneg.mpr hx.le)) hx.le)
    _ = _ := by rw [mul_left_comm x, hs]; ring

/-- A one-sided square-root modulus for the entropy loss of two nonnegative means. -/
theorem geometricEntropyOfMean_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    geometricEntropyOfMean x - geometricEntropyOfMean y ≤ 4 * √(max (x - y) 0) := by
  by_cases h : x ≤ y
  · have hm := monotoneOn_geometricEntropyOfMean hx hy h
    exact (sub_nonpos.mpr hm).trans (by positivity)
  · have hgap := sub_nonneg.mpr (le_of_not_ge h)
    have hs := geometricEntropyOfMean_add_le hy hgap
    rw [add_sub_cancel] at hs
    rw [max_eq_left hgap]
    exact (sub_le_iff_le_add'.mpr hs).trans (geometricEntropyOfMean_le_four_sqrt hgap)

/-- The summed entropy loss is at most four times the square root of the product of the
mode count and the total one-sided mean deficit. -/
theorem sum_geometricEntropyOfMean_sub_le {m : ℕ} (reference means : Fin m → ℝ)
    (href : ∀ i, 0 ≤ reference i) (hmeans : ∀ i, 0 ≤ means i) :
    (∑ i, geometricEntropyOfMean (reference i)) -
        (∑ i, geometricEntropyOfMean (means i)) ≤
      4 * √((m : ℝ) * ∑ i, max (reference i - means i) 0) := by
  rw [← Finset.sum_sub_distrib]
  have h := Real.sum_sqrt_mul_sqrt_le (s := Finset.univ)
    (f := fun _ : Fin m => (1 : ℝ)) (g := fun i => max (reference i - means i) 0)
    (fun _ => zero_le_one) (fun _ => le_max_right _ _)
  calc
    _ ≤ ∑ i, 4 * √(max (reference i - means i) 0) :=
      Finset.sum_le_sum fun i _ => geometricEntropyOfMean_sub_le (href i) (hmeans i)
    _ ≤ _ := by
      rw [← Finset.mul_sum, Real.sqrt_mul (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by simpa using h) (by norm_num)

/-- The finite quantitative comparison in the product-entropy convention used by the rank
and lower-tail bounds. -/
theorem geometricProductEntropy_lower_of_deficit {m : ℕ} (reference means : Fin m → ℝ)
    (href : ∀ i, 0 ≤ reference i) (hmeans : ∀ i, 0 ≤ means i) :
    (∑ i, geometricEntropyOfMean (reference i)) -
        4 * √((m : ℝ) * ∑ i, max (reference i - means i) 0) ≤
      geometricProductEntropy (fun i => means i / (1 + means i)) := by
  rw [geometricProductEntropy]
  simp_rw [geometricOccupationEntropy_eq_ofMean (hmeans _)]
  linarith [sum_geometricEntropyOfMean_sub_le reference means href hmeans]

/-- A uniform `o(R²)` bound on the one-sided mean deficit yields a uniform `o(R²)`
entropy loss when the mode count is bounded by `C * R²`. The labels and list lengths
may both vary with `R`. -/
theorem eventually_geometricProductEntropy_lower {L : ℝ → Type*}
    (m : ∀ R, L R → ℕ) (reference means : ∀ R (label : L R), Fin (m R label) → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hdata : ∀ᶠ R in atTop, ∀ label : L R,
      (m R label : ℝ) ≤ C * R ^ 2 ∧
        (∀ i, 0 ≤ reference R label i) ∧ (∀ i, 0 ≤ means R label i))
    (hdeficit : ∀ η > 0, ∀ᶠ R in atTop, ∀ label : L R,
      (∑ i, max (reference R label i - means R label i) 0) ≤ η * R ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ label : L R,
      (∑ i, geometricEntropyOfMean (reference R label i)) - ε * R ^ 2 ≤
        geometricProductEntropy (fun i => means R label i / (1 + means R label i)) := by
  let η := (ε / 4) ^ 2 / (C + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hcoef : C * η ≤ (ε / 4) ^ 2 := by
    calc
      _ ≤ (C + 1) * η := by gcongr; linarith
      _ = _ := by dsimp [η]; rw [mul_div_cancel₀ _ (by positivity : C + 1 ≠ 0)]
  filter_upwards [hdata, hdeficit η hη] with R hdataR hdeficitR
  intro label
  obtain ⟨hcount, href, hmeans⟩ := hdataR label
  have hprod :
      (m R label : ℝ) * (∑ i, max (reference R label i - means R label i) 0) ≤
        ((ε / 4) * R ^ 2) ^ 2 := by
    calc
      _ ≤ (C * R ^ 2) * (η * R ^ 2) :=
        mul_le_mul hcount (hdeficitR label) (Finset.sum_nonneg fun _ _ => le_max_right _ _)
          (by positivity)
      _ = (C * η) * (R ^ 2) ^ 2 := by ring
      _ ≤ (ε / 4) ^ 2 * (R ^ 2) ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
      _ = _ := by ring
  have hs : 4 * √((m R label : ℝ) * (∑ i, max (reference R label i - means R label i) 0))
      ≤ ε * R ^ 2 := by
    calc
      _ ≤ 4 * √(((ε / 4) * R ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by norm_num)
      _ = _ := by rw [Real.sqrt_sq (by positivity)]; ring
  exact (sub_le_sub_left hs _).trans
    (geometricProductEntropy_lower_of_deficit (reference R label) (means R label) href hmeans)

end QG.Scalar.Binding.CovarianceEntropyComparison
