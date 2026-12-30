import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Variance transport from the original stationary prefix law to the
continuous projected variance of Volume V, `sp:V:walk-drift` and
`sp:V:noisesig`. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Scalar.Microscopic
open QG.ScalarModel.BH.IdleLaw (Mesh Gates spacing)
open scoped BigOperators Classical Topology

namespace QG.Scalar.Evaporation.AutonomousScoreVariance

open TerminalWalkScore AutonomousMomentTransport AutonomousMomentBudget AutonomousScoreTransport
open private levelAt_stationary sourceLevel expectation_const from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private expectation_mul expectation_plus_const from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
open private expectation_mono_paths expectation_add expectation_sum rowNorm_pullback_le rowPair_abs_le
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousScoreTransport

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

local instance wordPathMeasurableSpace (n : ℕ) : MeasurableSpace (WordPath n) := ⊤

/-- Contraction with the covariance, retaining both mixed entries. -/
def covariancePair (r p : Fin 2 → ℝ) (S : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ i, ∑ k, r i * S i k * p k

def covarianceForm (r : Fin 2 → ℝ) (S : Fin 2 → Fin 2 → ℝ) : ℝ := covariancePair r r S

private theorem covariancePair_abs_le (r p : Fin 2 → ℝ) (S : Fin 2 → Fin 2 → ℝ)
    {B : ℝ} (hS : ∀ i k, |S i k| ≤ B) : |covariancePair r p S| ≤ rowNorm r * rowNorm p * B := by
  unfold covariancePair
  calc
    _ ≤ ∑ i : Fin 2, ∑ k : Fin 2, |r i * S i k * p k| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin 2, ∑ k : Fin 2, |r i| * B * |p k| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hS i k) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by
      simp only [Fin.sum_univ_two, rowNorm, Fin.isValue]
      ring

/-- An entrywise covariance estimate transfers to its projected quadratic form. -/
theorem covarianceForm_diff_le (r : Fin 2 → ℝ) (S T : Fin 2 → Fin 2 → ℝ)
    {B : ℝ} (h : ∀ i k, |S i k - T i k| ≤ B) :
    |covarianceForm r S - covarianceForm r T| ≤ rowNorm r ^ 2 * B := by
  have hdiff : covarianceForm r S - covarianceForm r T = covariancePair r r (fun i k => S i k - T i k) := by
    unfold covarianceForm covariancePair
    simp only [Fin.sum_univ_two, Fin.isValue]
    ring
  rw [hdiff, pow_two]
  exact covariancePair_abs_le r r _ h

private theorem covarianceForm_abs_le (r : Fin 2 → ℝ) (S : Fin 2 → Fin 2 → ℝ) {B : ℝ}
    (h : ∀ i k, |S i k| ≤ B) : |covarianceForm r S| ≤ rowNorm r ^ 2 * B := by
  rw [pow_two]
  exact covariancePair_abs_le r r S h

/-- The row error is charged in the norm dual to an entrywise bound. -/
theorem covarianceForm_row_diff_le (r p : Fin 2 → ℝ) (S : Fin 2 → Fin 2 → ℝ)
    {B : ℝ} (hS : ∀ i k, |S i k| ≤ B) :
    |covarianceForm r S - covarianceForm p S| ≤
      (rowNorm r + rowNorm p) * rowNorm (r - p) * B := by
  have hdiff : covarianceForm r S - covarianceForm p S =
      covariancePair (r - p) r S + covariancePair p (r - p) S := by
    unfold covarianceForm covariancePair
    simp only [Fin.sum_univ_two, Fin.isValue, Pi.sub_apply]
    ring
  rw [hdiff]
  exact (abs_add_le _ _).trans ((add_le_add (covariancePair_abs_le _ _ _ hS)
    (covariancePair_abs_le _ _ _ hS)).trans_eq (by ring))

private theorem covarianceForm_smul (r : Fin 2 → ℝ) (a : ℝ) (S : Fin 2 → Fin 2 → ℝ) :
    covarianceForm r (fun i k => a * S i k) = a * covarianceForm r S := by
  unfold covarianceForm covariancePair
  simp only [Fin.sum_univ_two, Fin.isValue]
  ring

/-- The signed mass debit of `increment` has energy units. In the
unscaled covariance of Volume V its mass component is multiplied by `R`. -/
def scaledContactCovariance (g : Gates F d) (R : ℝ) (l : ℕ) (i k : Fin 2) : ℝ :=
  (if i = 0 then R else 1) * (if k = 0 then R else 1) * covariance g l i k

/-- Conditional variance of the actual transported innovation. It is the
mixed quadratic form in the post-contact row divided by `R²`. -/
theorem scoreInnovation_variance_eq (g : Gates F d) {R : ℝ} (hR : 0 < R)
    (L : ℝ) (ref D : ℕ → Fin 2 → ℝ) (n j l : ℕ) :
    let r := backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1)
    transitionMean g l (fun w => projectedInnovation g (scoreInnovationRow d R L ref D n j) l w ^ 2) =
      covarianceForm r (scaledContactCovariance g R l) / R ^ 2 := by
  rw [projectedInnovation_variance]
  unfold scoreInnovationRow covarianceForm covariancePair scaledContactCovariance
  simp only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false, mul_one, one_mul]
  field_simp [hR.ne']
  ring

/-- The scalar conditional second moment comes from the same original
prefix filtration and path measure as the two mixed covariance entries. -/
theorem condExp_projectedIncrement_sq (H : StationaryDomain d) (g : Gates F d) {n j m : ℕ}
    (hm : m ∈ stationaryUsed d) (hj : j < n) (row : ℕ → Fin 2 → ℝ) :
    (fun w => transitionMean g (levelAt m hj.le w)
      (fun a => projectedInnovation g (row j) (levelAt m hj.le w) a ^ 2)) =ᵐ[walkMeasure g n m]
      (walkMeasure g n m)[(fun w => projectedIncrement g row n m j w ^ 2) |
        prefixFiltration n ⟨j, Nat.lt_succ_of_lt hj⟩] := by
  simpa only [projectedIncrement, dite_eq_left hj, levelAt] using
    condExp_next H g hm hj (fun p a => projectedInnovation g (row j) (terminalLevel j m p) a ^ 2)

/-- Predictable sum of the exact conditional variances on the original path. -/
def scoreBracket (g : Gates F d) (row : ℕ → Fin 2 → ℝ) (n m : ℕ) (w : WordPath n) : ℝ :=
  ∑ j ∈ Finset.range n,
    transitionMean g (sourceLevel m j w) (fun a => projectedInnovation g (row j) (sourceLevel m j w) a ^ 2)

/-- The deterministic covariance of a single step on the reference path.
The covariance rate is `S₀` of Volume V and time advances by `L/R²`. -/
def scoreVarianceStep (d : Mesh s) (R L : ℝ) (ref D : ℕ → Fin 2 → ℝ)
    (S : ℝ → Fin 2 → Fin 2 → ℝ) (n j : ℕ) : ℝ :=
  let a := L / R ^ 2
  let r := backwardRow a D (terminalScoreRow d (ref n 0)) n (j + 1)
  a * covarianceForm r (S (ref j 0))

/-- The integrated `L¹` covariance budget controls the entire path bracket. -/
theorem scoreBracket_l1_le_integrated (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) (row : ℕ → Fin 2 → ℝ) (v : ℕ → ℝ) :
    (∫ w, |scoreBracket g row n m w - ∑ j ∈ Finset.range n, v j| ∂walkMeasure g n m) ≤
      integratedVarianceError H g row n m v := by
  rw [integral_walkMeasure H g n m hm]
  unfold integratedVarianceError
  rw [← expectation_sum]
  apply expectation_mono_paths H g hm
  intro w _
  unfold scoreBracket
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- Integrated absolute normalized mass deviation at the contact sources. -/
def massAbsSum (H : StationaryDomain d) (g : Gates F d) (R : ℝ) (ref : ℕ → Fin 2 → ℝ)
    (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, expectation H g n m (fun w => |scaledLevel s R (sourceLevel m j w) - ref j 0|)

/-- A second-moment estimate on the original walk supplies the sum of
mean absolute deviations. Taking `η = 1/R` gives the fluctuation scale. -/
theorem massAbsSum_le_massSquareSum (H : StationaryDomain d) (g : Gates F d) (R : ℝ)
    (ref : ℕ → Fin 2 → ℝ) (n m : ℕ) (hm : m ∈ stationaryUsed d) {η : ℝ} (hη : 0 < η) :
    massAbsSum H g R ref n m ≤ (n : ℝ) * (η / 2) + massSquareSum H g R ref n m / (2 * η) := by
  have hc : (∑ _j ∈ Finset.range n, η / 2) = (n : ℝ) * (η / 2) := by simp
  rw [← hc]
  unfold massAbsSum massSquareSum
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_comm (expectation H g n m _) ((2 * η)⁻¹), ← expectation_mul,
    ← expectation_plus_const H g n m hm]
  apply expectation_mono_paths H g hm
  intro w _
  let x := scaledLevel s R (sourceLevel m j w) - ref j 0
  change |x| ≤ η * 2⁻¹ + (2 * η)⁻¹ * x ^ 2
  rw [← sq_abs x]
  have h : 0 < 2 * η := by positivity
  have hh : |x| ≤ (η ^ 2 + |x| ^ 2) / (2 * η) :=
    (le_div_iff₀ h).mpr (by nlinarith only [sq_nonneg (|x| - η)])
  refine hh.trans_eq ?_
  field_simp [hη.ne']

/-- The accumulated replacement of the actual conditional covariances by
reference covariances takes place in `L¹` on the same stationary path.
`local` and `outside` bound entries in the unscaled coordinates of
`sp:V:statmom`. The compact-exit probability is the actual path probability. -/
theorem scoreIntegratedVarianceError_le (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) {R L T E C : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (ref D : ℕ → Fin 2 → ℝ) (S : ℝ → Fin 2 → Fin 2 → ℝ) (J : Set ℝ) (outside : ℕ → ℝ)
    (houtside₀ : ∀ j < n, 0 ≤ outside j)
    (hrow : ∀ j < n, rowNorm (backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1)) ≤ T)
    (hlocal : ∀ l ≤ m, l ∈ stationaryUsed d → scaledLevel s R l ∈ J → ∀ i k,
      |scaledContactCovariance g R l i k - L * S (scaledLevel s R l) i k| ≤ E)
    (hS : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d → scaledLevel s R l ∈ J → ∀ i k,
      |S (scaledLevel s R l) i k - S (ref j 0) i k| ≤ C * |scaledLevel s R l - ref j 0|)
    (houtside : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d → scaledLevel s R l ∉ J → ∀ i k,
      |scaledContactCovariance g R l i k - L * S (ref j 0) i k| ≤ outside j) :
    integratedVarianceError H g (scoreInnovationRow d R L ref D n) n m
        (scoreVarianceStep d R L ref D S n) ≤
      (T ^ 2 / R ^ 2) * ((n : ℝ) * E + (L * C) * massAbsSum H g R ref n m +
        (∑ j ∈ Finset.range n, outside j) * compactExitMass H g R J n m) := by
  let exit (w : WordPath n) : ℝ := if compactExit s R J n m w then 1 else 0
  let dist (j : ℕ) (w : WordPath n) : ℝ := |scaledLevel s R (sourceLevel m j w) - ref j 0|
  let bound (j : ℕ) (w : WordPath n) : ℝ := E + (L * C) * dist j w + outside j * exit w
  have hpoint (w : WordPath n) (hw : 0 < pathWeight g n m w) (j : ℕ) (hj : j < n) :
      |transitionMean g (sourceLevel m j w)
        (fun a => projectedInnovation g (scoreInnovationRow d R L ref D n j) (sourceLevel m j w) a ^ 2) -
          scoreVarianceStep d R L ref D S n j| ≤ (T ^ 2 / R ^ 2) * bound j w := by
    let r := backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1)
    let l := levelAt m hj.le w
    let y := scaledLevel s R l
    have hl := levelAt_stationary H g hm hj.le hw
    have hdist : dist j w = |y - ref j 0| := by unfold dist sourceLevel; rw [dite_eq_left hj]
    have hbd (i k : Fin 2) : |scaledContactCovariance g R l i k - L * S (ref j 0) i k| ≤ bound j w := by
      have hexit : 0 ≤ exit w := by unfold exit; split <;> norm_num
      by_cases hy : y ∈ J
      · have heq : scaledContactCovariance g R l i k - L * S (ref j 0) i k =
            (scaledContactCovariance g R l i k - L * S y i k) + L * (S y i k - S (ref j 0) i k) := by ring
        rw [heq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hL]
        exact (add_le_add (hlocal l hl.2 hl.1 hy i k)
          (mul_le_mul_of_nonneg_left (hS j hj l hl.2 hl.1 hy i k) hL)).trans (by
            unfold bound
            rw [hdist, mul_assoc]
            exact le_add_of_nonneg_right (mul_nonneg (houtside₀ j hj) hexit))
      · have hexit' : exit w = 1 := by unfold exit; exact ite_eq_left ⟨j, hj, hy⟩
        refine (houtside j hj l hl.2 hl.1 hy i k).trans ?_
        unfold bound
        rw [hexit', mul_one]
        exact le_add_of_nonneg_left (add_nonneg hE (mul_nonneg (mul_nonneg hL hC) (abs_nonneg _)))
    have hnonneg : 0 ≤ bound j w := (abs_nonneg _).trans (hbd 0 0)
    have hR₂ := sq_nonneg R
    have hn : 0 ≤ rowNorm r := by unfold rowNorm; positivity
    have hcap := pow_le_pow_left₀ hn (hrow j hj) 2
    have hv : transitionMean g (sourceLevel m j w)
        (fun a => projectedInnovation g (scoreInnovationRow d R L ref D n j) (sourceLevel m j w) a ^ 2) -
          scoreVarianceStep d R L ref D S n j =
        (covarianceForm r (scaledContactCovariance g R l) -
          covarianceForm r (fun i k => L * S (ref j 0) i k)) / R ^ 2 := by
      rw [scoreInnovation_variance_eq g hR, covarianceForm_smul]
      unfold scoreVarianceStep sourceLevel
      rw [dite_eq_left hj]
      ring
    rw [hv, abs_div, abs_of_nonneg hR₂]
    refine (div_le_div_of_nonneg_right (covarianceForm_diff_le r _ _ hbd) hR₂).trans ?_
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcap hnonneg) hR₂).trans_eq (by ring)
  have hsum : (∑ j ∈ Finset.range n, expectation H g n m (bound j)) =
      (n : ℝ) * E + (L * C) * massAbsSum H g R ref n m +
        (∑ j ∈ Finset.range n, outside j) * compactExitMass H g R J n m := by
    have hh (j : ℕ) : expectation H g n m (bound j) =
        E + (L * C) * expectation H g n m (dist j) + outside j * compactExitMass H g R J n m := by
      unfold bound
      rw [expectation_add, expectation_plus_const H g n m hm, expectation_mul, expectation_mul]
      rfl
    simp_rw [hh, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (L * C), ← Finset.sum_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rfl
  unfold integratedVarianceError
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  rw [← expectation_mul]
  apply expectation_mono_paths H g hm
  exact fun w hw => hpoint w hw j (Finset.mem_range.mp hj)

/-- The bulk terms in the stationary covariance replacement have the
orders `L³/R²` and `1/R` on a bounded time interval. -/
theorem covarianceCharges_le_rates (n : ℕ) {R L K E C Q Ccov Cmass : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (hC : 0 ≤ C) (hCcov : 0 ≤ Ccov) (hCmass : 0 ≤ Cmass)
    (hcount : (n : ℝ) * L ≤ K * R ^ 2) (hE : E ≤ Ccov * L ^ 4 / R ^ 2)
    (hQ : Q ≤ (n : ℝ) * Cmass / R) :
    ((n : ℝ) * E + L * C * Q) / R ^ 2 ≤ K * (Ccov * L ^ 3 / R ^ 2 + C * Cmass / R) := by
  calc
    _ ≤ ((n : ℝ) * (Ccov * L ^ 4 / R ^ 2) + L * C * ((n : ℝ) * Cmass / R)) / R ^ 2 :=
      div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hQ (mul_nonneg hL hC))) (sq_nonneg R)
    _ = ((n : ℝ) * L) * (Ccov * L ^ 3 / R ^ 4 + C * Cmass / R ^ 3) := by field_simp
    _ ≤ (K * R ^ 2) * (Ccov * L ^ 3 / R ^ 4 + C * Cmass / R ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by field_simp

/-- The continuous dual score row `ℓ G`, with `F₀ = -f` and `F₁ = g₀`.
The terminal mass and the source mass are kept as distinct arguments. -/
def continuousScoreRow (Fdrift : ℝ → Fin 2 → ℝ) (ℓ : Fin 2 → ℝ) (terminal x : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then
    (ℓ 0 * Fdrift terminal 0 + ℓ 1 * (Fdrift terminal 1 - Fdrift x 1)) / Fdrift x 0
  else ℓ 1

@[simp] theorem continuousScoreRow_one (Fdrift : ℝ → Fin 2 → ℝ) (ℓ : Fin 2 → ℝ) (terminal x : ℝ) :
    continuousScoreRow Fdrift ℓ terminal x 1 = ℓ 1 := rfl

theorem continuousScoreRow_terminal (Fdrift : ℝ → Fin 2 → ℝ) (ℓ : Fin 2 → ℝ) (terminal : ℝ)
    (hn : Fdrift terminal 0 ≠ 0) : continuousScoreRow Fdrift ℓ terminal terminal = ℓ := by
  funext i
  fin_cases i
  · change (ℓ 0 * Fdrift terminal 0 + ℓ 1 * (Fdrift terminal 1 - Fdrift terminal 1)) /
      Fdrift terminal 0 = ℓ 0
    rw [sub_self, mul_zero, add_zero, mul_div_cancel_right₀ _ hn]
  · rfl

/-- The exact continuous row solves the backward equation along the
installed mass flow whenever the positive drift denominator is resolved. -/
theorem continuousScoreRow_hasDerivAt (Fdrift : ℝ → Fin 2 → ℝ) (ℓ D : Fin 2 → ℝ)
    (terminal : ℝ) (x : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (Fdrift (x t) 0) t)
    (hF : ∀ i, HasDerivAt (fun y => Fdrift y i) (D i) (x t)) (hn : Fdrift (x t) 0 ≠ 0) :
    HasDerivAt (fun u => continuousScoreRow Fdrift ℓ terminal (x u) 0)
      (-rowPair (continuousScoreRow Fdrift ℓ terminal (x t)) D) t := by
  let A := ℓ 0 * Fdrift terminal 0
  let B := Fdrift terminal 1
  let f (u : ℝ) := Fdrift (x u) 0
  let g (u : ℝ) := Fdrift (x u) 1
  have hf : HasDerivAt f (D 0 * f t) t := (hF 0).comp t hx
  have hg : HasDerivAt g (D 1 * f t) t := (hF 1).comp t hx
  have hnum : HasDerivAt (fun u => A + ℓ 1 * (B - g u)) (-(ℓ 1 * (D 1 * f t))) t := by
    have h := (hg.const_sub B).const_mul (ℓ 1) |>.const_add A
    simpa only [mul_neg] using h
  have hh := hnum.div hf hn
  convert hh using 1
  · rfl
  · unfold rowPair
    rw [continuousScoreRow_one]
    change -((A + ℓ 1 * (B - g t)) / f t * D 0 + ℓ 1 * D 1) = _
    have hf₀ : f t ≠ 0 := hn
    field_simp [hf₀]
    ring

/-- A different terminal reference mass changes exactly the first
coefficient of the terminal score row. -/
theorem terminalScoreRow_diff_norm (d : Mesh s) (x y : ℝ) :
    rowNorm (terminalScoreRow d x - terminalScoreRow d y) = 2 * d.rate * |x - y| := by
  have hr := d.allowed.2.2.2.2.1.1.le
  change |(-2 * d.rate * x) - (-2 * d.rate * y)| + |(1 : ℝ) - 1| = _
  rw [sub_self, abs_zero, add_zero, show (-2 * d.rate * x) - (-2 * d.rate * y) =
    -(2 * d.rate) * (x - y) by ring, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * d.rate)]

private theorem rowNorm_add_le (r p : Fin 2 → ℝ) : rowNorm (r + p) ≤ rowNorm r + rowNorm p := by
  simp only [rowNorm, Pi.add_apply]
  exact (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans_eq (by ring)

private theorem pullbackRow_sub (a : ℝ) (D r p : Fin 2 → ℝ) :
    pullbackRow a D r - pullbackRow a D p = pullbackRow a D (r - p) := by
  funext i
  fin_cases i
  · change (r 0 + a * rowPair r D) - (p 0 + a * rowPair p D) = (r 0 - p 0) + a * rowPair (r - p) D
    simp only [rowPair, Pi.sub_apply]
    ring
  · rfl

/-- Stability of the actual backward Euler row under a local consistency
error and a possible difference in the terminal mass row. -/
theorem backwardRow_error_le {a M ε : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (D p : ℕ → Fin 2 → ℝ) (ℓ : Fin 2 → ℝ) {n j : ℕ} (hj : j ≤ n)
    (hD : ∀ k < n, ∀ i, |D k i| ≤ M)
    (hstep : ∀ k < n, rowNorm (pullbackRow a (D k) (p (k + 1)) - p k) ≤ ε) :
    rowNorm (backwardRow a D ℓ n j - p j) ≤
      Real.exp (((n - j : ℕ) : ℝ) * (a * M)) * (rowNorm (ℓ - p n) + ((n - j : ℕ) : ℝ) * ε) := by
  let r := backwardRow a D ℓ n
  let E := rowNorm (ℓ - p n)
  have hE : 0 ≤ E := by unfold E rowNorm; positivity
  have hwise (k l : ℕ) (hkl : l + k = n) :
      rowNorm (r l - p l) ≤ Real.exp ((k : ℝ) * (a * M)) * (E + (k : ℝ) * ε) := by
    induction k generalizing l with
    | zero =>
      have hl : l = n := by omega
      simp [hl, r, E]
    | succ k ih =>
      have hl : l < n := by omega
      have heq : r l - p l = pullbackRow a (D l) (r (l + 1) - p (l + 1)) +
          (pullbackRow a (D l) (p (l + 1)) - p l) := by
        rw [← pullbackRow_sub, sub_add_sub_cancel]
        change backwardRow a D ℓ n l - p l = _
        rw [backwardRow_step a D ℓ hl]
      rw [heq]
      refine (rowNorm_add_le _ _).trans ((add_le_add
        (rowNorm_pullback_le ha (hD l hl) _) (hstep l hl)).trans ?_)
      have h₁ := mul_le_mul_of_nonneg_left (ih (l + 1) (by omega)) (by positivity : 0 ≤ 1 + a * M)
      have h₂ := mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (a * M)] :
        1 + a * M ≤ Real.exp (a * M)) (by positivity : 0 ≤ Real.exp ((k : ℝ) * (a * M)) * (E + (k : ℝ) * ε))
      have hprod : Real.exp (a * M) * Real.exp ((k : ℝ) * (a * M)) = Real.exp ((k + 1 : ℕ) * (a * M)) := by
        rw [← Real.exp_add, Nat.cast_succ]
        congr 1
        ring
      have hexp : 1 ≤ Real.exp ((k + 1 : ℕ) * (a * M)) := Real.one_le_exp_iff.mpr (by positivity)
      calc
        _ ≤ Real.exp (a * M) * (Real.exp ((k : ℝ) * (a * M)) * (E + (k : ℝ) * ε)) + ε :=
          add_le_add_left (h₁.trans h₂) _
        _ ≤ Real.exp ((k + 1 : ℕ) * (a * M)) * (E + (k : ℝ) * ε) +
              Real.exp ((k + 1 : ℕ) * (a * M)) * ε := by
          rw [← mul_assoc, hprod]
          exact add_le_add_right (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp hε) _
        _ = _ := by rw [Nat.cast_succ]; ring
  exact hwise (n - j) j (by omega)

/-- A backward step is second-order consistent when the continuous
projected derivative and the drift derivative have their indicated
Lipschitz controls over the step. -/
theorem continuousRow_euler_defect {u v C M : ℝ} (huv : u ≤ v) (hC : 0 ≤ C)
    (p D : ℝ → Fin 2 → ℝ) (hsecond : p v 1 = p u 1)
    (hderiv : ∀ z ∈ Icc u v, HasDerivAt (fun t => p t 0) (-rowPair (p z) (D z)) z)
    (hLip : ∀ z ∈ Icc u v, |rowPair (p z) (D z) - rowPair (p v) (D v)| ≤ C * |z - v|)
    (hD : ∀ i, |D u i - D v i| ≤ M * (v - u)) :
    rowNorm (pullbackRow (v - u) (D u) (p v) - p u) ≤ (C + rowNorm (p v) * M) * (v - u) ^ 2 := by
  have ht := drift_taylor_of_lipschitz_derivative (convex_Icc u v) hC
    (right_mem_Icc.mpr huv) (left_mem_Icc.mpr huv) hderiv (fun z hz => by
      rw [neg_sub_neg, abs_sub_comm]
      exact hLip z hz)
  have ht' : |p v 0 + (v - u) * rowPair (p v) (D v) - p u 0| ≤ C * (v - u) ^ 2 := by
    convert ht using 1
    · rw [← abs_neg]
      congr 1
      ring
    · ring
  have hp : |rowPair (p v) (D u) - rowPair (p v) (D v)| ≤ rowNorm (p v) * (M * (v - u)) := by
    rw [show rowPair (p v) (D u) - rowPair (p v) (D v) = rowPair (p v) (D u - D v) by
      simp only [rowPair, Pi.sub_apply]; ring]
    exact rowPair_abs_le _ _ hD
  change |p v 0 + (v - u) * rowPair (p v) (D u) - p u 0| + |p v 1 - p u 1| ≤ _
  rw [hsecond, sub_self, abs_zero, add_zero]
  rw [show p v 0 + (v - u) * rowPair (p v) (D u) - p u 0 =
    (p v 0 + (v - u) * rowPair (p v) (D v) - p u 0) +
      (v - u) * (rowPair (p v) (D u) - rowPair (p v) (D v)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr huv)]
  exact (add_le_add ht' (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr huv))).trans_eq (by ring)

/-- Calendar dates of completed stationary contacts. -/
def gridDate (b a : ℝ) (j : ℕ) : ℝ := b + (j : ℝ) * a

private theorem gridDate_step (b a : ℝ) (j : ℕ) : gridDate b a (j + 1) - gridDate b a j = a := by
  unfold gridDate
  push_cast
  ring

private theorem gridDate_monotone (b : ℝ) {a : ℝ} (ha : 0 ≤ a) : Monotone (gridDate b a) := by
  intro j k hjk
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) ha) b

/-- The time integral of the transported mixed covariance in
`sp:V:noisesig`. Use `continuousScoreRow` along the mass flow for `p`. -/
def continuousScoreVariance (p : ℝ → Fin 2 → ℝ) (K : ℝ → Fin 2 → Fin 2 → ℝ)
    (lo hi : ℝ) : ℝ :=
  ∫ t in lo..hi, covarianceForm (p t) (K t)

private theorem intervalSample_error {lo hi sample η : ℝ} {f : ℝ → ℝ} (hle : lo ≤ hi)
    (hf : IntervalIntegrable f volume lo hi) (hcell : ∀ t ∈ Icc lo hi, |sample - f t| ≤ η) :
    |(hi - lo) * sample - (∫ t in lo..hi, f t)| ≤ (hi - lo) * η := by
  have hpoint (t : ℝ) (ht : t ∈ Set.uIoc lo hi) : ‖sample - f t‖ ≤ η := by
    rw [uIoc_of_le hle] at ht
    exact (Real.norm_eq_abs _).symm ▸ hcell t ⟨ht.1.le, ht.2⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
  rw [intervalIntegral.integral_sub intervalIntegrable_const hf, intervalIntegral.integral_const,
    smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at h
  exact h.trans_eq (mul_comm _ _)

private theorem covarianceComparison_le {T P C Erow Ecov : ℝ} {r p : Fin 2 → ℝ}
    {S K : Fin 2 → Fin 2 → ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (hEcov : 0 ≤ Ecov)
    (hr : rowNorm r ≤ T) (hp : rowNorm p ≤ P) (hrow : rowNorm (r - p) ≤ Erow)
    (hK : ∀ i k, |K i k| ≤ C) (hcov : ∀ i k, |S i k - K i k| ≤ Ecov) :
    |covarianceForm r S - covarianceForm p K| ≤ T ^ 2 * Ecov + (T + P) * Erow * C := by
  have hr₀ : 0 ≤ rowNorm r := by unfold rowNorm; positivity
  have hp₀ : 0 ≤ rowNorm p := by unfold rowNorm; positivity
  have hC₀ : 0 ≤ rowNorm (r - p) := by unfold rowNorm; positivity
  refine (abs_sub_le _ (covarianceForm r K) _).trans (add_le_add ?_ ?_)
  · exact (covarianceForm_diff_le r S K hcov).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hr 2) hEcov)
  · exact (covarianceForm_row_diff_le r p K hK).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add hr hp) hrow hC₀ (add_nonneg hT (hp₀.trans hp))) hC)

/-- Explicit comparison of the deterministic stationary-step variance and
the continuous variance. The row consistency error, installed covariance
error and two within-cell oscillations have distinct coefficients. -/
theorem scoreVarianceSteps_integral_error (d : Mesh s) (n : ℕ) {R L b T P C Er Es Wr Ws : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (hT : 0 ≤ T) (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hEs : 0 ≤ Es) (hWs : 0 ≤ Ws) (ref D : ℕ → Fin 2 → ℝ)
    (S : ℝ → Fin 2 → Fin 2 → ℝ) (p : ℝ → Fin 2 → ℝ) (K : ℝ → Fin 2 → Fin 2 → ℝ)
    (hrow : ∀ j < n, rowNorm (backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1)) ≤ T)
    (hp : ∀ t ∈ Icc b (gridDate b (L / R ^ 2) n), rowNorm (p t) ≤ P)
    (hK : ∀ t ∈ Icc b (gridDate b (L / R ^ 2) n), ∀ i k, |K t i k| ≤ C)
    (hEr : ∀ j < n, rowNorm (backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1) -
      p (gridDate b (L / R ^ 2) (j + 1))) ≤ Er)
    (hEs' : ∀ j < n, ∀ i k, |S (ref j 0) i k - K (gridDate b (L / R ^ 2) j) i k| ≤ Es)
    (hcell : ∀ j < n, ∀ t ∈ Icc (gridDate b (L / R ^ 2) j) (gridDate b (L / R ^ 2) (j + 1)),
      rowNorm (p (gridDate b (L / R ^ 2) (j + 1)) - p t) ≤ Wr ∧
      ∀ i k, |K (gridDate b (L / R ^ 2) j) i k - K t i k| ≤ Ws)
    (hInt : ContinuousOn (fun t => covarianceForm (p t) (K t)) (Icc b (gridDate b (L / R ^ 2) n))) :
    |(∑ j ∈ Finset.range n, scoreVarianceStep d R L ref D S n j) -
        continuousScoreVariance p K b (gridDate b (L / R ^ 2) n)| ≤
      (n : ℝ) * (L / R ^ 2) * (T ^ 2 * Es + (T + P) * Er * C + (P ^ 2 * Ws + (P + P) * Wr * C)) := by
  let a := L / R ^ 2
  let date := gridDate b a
  let f (t : ℝ) := covarianceForm (p t) (K t)
  let Egrid := T ^ 2 * Es + (T + P) * Er * C
  let Ecell := P ^ 2 * Ws + (P + P) * Wr * C
  have ha : 0 ≤ a := by unfold a; positivity
  have hmono : Monotone date := gridDate_monotone b ha
  have hzero : date 0 = b := by simp [date, gridDate]
  have htime (j : ℕ) (hj : j ≤ n) : date j ∈ Icc b (date n) :=
    ⟨by rw [← hzero]; exact hmono (Nat.zero_le _), hmono hj⟩
  have hsub (j : ℕ) (hj : j < n) : Icc (date j) (date (j + 1)) ⊆ Icc b (date n) :=
    Icc_subset_Icc (htime j hj.le).1 (htime _ (Nat.succ_le_of_lt hj)).2
  have hi (j : ℕ) (hj : j < n) : IntervalIntegrable f volume (date j) (date (j + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (hmono (Nat.le_succ _))]
    exact hInt.mono (hsub j hj)
  have herr (j : ℕ) (hj : j < n) :
      |scoreVarianceStep d R L ref D S n j - (∫ t in date j..date (j + 1), f t)| ≤ a * (Egrid + Ecell) := by
    let r := backwardRow a D (terminalScoreRow d (ref n 0)) n (j + 1)
    let sample := covarianceForm (p (date (j + 1))) (K (date j))
    have hl := htime j hj.le
    have hr := htime (j + 1) (Nat.succ_le_of_lt hj)
    have hgrid : |scoreVarianceStep d R L ref D S n j - a * sample| ≤ a * Egrid := by
      change |a * covarianceForm r (S (ref j 0)) - a * sample| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (covarianceComparison_le hT hC hEs (hrow j hj) (hp _ hr)
        (hEr j hj) (hK _ hl) (hEs' j hj)) ha
    have hosc (t : ℝ) (ht : t ∈ Icc (date j) (date (j + 1))) : |sample - f t| ≤ Ecell :=
      covarianceComparison_le hP hC hWs (hp _ hr) (hp _ (hsub j hj ht))
        (hcell j hj t ht).1 (hK _ (hsub j hj ht)) (hcell j hj t ht).2
    have hstep := intervalSample_error (hmono (Nat.le_succ j)) (hi j hj) hosc
    rw [gridDate_step b a j] at hstep
    exact (abs_sub_le _ (a * sample) _).trans ((add_le_add hgrid hstep).trans_eq (by unfold Egrid; ring))
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := n) (a := date) hi
  change |_ - (∫ t in b..date n, f t)| ≤ _
  rw [← hzero, ← hadj, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n, a * (Egrid + Ecell) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => herr j (Finset.mem_range.mp hj))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Egrid, Ecell, a]
      ring

/-- A positive semidefinite reference covariance gives nonnegative
per-step variances for the characteristic-function comparison. -/
theorem scoreVarianceStep_nonneg (d : Mesh s) {R L : ℝ} (hL : 0 ≤ L) (ref D : ℕ → Fin 2 → ℝ)
    (S : ℝ → Fin 2 → Fin 2 → ℝ) (n j : ℕ) (hS : ∀ r, 0 ≤ covarianceForm r (S (ref j 0))) :
    0 ≤ scoreVarianceStep d R L ref D S n j :=
  mul_nonneg (div_nonneg hL (sq_nonneg R)) (hS _)

theorem scoreVarianceStep_abs_le (d : Mesh s) {R L T C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (ref D : ℕ → Fin 2 → ℝ) (S : ℝ → Fin 2 → Fin 2 → ℝ) (n j : ℕ)
    (hrow : rowNorm (backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1)) ≤ T)
    (hS : ∀ i k, |S (ref j 0) i k| ≤ C) :
    |scoreVarianceStep d R L ref D S n j| ≤ (L / R ^ 2) * (T ^ 2 * C) := by
  unfold scoreVarianceStep
  rw [abs_mul, abs_of_nonneg (div_nonneg hL (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hL (sq_nonneg _))
  exact (covarianceForm_abs_le _ _ hS).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold rowNorm; positivity) hrow 2) hC)

/-- Combine the path covariance replacement with the deterministic Euler
and quadrature errors in the original stationary path measure. -/
theorem scoreBracket_l1_to_continuous (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) (R L b : ℝ) (ref D : ℕ → Fin 2 → ℝ)
    (S : ℝ → Fin 2 → Fin 2 → ℝ) (p : ℝ → Fin 2 → ℝ) (K : ℝ → Fin 2 → Fin 2 → ℝ)
    {pathError gridError : ℝ}
    (hpath : integratedVarianceError H g (scoreInnovationRow d R L ref D n) n m
      (scoreVarianceStep d R L ref D S n) ≤ pathError)
    (hgrid : |(∑ j ∈ Finset.range n, scoreVarianceStep d R L ref D S n j) -
      continuousScoreVariance p K b (gridDate b (L / R ^ 2) n)| ≤ gridError) :
    (∫ w, |scoreBracket g (scoreInnovationRow d R L ref D n) n m w -
      continuousScoreVariance p K b (gridDate b (L / R ^ 2) n)| ∂walkMeasure g n m) ≤ pathError + gridError := by
  let v := scoreVarianceStep d R L ref D S n
  let Z := scoreBracket g (scoreInnovationRow d R L ref D n) n m
  let a := ∑ j ∈ Finset.range n, v j
  let bvar := continuousScoreVariance p K b (gridDate b (L / R ^ 2) n)
  have h := (scoreBracket_l1_le_integrated H g n m hm (scoreInnovationRow d R L ref D n) v).trans hpath
  rw [integral_walkMeasure H g n m hm] at h ⊢
  change expectation H g n m (fun w => |Z w - bvar|) ≤ _
  refine (expectation_mono_paths H g hm (fun w _ => abs_sub_le (Z w) a bvar)).trans ?_
  rw [expectation_add, expectation_const H g n m hm]
  exact add_le_add h hgrid

/-- Along moving designs and cuts, a vanishing deterministic comparison
error transfers the continuous variance limit to the finite variance sum. -/
theorem scoreVarianceSteps_tendsto {ι : Type*} {l : Filter ι}
    (setting : ι → IdleLaw.Setting) (mesh : ∀ i, Mesh (setting i))
    (n : ι → ℕ) (R L b : ι → ℝ) (ref D : ι → ℕ → Fin 2 → ℝ)
    (S : ι → ℝ → Fin 2 → Fin 2 → ℝ) (p : ι → ℝ → Fin 2 → ℝ)
    (K : ι → ℝ → Fin 2 → Fin 2 → ℝ) (e : ι → ℝ) (σ : ℝ)
    (hbound : ∀ i, |(∑ j ∈ Finset.range (n i), scoreVarianceStep (mesh i) (R i) (L i) (ref i) (D i) (S i) (n i) j) -
      continuousScoreVariance (p i) (K i) (b i) (gridDate (b i) (L i / (R i) ^ 2) (n i))| ≤ e i)
    (he : Tendsto e l (𝓝 0))
    (hσ : Tendsto (fun i => continuousScoreVariance (p i) (K i) (b i) (gridDate (b i) (L i / (R i) ^ 2) (n i))) l (𝓝 σ)) :
    Tendsto (fun i => ∑ j ∈ Finset.range (n i), scoreVarianceStep (mesh i) (R i) (L i) (ref i) (D i) (S i) (n i) j)
      l (𝓝 σ) := by
  apply hσ.congr_dist
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => by simpa only [Real.dist_eq, abs_sub_comm] using hbound i) he

/-- A finite collection of mode covariances projects to a sum of
nonnegative scalar variances, with the physical sign of the mass debit. -/
theorem covarianceForm_modal_sum {ι : Type*} (I : Finset ι) (r : Fin 2 → ℝ)
    (weight : ι → ℝ) (v : ι → Fin 2 → ℝ) :
    covarianceForm r (fun i k => ∑ q ∈ I, weight q * v q i * v q k) =
      ∑ q ∈ I, weight q * rowPair r (v q) ^ 2 := by
  unfold covarianceForm covariancePair
  simp only [Fin.sum_univ_two, Fin.isValue, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  unfold rowPair
  ring

/-- The coefficient on a transmitting mode at the terminal cut contains
both the emitted surprisal and the mass derivative of capacity. -/
theorem terminalScoreRow_modal_coefficient (d : Mesh s) (x k u : ℝ) :
    rowPair (terminalScoreRow d x) (fun i => if i = 0 then -k else u) = u + 2 * d.rate * x * k := by
  change (-2 * d.rate * x) * (-k) + 1 * u = _
  ring

/-- A terminal interval with a uniform positive projected covariance
contributes its length times that lower bound to the continuous variance. -/
theorem continuousScoreVariance_terminal_lower (p : ℝ → Fin 2 → ℝ) (K : ℝ → Fin 2 → Fin 2 → ℝ)
    {lo cut hi c : ℝ} (hlo : lo ≤ cut) (hhi : cut ≤ hi)
    (hcont : ContinuousOn (fun t => covarianceForm (p t) (K t)) (Icc lo hi))
    (hnonneg : ∀ t ∈ Icc lo cut, 0 ≤ covarianceForm (p t) (K t))
    (hterminal : ∀ t ∈ Icc cut hi, c ≤ covarianceForm (p t) (K t)) :
    (hi - cut) * c ≤ continuousScoreVariance p K lo hi := by
  let f (t : ℝ) := covarianceForm (p t) (K t)
  have h₀ : IntervalIntegrable f volume lo cut := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlo]
    exact hcont.mono (Icc_subset_Icc_right hhi)
  have h₁ : IntervalIntegrable f volume cut hi := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hhi]
    exact hcont.mono (Icc_subset_Icc_left hlo)
  have hmono := intervalIntegral.integral_mono_on hhi (intervalIntegrable_const (μ := volume) (c := c)) h₁ hterminal
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  change _ ≤ ∫ t in lo..hi, f t
  rw [← intervalIntegral.integral_add_adjacent_intervals h₀ h₁]
  exact hmono.trans (le_add_of_nonneg_left (intervalIntegral.integral_nonneg hlo hnonneg))

/-- Positive transverse covariance at the terminal cut yields a positive
integrated variance at any nonzero duration. -/
theorem continuousScoreVariance_pos_of_terminal (p : ℝ → Fin 2 → ℝ) (K : ℝ → Fin 2 → Fin 2 → ℝ)
    {lo hi : ℝ} (hlt : lo < hi) (hcont : ContinuousOn (fun t => covarianceForm (p t) (K t)) (Icc lo hi))
    (hnonneg : ∀ t ∈ Icc lo hi, 0 ≤ covarianceForm (p t) (K t))
    (hterminal : 0 < covarianceForm (p hi) (K hi)) : 0 < continuousScoreVariance p K lo hi :=
  intervalIntegral.integral_pos hlt hcont (fun t ht => hnonneg t (Ioc_subset_Icc_self ht))
    ⟨hi, right_mem_Icc.mpr hlt.le, hterminal⟩

/-- Specialize the backward Euler stability estimate to the physical
terminal score row. A discrepancy in terminal reference mass is carried
with coefficient `2 * rate` through the same deterministic growth bound. -/
theorem scoreEuler_row_error (d : Mesh s) {R L M ε b : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hε : 0 ≤ ε) (ref D : ℕ → Fin 2 → ℝ)
    (Fdrift : ℝ → Fin 2 → ℝ) (x : ℝ → ℝ) {n j : ℕ} (hj : j ≤ n)
    (hD : ∀ k < n, ∀ i, |D k i| ≤ M)
    (hn : Fdrift (x (gridDate b (L / R ^ 2) n)) 0 ≠ 0)
    (hstep : let a := L / R ^ 2
      let terminal := x (gridDate b a n)
      let p (k : ℕ) := continuousScoreRow Fdrift (terminalScoreRow d terminal) terminal (x (gridDate b a k))
      ∀ k < n, rowNorm (pullbackRow a (D k) (p (k + 1)) - p k) ≤ ε) :
    let a := L / R ^ 2
    let terminal := x (gridDate b a n)
    let p := continuousScoreRow Fdrift (terminalScoreRow d terminal) terminal (x (gridDate b a j))
    rowNorm (backwardRow a D (terminalScoreRow d (ref n 0)) n j - p) ≤
      Real.exp (((n - j : ℕ) : ℝ) * (a * M)) * (2 * d.rate * |ref n 0 - terminal| + ((n - j : ℕ) : ℝ) * ε) := by
  let a := L / R ^ 2
  let terminal := x (gridDate b a n)
  let p (k : ℕ) := continuousScoreRow Fdrift (terminalScoreRow d terminal) terminal (x (gridDate b a k))
  have hp : p n = terminalScoreRow d terminal := continuousScoreRow_terminal Fdrift _ _ hn
  have h := backwardRow_error_le (div_nonneg hL (sq_nonneg R)) hM hε D p
    (terminalScoreRow d (ref n 0)) hj hD hstep
  rw [hp, terminalScoreRow_diff_norm] at h
  exact h

/-- The deterministic squared-step charge vanishes with the mesh when
its total duration and the covariance and row caps stay bounded. -/
theorem scoreVarianceSteps_squareSum_le (d : Mesh s) {R L T C K : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (ref D : ℕ → Fin 2 → ℝ) (S : ℝ → Fin 2 → Fin 2 → ℝ) (n : ℕ)
    (hcount : (n : ℝ) * (L / R ^ 2) ≤ K)
    (hrow : ∀ j < n, rowNorm (backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1)) ≤ T)
    (hS : ∀ j < n, ∀ i k, |S (ref j 0) i k| ≤ C) :
    ∑ j ∈ Finset.range n, (scoreVarianceStep d R L ref D S n j) ^ 2 ≤ K * (L / R ^ 2) * (T ^ 2 * C) ^ 2 := by
  let a := L / R ^ 2
  have ha : 0 ≤ a := div_nonneg hL (sq_nonneg R)
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (a * (T ^ 2 * C)) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← sq_abs (scoreVarianceStep d R L ref D S n j)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (scoreVarianceStep_abs_le d hL hC ref D S n j (hrow j (Finset.mem_range.mp hj))
          (hS j (Finset.mem_range.mp hj))) 2
    _ = ((n : ℝ) * a) * (a * (T ^ 2 * C) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hcount (mul_nonneg ha (sq_nonneg _))).trans_eq (by unfold a; ring)

/-- A single contributing terminal mode with positive occupation variance
and nonzero score coefficient suffices for strict positivity. -/
theorem continuousScoreVariance_pos_of_terminal_mode {ι : Type*} (I : Finset ι)
    (p : ℝ → Fin 2 → ℝ) (K : ℝ → Fin 2 → Fin 2 → ℝ) {lo hi : ℝ} (hlt : lo < hi)
    (hcont : ContinuousOn (fun t => covarianceForm (p t) (K t)) (Icc lo hi))
    (hnonneg : ∀ t ∈ Icc lo hi, 0 ≤ covarianceForm (p t) (K t))
    (weight : ι → ℝ) (v : ι → Fin 2 → ℝ)
    (hterminal : K hi = fun i k => ∑ q ∈ I, weight q * v q i * v q k)
    (hweight : ∀ q ∈ I, 0 ≤ weight q) {q : ι} (hq : q ∈ I)
    (hqweight : 0 < weight q) (hqrow : rowPair (p hi) (v q) ≠ 0) :
    0 < continuousScoreVariance p K lo hi := by
  apply continuousScoreVariance_pos_of_terminal p K hlt hcont hnonneg
  rw [hterminal, covarianceForm_modal_sum]
  exact (mul_pos hqweight (sq_pos_of_ne_zero hqrow)).trans_le
    (Finset.single_le_sum (fun k hk => mul_nonneg (hweight k hk) (sq_nonneg (rowPair (p hi) (v k)))) hq)

/-- Vanishing covariance replacement and deterministic grid errors give
`L¹` convergence of the actual predictable bracket to the continuous
variance at the moving settings and cuts. -/
theorem scoreBracket_l1_tendsto {ι : Type*} {l : Filter ι}
    (setting : ι → IdleLaw.Setting) (mesh : ∀ i, Mesh (setting i))
    (H : ∀ i, StationaryDomain (mesh i)) (g : ∀ i, Gates F (mesh i)) (n m : ι → ℕ)
    (hm : ∀ i, m i ∈ stationaryUsed (mesh i)) (R L b : ι → ℝ) (ref D : ι → ℕ → Fin 2 → ℝ)
    (S : ι → ℝ → Fin 2 → Fin 2 → ℝ) (p : ι → ℝ → Fin 2 → ℝ) (K : ι → ℝ → Fin 2 → Fin 2 → ℝ)
    (pathError gridError : ι → ℝ)
    (hpath : ∀ i, integratedVarianceError (H i) (g i) (scoreInnovationRow (mesh i) (R i) (L i) (ref i) (D i) (n i))
        (n i) (m i) (scoreVarianceStep (mesh i) (R i) (L i) (ref i) (D i) (S i) (n i)) ≤ pathError i)
    (hgrid : ∀ i, |(∑ j ∈ Finset.range (n i), scoreVarianceStep (mesh i) (R i) (L i) (ref i) (D i) (S i) (n i) j) -
      continuousScoreVariance (p i) (K i) (b i) (gridDate (b i) (L i / (R i) ^ 2) (n i))| ≤ gridError i)
    (hp : Tendsto pathError l (𝓝 0)) (hg : Tendsto gridError l (𝓝 0)) :
    Tendsto (fun i => ∫ w, |scoreBracket (g i) (scoreInnovationRow (mesh i) (R i) (L i) (ref i) (D i) (n i))
        (n i) (m i) w - continuousScoreVariance (p i) (K i) (b i) (gridDate (b i) (L i / (R i) ^ 2) (n i))|
        ∂walkMeasure (g i) (n i) (m i)) l (𝓝 0) := by
  have hadd : Tendsto (fun i => pathError i + gridError i) l (𝓝 0) := by
    simpa only [zero_add] using hp.add hg
  exact squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun i =>
    scoreBracket_l1_to_continuous (H i) (g i) (n i) (m i) (hm i) (R i) (L i) (b i)
      (ref i) (D i) (S i) (p i) (K i) (hpath i) (hgrid i)) hadd

end QG.Scalar.Evaporation.AutonomousScoreVariance
