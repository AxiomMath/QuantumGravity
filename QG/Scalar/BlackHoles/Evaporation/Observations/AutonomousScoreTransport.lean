import QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration
import Mathlib.Analysis.Calculus.MeanValue

/-! Discrete linearization of the original stationary mass-and-surprisal
walk in Volume V, `sp:V:walk-drift` and `sp:V:noisesig`. -/

noncomputable section

open Filter Set MeasureTheory
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Scalar.Microscopic
open QG.ScalarModel.BH.IdleLaw (Mesh Gates transition spacing index)
open scoped BigOperators Classical

namespace QG.Scalar.Evaporation.AutonomousScoreTransport

open TerminalWalkScore AutonomousMomentTransport TerminalWalkCalibration
open private prefix_cons paths mem_paths expectation_const levelAt_stationary sourceLevel
  from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentTransport
open private transition_nonneg from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkScore
open private expectation_mul expectation_plus_const from QG.Scalar.BlackHoles.Evaporation.Observations.AutonomousMomentBudget

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

local instance wordPathMeasurableSpace (n : ℕ) : MeasurableSpace (WordPath n) := ⊤

private theorem prefix_cons_tail {n j : ℕ} (hj : j ≤ n) (w : WordPath (n + 1)) :
    wordPrefix (Nat.succ_le_succ hj) w = Fin.cons (w 0) (wordPrefix hj (Fin.tail w)) := by
  calc
    _ = wordPrefix (Nat.succ_le_succ hj) (Fin.cons (w 0) (Fin.tail w)) :=
      congrArg (wordPrefix (Nat.succ_le_succ hj)) (Fin.cons_self_tail w).symm
    _ = _ := prefix_cons hj (w 0) (Fin.tail w)

private theorem levelAt_cons_tail {n j m : ℕ} (hj : j ≤ n) (w : WordPath (n + 1)) :
    levelAt m (Nat.succ_le_succ hj) w = levelAt (m - index (w 0)) hj (Fin.tail w) := by
  rw [levelAt, prefix_cons_tail, terminalLevel, Fin.cons_zero, Fin.tail_cons]
  rfl

private theorem prefixSurprisal_cons_tail (g : Gates F d) {n j m : ℕ}
    (hj : j ≤ n) (w : WordPath (n + 1)) :
    pathSurprisal g (j + 1) m (wordPrefix (Nat.succ_le_succ hj) w) =
      -Real.log (transition g m (w 0)) +
        pathSurprisal g j (m - index (w 0)) (wordPrefix hj (Fin.tail w)) := by
  rw [prefix_cons_tail, pathSurprisal, Fin.cons_zero, Fin.tail_cons]

/-- The next original word updates both completed-prefix quantities. On
positive paths its factor is a positive transition probability. -/
theorem prefix_contact_step (g : Gates F d) {n j m : ℕ} (hj : j < n) (w : WordPath n) :
    levelAt m (Nat.succ_le_of_lt hj) w = levelAt m hj.le w - index (w ⟨j, hj⟩) ∧
    pathSurprisal g (j + 1) m (wordPrefix (Nat.succ_le_of_lt hj) w) =
      pathSurprisal g j m (wordPrefix hj.le w) - Real.log (transition g (levelAt m hj.le w) (w ⟨j, hj⟩)) ∧
    (0 < pathWeight g n m w → 0 < transition g (levelAt m hj.le w) (w ⟨j, hj⟩)) := by
  induction j generalizing n m with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨?_, ?_, ?_⟩
    · rw [levelAt_cons_tail (Nat.zero_le _)]
      rfl
    · rw [prefixSurprisal_cons_tail g (Nat.zero_le _)]
      change -Real.log (transition g m (w 0)) + 0 = 0 - Real.log (transition g m (w 0))
      ring
    · intro hw
      change 0 < transition g m (w 0) * pathWeight g n (m - index (w 0)) (Fin.tail w) at hw
      exact pos_of_mul_pos_left hw (pathWeight_nonneg g n _ _)
  | succ j ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hj' : j < n := Nat.lt_of_succ_lt_succ hj
    have hlev₀ := levelAt_cons_tail (m := m) hj'.le w
    have hlev₁ := levelAt_cons_tail (m := m) (Nat.succ_le_of_lt hj') w
    have hsur₀ := prefixSurprisal_cons_tail g (m := m) hj'.le w
    have hsur₁ := prefixSurprisal_cons_tail g (m := m) (Nat.succ_le_of_lt hj') w
    obtain ⟨h₁, h₂, h₃⟩ := ih (m := m - index (w 0)) hj' (Fin.tail w)
    refine ⟨?_, ?_, ?_⟩
    · rw [hlev₀, hlev₁]
      exact h₁
    · rw [hlev₀, hsur₀, hsur₁, h₂]
      change _ + (_ - Real.log (transition g _ (w ⟨j + 1, hj⟩))) = _
      ring
    · intro hw
      rw [hlev₀]
      change 0 < transition g m (w 0) * pathWeight g n (m - index (w 0)) (Fin.tail w) at hw
      exact h₃ (pos_of_mul_pos_right hw (transition_nonneg g m _))

/-- A dual row paired with the two real coordinates in calendar order. -/
def rowPair (row z : Fin 2 → ℝ) : ℝ := row 0 * z 0 + row 1 * z 1

/-- The row norm dual to a uniform bound on both fluctuation coordinates. -/
def rowNorm (row : Fin 2 → ℝ) : ℝ := |row 0| + |row 1|

private theorem rowPair_abs_le (row z : Fin 2 → ℝ) {b : ℝ} (h : ∀ i, |z i| ≤ b) :
    |rowPair row z| ≤ rowNorm row * b := by
  unfold rowPair rowNorm
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h 1) (abs_nonneg _))

/-- Pull back a row through `Id + a * DF`, where the drift depends on
mass alone and the second state coordinate is the accumulated surprisal. -/
def pullbackRow (a : ℝ) (D row : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then row 0 + a * rowPair row D else row 1

private def rowFrom (a : ℝ) (D : ℕ → Fin 2 → ℝ) (terminal : Fin 2 → ℝ) : ℕ → ℕ → Fin 2 → ℝ
  | 0, _ => terminal
  | k + 1, j => pullbackRow a (D j) (rowFrom a D terminal k (j + 1))

/-- The row at a cut, obtained by multiplying the deterministic Euler
linearization matrices backwards from the terminal functional. -/
def backwardRow (a : ℝ) (D : ℕ → Fin 2 → ℝ) (terminal : Fin 2 → ℝ) (n j : ℕ) : Fin 2 → ℝ :=
  rowFrom a D terminal (n - j) j

@[simp] theorem backwardRow_terminal (a : ℝ) (D : ℕ → Fin 2 → ℝ) (terminal : Fin 2 → ℝ) (n : ℕ) :
    backwardRow a D terminal n n = terminal := by
  rw [backwardRow, Nat.sub_self, rowFrom]

theorem backwardRow_step (a : ℝ) (D : ℕ → Fin 2 → ℝ) (terminal : Fin 2 → ℝ)
    {n j : ℕ} (hj : j < n) :
    backwardRow a D terminal n j = pullbackRow a (D j) (backwardRow a D terminal n (j + 1)) := by
  unfold backwardRow
  rw [show n - j = n - (j + 1) + 1 by omega, rowFrom]

private theorem rowNorm_pullback_le {a M : ℝ} (ha : 0 ≤ a) {D : Fin 2 → ℝ}
    (hD : ∀ i, |D i| ≤ M) (row : Fin 2 → ℝ) :
    rowNorm (pullbackRow a D row) ≤ (1 + a * M) * rowNorm row := by
  unfold rowNorm pullbackRow
  simp only [Fin.isValue, one_ne_zero, ite_false]
  have h : |row 0 + a * rowPair row D| ≤ |row 0| + a * (rowNorm row * M) :=
    (abs_add_le (row 0) (a * rowPair row D)).trans (by
    rw [abs_mul, abs_of_nonneg ha]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (rowPair_abs_le row D hD) ha) _)
  exact (add_le_add_left h _).trans_eq (by unfold rowNorm; ring)

/-- Uniform backward row control by the integrated derivative cap. -/
theorem backwardRow_norm_le {a M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (D : ℕ → Fin 2 → ℝ)
    (terminal : Fin 2 → ℝ) {n j : ℕ} (hj : j ≤ n) (hD : ∀ k < n, ∀ i, |D k i| ≤ M) :
    rowNorm (backwardRow a D terminal n j) ≤ Real.exp ((n - j : ℕ) * (a * M)) * rowNorm terminal := by
  have hrows (k l : ℕ) (hl : l + k ≤ n) :
      rowNorm (rowFrom a D terminal k l) ≤ Real.exp ((k : ℝ) * (a * M)) * rowNorm terminal := by
    induction k generalizing l with
    | zero => simp [rowFrom]
    | succ k ih =>
      have hstep := rowNorm_pullback_le ha (hD l (by omega)) (rowFrom a D terminal k (l + 1))
      have htail := ih (l + 1) (by omega)
      have hbase : 0 ≤ 1 + a * M := by positivity
      have hexp := Real.add_one_le_exp (a * M)
      rw [add_comm] at hexp
      calc
        _ ≤ (1 + a * M) * rowNorm (rowFrom a D terminal k (l + 1)) := hstep
        _ ≤ (1 + a * M) * (Real.exp ((k : ℝ) * (a * M)) * rowNorm terminal) :=
          mul_le_mul_of_nonneg_left htail hbase
        _ ≤ Real.exp (a * M) * (Real.exp ((k : ℝ) * (a * M)) * rowNorm terminal) :=
          mul_le_mul_of_nonneg_right hexp (by unfold rowNorm; positivity)
        _ = _ := by rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]; congr 2; ring
  exact hrows (n - j) j (by omega)

/-- The physical mass at a lattice level in the normalized drift coordinate. -/
def scaledLevel (s : IdleLaw.Setting) (R : ℝ) (l : ℕ) : ℝ := ((l : ℝ) * spacing s) / R

/-- Both fluctuations around the supplied deterministic normalized trajectory.
The reference coordinates are `x` and `A`, and the fluctuation scale is `R`. -/
def pathFluctuation (g : Gates F d) (n m : ℕ) (R : ℝ) (ref : ℕ → Fin 2 → ℝ)
    (j : ℕ) (w : WordPath n) (i : Fin 2) : ℝ :=
  if hj : j ≤ n then
    if i = 0 then (levelAt m hj w : ℝ) * spacing s - R * ref j 0
    else pathSurprisal g j m (wordPrefix hj w) / R - R * ref j 1
  else 0

/-- The actual conditional drift in fluctuation units. The mass debit
already has its physical energy unit, and surprisal is divided by `R`. -/
def fluctuationDrift (g : Gates F d) (R : ℝ) (l : ℕ) (i : Fin 2) : ℝ :=
  if i = 0 then drift g l i else drift g l i / R

/-- The discrepancy of one exact conditional step from the Euler
linearization around the deterministic reference trajectory. -/
def stepDefect (g : Gates F d) (n m : ℕ) (R L : ℝ) (ref D : ℕ → Fin 2 → ℝ)
    (j : ℕ) (w : WordPath n) (i : Fin 2) : ℝ :=
  let l := sourceLevel m j w
  fluctuationDrift g R l i - R * (ref (j + 1) i - ref j i) -
    (L / R) * D j i * (scaledLevel s R l - ref j 0)

/-- The dual row of the linearized terminal capacity and surprisal score. -/
def terminalScoreRow (d : Mesh s) (x : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then -2 * d.rate * x else 1

/-- The row to feed to the original `projectedInnovation`, in its debit
and unscaled log-probability coordinates. The row is evaluated just after
the contact where the innovation enters. -/
def scoreInnovationRow (d : Mesh s) (R L : ℝ) (ref D : ℕ → Fin 2 → ℝ)
    (n j : ℕ) (i : Fin 2) : ℝ :=
  let r := backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n (j + 1)
  if i = 0 then r i else r i / R

private theorem pathFluctuation_terminal (g : Gates F d) (n m : ℕ) {R : ℝ} (hR : 0 < R)
    (ref : ℕ → Fin 2 → ℝ) (w : WordPath n) :
    rowPair (terminalScoreRow d (ref n 0)) (pathFluctuation g n m R ref n w) =
      projectedScore g n m R (ref n 0) (R ^ 2 * ref n 1) w := by
  have hw : wordPrefix (le_refl n) w = w := by funext i; rfl
  unfold rowPair terminalScoreRow pathFluctuation projectedScore massFluctuation levelAt
  simp only [dite_eq_left (le_refl n), hw, Fin.isValue, one_ne_zero, ite_false, ite_true, one_mul]
  field_simp [hR.ne']

private theorem projectedStep_eq (g : Gates F d) {n m j : ℕ} (hj : j < n)
    {R : ℝ} (hR : 0 < R) (L : ℝ) (ref D : ℕ → Fin 2 → ℝ) {w : WordPath n}
    (hw : 0 < pathWeight g n m w) :
    let r := backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n
    rowPair (r (j + 1)) (pathFluctuation g n m R ref (j + 1) w) -
      rowPair (r j) (pathFluctuation g n m R ref j w) =
      projectedIncrement g (scoreInnovationRow d R L ref D n) n m j w +
        rowPair (r (j + 1)) (stepDefect g n m R L ref D j w) := by
  obtain ⟨hlev, hsur, hprob⟩ := prefix_contact_step g hj w
  let r := backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n
  let l := levelAt m hj.le w
  let Y (k : ℕ) := pathFluctuation g n m R ref k w
  let v := w ⟨j, hj⟩
  have hY₀ : Y (j + 1) 0 = Y j 0 + increment g l v 0 - R * (ref (j + 1) 0 - ref j 0) := by
    simp only [Y, pathFluctuation, dite_eq_left (Nat.succ_le_of_lt hj), dite_eq_left hj.le, Fin.isValue]
    rw [hlev]
    have hh := increment_mass_eq g (hprob hw)
    change ((l - index v : ℕ) : ℝ) * spacing s - R * ref (j + 1) 0 =
      ((l : ℝ) * spacing s - R * ref j 0) + increment g l v 0 - R * (ref (j + 1) 0 - ref j 0)
    rw [hh]
    ring
  have hY₁ : Y (j + 1) 1 = Y j 1 + increment g l v 1 / R - R * (ref (j + 1) 1 - ref j 1) := by
    simp only [Y, pathFluctuation, dite_eq_left (Nat.succ_le_of_lt hj), dite_eq_left hj.le,
      Fin.isValue, one_ne_zero, ite_false]
    rw [hsur, increment, ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
    ring
  have hdev : scaledLevel s R l - ref j 0 = Y j 0 / R := by
    simp only [Y, pathFluctuation, dite_eq_left hj.le, Fin.isValue, ite_true, scaledLevel, l]
    field_simp [hR.ne']
  have hr : r j = pullbackRow (L / R ^ 2) (D j) (r (j + 1)) := backwardRow_step _ _ _ hj
  change rowPair (r (j + 1)) (Y (j + 1)) - rowPair (r j) (Y j) = _
  rw [hr, projectedIncrement, dite_eq_left hj, projectedInnovation_eq]
  unfold rowPair pullbackRow scoreInnovationRow stepDefect fluctuationDrift sourceLevel
  simp only [dite_eq_left hj, Fin.isValue, one_ne_zero, ite_false]
  change r (j + 1) 0 * Y (j + 1) 0 + r (j + 1) 1 * Y (j + 1) 1 -
      ((r (j + 1) 0 + (L / R ^ 2) * (r (j + 1) 0 * D j 0 + r (j + 1) 1 * D j 1)) * Y j 0 +
        r (j + 1) 1 * Y j 1) =
      r (j + 1) 0 * (increment g l v 0 - drift g l 0) +
        r (j + 1) 1 / R * (increment g l v 1 - drift g l 1) +
      (r (j + 1) 0 * (drift g l 0 - R * (ref (j + 1) 0 - ref j 0) - (L / R) * D j 0 *
          (scaledLevel s R l - ref j 0)) +
        r (j + 1) 1 * (drift g l 1 / R - R * (ref (j + 1) 1 - ref j 1) - (L / R) * D j 1 *
          (scaledLevel s R l - ref j 0)))
  rw [hY₀, hY₁, hdev]
  field_simp [hR.ne']
  ring

/-- The terminal linearized score on each positive path is the propagated
initial fluctuation plus the exact original innovation sum and the
transported conditional drift defects. -/
theorem projectedScore_eq_transport (g : Gates F d) (n m : ℕ) {R : ℝ} (hR : 0 < R)
    (L : ℝ) (ref D : ℕ → Fin 2 → ℝ) {w : WordPath n} (hw : 0 < pathWeight g n m w) :
    let r := backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n
    projectedScore g n m R (ref n 0) (R ^ 2 * ref n 1) w -
      projectedSum g (scoreInnovationRow d R L ref D n) n m w =
      rowPair (r 0) (pathFluctuation g n m R ref 0 w) +
        ∑ j ∈ Finset.range n, rowPair (r (j + 1)) (stepDefect g n m R L ref D j w) := by
  let r := backwardRow (L / R ^ 2) D (terminalScoreRow d (ref n 0)) n
  let Z (j : ℕ) := rowPair (r j) (pathFluctuation g n m R ref j w)
  have hsum : (∑ j ∈ Finset.range n, (Z (j + 1) - Z j)) =
      ∑ j ∈ Finset.range n, (projectedIncrement g (scoreInnovationRow d R L ref D n) n m j w +
        rowPair (r (j + 1)) (stepDefect g n m R L ref D j w)) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact projectedStep_eq g (Finset.mem_range.mp hj) hR L ref D hw
  have hZ : Z n = projectedScore g n m R (ref n 0) (R ^ 2 * ref n 1) w := by
    unfold Z r
    rw [backwardRow_terminal, pathFluctuation_terminal g n m hR]
  rw [Finset.sum_range_sub, Finset.sum_add_distrib, hZ] at hsum
  change _ - (∑ j ∈ Finset.range n, projectedIncrement g (scoreInnovationRow d R L ref D n) n m j w) =
    Z 0 + _
  linarith only [hsum]

/-- A derivative Lipschitz bound on the installed compact interval
implies the quadratic Taylor estimate used in the discrete transport. -/
theorem drift_taylor_of_lipschitz_derivative {J : Set ℝ} (hJ : Convex ℝ J)
    {f f' : ℝ → ℝ} {C x y : ℝ} (hC : 0 ≤ C) (hx : x ∈ J) (hy : y ∈ J)
    (hf : ∀ z ∈ J, HasDerivAt f (f' z) z)
    (hLip : ∀ z ∈ J, |f' z - f' x| ≤ C * |z - x|) :
    |f y - f x - f' x * (y - x)| ≤ C * (y - x) ^ 2 := by
  let S := Set.uIcc x y
  let G (z : ℝ) := f z - f' x * z
  have hsub : S ⊆ J := (convex_iff_ordConnected.mp hJ).uIcc_subset hx hy
  have hderiv (z : ℝ) (hz : z ∈ S) : HasDerivAt G (f' z - f' x) z := by
    change HasDerivAt (f - (fun z : ℝ => f' x * z)) (f' z - f' x) z
    simpa only [id_eq, mul_one] using (hf z (hsub hz)).sub ((hasDerivAt_id z).const_mul (f' x))
  have hbd (z : ℝ) (hz : z ∈ S) : ‖f' z - f' x‖ ≤ C * |y - x| := by
    rw [Real.norm_eq_abs]
    exact (hLip z (hsub hz)).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hC)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hderiv z hz).hasDerivWithinAt) hbd (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  unfold G at h
  convert h using 1
  · congr 1
    ring
  · rw [← sq_abs (y - x)]
    ring

/-- The original path leaves the drift-comparison band at a contact source. -/
def compactExit (s : IdleLaw.Setting) (R : ℝ) (J : Set ℝ) (n m : ℕ) (w : WordPath n) : Prop :=
  ∃ j, ∃ hj : j < n, scaledLevel s R (levelAt m hj.le w) ∉ J

/-- Probability of the source-level compact exit on the original walk. -/
def compactExitMass (H : StationaryDomain d) (g : Gates F d) (R : ℝ)
    (J : Set ℝ) (n m : ℕ) : ℝ :=
  expectation H g n m (fun w => if compactExit s R J n m w then (1 : ℝ) else 0)

theorem compactExitMass_eq_measure (H : StationaryDomain d) (g : Gates F d) (R : ℝ)
    (J : Set ℝ) (n m : ℕ) (hm : m ∈ stationaryUsed d) :
    compactExitMass H g R J n m = (walkMeasure g n m).real {w | compactExit s R J n m w} := by
  unfold compactExitMass
  rw [← integral_walkMeasure H g n m hm]
  change (∫ w, ({v | compactExit s R J n m v} : Set (WordPath n)).indicator 1 w ∂walkMeasure g n m) = _
  exact integral_indicator_one (by trivial)

/-- The sum of mean squared normalized mass deviations over the actual
contact sources. All paths contribute to this upper bound. -/
def massSquareSum (H : StationaryDomain d) (g : Gates F d) (R : ℝ) (ref : ℕ → Fin 2 → ℝ)
    (n m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, expectation H g n m (fun w => (scaledLevel s R (sourceLevel m j w) - ref j 0) ^ 2)

private theorem expectation_mono_paths (H : StationaryDomain d) (g : Gates F d) {n m : ℕ}
    (hm : m ∈ stationaryUsed d) {f h : WordPath n → ℝ}
    (hle : ∀ w, 0 < pathWeight g n m w → f w ≤ h w) : expectation H g n m f ≤ expectation H g n m h := by
  unfold expectation
  exact Finset.sum_le_sum fun w hw =>
    mul_le_mul_of_nonneg_left (hle w ((mem_paths H g hm w).mp hw)) (pathWeight_nonneg g n m w)

private theorem expectation_add (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (f h : WordPath n → ℝ) :
    expectation H g n m (fun w => f w + h w) = expectation H g n m f + expectation H g n m h := by
  simp only [expectation, smul_eq_mul, mul_add, Finset.sum_add_distrib]

private theorem expectation_sum (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (I : Finset ℕ) (f : ℕ → WordPath n → ℝ) :
    expectation H g n m (fun w => ∑ j ∈ I, f j w) = ∑ j ∈ I, expectation H g n m (f j) := by
  simp only [expectation, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The integrated price of linearizing the actual score. `contact` and
`euler` are uniform per-coordinate errors in fluctuation units. `outside`
bounds the actual drift defect from its tangent model on reached levels
outside the compact band. Its total allowance is paid only upon compact
exit, with probability computed by the original path law. -/
theorem projectedScore_transport_l1 (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) {R L M C : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (ref D : ℕ → Fin 2 → ℝ) (Fdrift : ℝ → Fin 2 → ℝ) (J : Set ℝ)
    (hx₀ : ref 0 0 = scaledLevel s R m) (hA₀ : ref 0 1 = 0)
    (contact euler outside : ℕ → ℝ) (hc₀ : ∀ j < n, 0 ≤ contact j)
    (ho₀ : ∀ j < n, 0 ≤ outside j) (hD : ∀ j < n, ∀ i, |D j i| ≤ M)
    (hTaylor : ∀ j < n, ∀ y ∈ J, ∀ i,
      |Fdrift y i - Fdrift (ref j 0) i - D j i * (y - ref j 0)| ≤ C * (y - ref j 0) ^ 2)
    (hcontact : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d → scaledLevel s R l ∈ J → ∀ i,
      |fluctuationDrift g R l i - (L / R) * Fdrift (scaledLevel s R l) i| ≤ contact j)
    (heuler : ∀ j < n, ∀ i,
      |(L / R) * Fdrift (ref j 0) i - R * (ref (j + 1) i - ref j i)| ≤ euler j)
    (houtside : ∀ j < n, ∀ l ≤ m, l ∈ stationaryUsed d → scaledLevel s R l ∉ J → ∀ i,
      |fluctuationDrift g R l i - (L / R) *
        (Fdrift (ref j 0) i + D j i * (scaledLevel s R l - ref j 0))| ≤ outside j) :
    let T := Real.exp ((n : ℝ) * (L / R ^ 2 * M)) * rowNorm (terminalScoreRow d (ref n 0))
    expectation H g n m (fun w =>
      |projectedScore g n m R (ref n 0) (R ^ 2 * ref n 1) w -
        projectedSum g (scoreInnovationRow d R L ref D n) n m w|) ≤
      T * ((∑ j ∈ Finset.range n, (contact j + euler j)) + (L / R * C) * massSquareSum H g R ref n m +
        (∑ j ∈ Finset.range n, outside j) * compactExitMass H g R J n m) := by
  let a := L / R ^ 2
  let T := Real.exp ((n : ℝ) * (a * M)) * rowNorm (terminalScoreRow d (ref n 0))
  let r := backwardRow a D (terminalScoreRow d (ref n 0)) n
  let exit (w : WordPath n) : ℝ := if compactExit s R J n m w then 1 else 0
  let sq (j : ℕ) (w : WordPath n) : ℝ := (scaledLevel s R (sourceLevel m j w) - ref j 0) ^ 2
  let bound (j : ℕ) (w : WordPath n) : ℝ := contact j + euler j + (L / R * C) * sq j w + outside j * exit w
  have ha : 0 ≤ a := by unfold a; positivity
  have hrow (j : ℕ) (hj : j ≤ n) : rowNorm (r j) ≤ T := by
    refine (backwardRow_norm_le ha hM D (terminalScoreRow d (ref n 0)) hj hD).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by unfold rowNorm; positivity)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (mul_nonneg ha hM)
  have hstart (w : WordPath n) : pathFluctuation g n m R ref 0 w = 0 := by
    funext i
    fin_cases i
    · change (m : ℝ) * spacing s - R * ref 0 0 = 0
      rw [hx₀, scaledLevel]
      field_simp [hR.ne']
      ring
    · change (0 : ℝ) / R - R * ref 0 1 = 0
      rw [hA₀, mul_zero, zero_div, sub_zero]
  have hlocal (w : WordPath n) (hw : 0 < pathWeight g n m w) (j : ℕ) (hj : j < n) (i : Fin 2) :
      |stepDefect g n m R L ref D j w i| ≤ bound j w := by
    let l := levelAt m hj.le w
    let y := scaledLevel s R l
    have hlevel := levelAt_stationary H g hm hj.le hw
    have hsplit : stepDefect g n m R L ref D j w i =
        (fluctuationDrift g R l i - (L / R) * Fdrift y i) +
        ((L / R) * Fdrift (ref j 0) i - R * (ref (j + 1) i - ref j i)) +
        (L / R) * (Fdrift y i - Fdrift (ref j 0) i - D j i * (y - ref j 0)) := by
      unfold stepDefect sourceLevel
      rw [dite_eq_left hj]
      change fluctuationDrift g R l i - R * (ref (j + 1) i - ref j i) - (L / R) * D j i * (y - ref j 0) = _
      ring
    have hsquare : sq j w = (y - ref j 0) ^ 2 := by unfold sq sourceLevel; rw [dite_eq_left hj]
    have hexit₀ : 0 ≤ exit w := by unfold exit; split <;> norm_num
    have hsquare₀ : 0 ≤ (L / R * C) * sq j w := by unfold sq; positivity
    by_cases hy : y ∈ J
    · rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _)) |>.trans ?_
      rw [abs_mul (L / R), abs_of_nonneg (div_nonneg hL hR.le)]
      calc
        _ ≤ contact j + euler j + (L / R) * (C * (y - ref j 0) ^ 2) :=
          add_le_add (add_le_add (hcontact j hj l hlevel.2 hlevel.1 hy i) (heuler j hj i))
            (mul_le_mul_of_nonneg_left (hTaylor j hj y hy i) (div_nonneg hL hR.le))
        _ ≤ bound j w := by
          unfold bound
          rw [hsquare, mul_assoc]
          exact le_add_of_nonneg_right (mul_nonneg (ho₀ j hj) hexit₀)
    · have hexit : exit w = 1 := by unfold exit; rw [ite_eq_left (show compactExit s R J n m w from ⟨j, hj, hy⟩)]
      have heq : stepDefect g n m R L ref D j w i =
          (fluctuationDrift g R l i - (L / R) * (Fdrift (ref j 0) i + D j i * (y - ref j 0))) +
          ((L / R) * Fdrift (ref j 0) i - R * (ref (j + 1) i - ref j i)) := by
        unfold stepDefect sourceLevel
        rw [dite_eq_left hj]
        change fluctuationDrift g R l i - R * (ref (j + 1) i - ref j i) - (L / R) * D j i * (y - ref j 0) = _
        ring
      rw [heq]
      exact (abs_add_le _ _).trans ((add_le_add (houtside j hj l hlevel.2 hlevel.1 hy i)
        (heuler j hj i)).trans (by unfold bound; rw [hexit, mul_one]; linarith only [hc₀ j hj, hsquare₀]))
  have hpoint (w : WordPath n) (hw : 0 < pathWeight g n m w) :
      |projectedScore g n m R (ref n 0) (R ^ 2 * ref n 1) w -
        projectedSum g (scoreInnovationRow d R L ref D n) n m w| ≤
      T * ∑ j ∈ Finset.range n, bound j w := by
    rw [projectedScore_eq_transport g n m hR L ref D hw, hstart w]
    change |rowPair (r 0) 0 + ∑ j ∈ Finset.range n, rowPair (r (j + 1)) (stepDefect g n m R L ref D j w)| ≤ _
    have hz : rowPair (r 0) 0 = 0 := by simp [rowPair]
    rw [hz, zero_add, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have hb : 0 ≤ bound j w := (abs_nonneg _).trans (hlocal w hw j hj' 0)
    exact (rowPair_abs_le _ _ (hlocal w hw j hj')).trans
      (mul_le_mul_of_nonneg_right (hrow (j + 1) (Nat.succ_le_of_lt hj')) hb)
  have hmean (j : ℕ) : expectation H g n m (bound j) =
      (contact j + euler j) + (L / R * C) * expectation H g n m (sq j) +
        outside j * compactExitMass H g R J n m := by
    unfold bound
    rw [expectation_add, expectation_plus_const H g n m hm, expectation_mul, expectation_mul]
    rfl
  refine (expectation_mono_paths H g hm hpoint).trans_eq ?_
  rw [expectation_mul, expectation_sum]
  simp_rw [hmean, Finset.sum_add_distrib, ← Finset.mul_sum _ _ (L / R * C), ← Finset.sum_mul]
  rfl

/-- A drift cap valid on all reached levels supplies an exit allowance
without a Taylor estimate outside the compact band. -/
theorem exitDriftDefect_le (g : Gates F d) {R L M : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hs : 0 ≤ spacing s) {l m : ℕ} (hl : l ≤ m) {x rate slope driftCap rateCap : ℝ} (i : Fin 2)
    (hD : |slope| ≤ M) (hactual : |fluctuationDrift g R l i| ≤ driftCap) (href : |rate| ≤ rateCap) :
    |fluctuationDrift g R l i - (L / R) * (rate + slope * (scaledLevel s R l - x))| ≤
      driftCap + (L / R) * (rateCap + M * (scaledLevel s R m + |x|)) := by
  have hy : 0 ≤ scaledLevel s R l := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hs) hR.le
  have hm : scaledLevel s R l ≤ scaledLevel s R m :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hs) hR.le
  have hdev : |scaledLevel s R l - x| ≤ scaledLevel s R m + |x| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hy]
    exact add_le_add_left hm _
  refine (abs_sub _ _).trans (add_le_add hactual ?_)
  rw [abs_mul, abs_of_nonneg (div_nonneg hL hR.le)]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hL hR.le)
  refine (abs_add_le _ _).trans (add_le_add href ?_)
  rw [abs_mul]
  exact mul_le_mul hD hdev (abs_nonneg _) ((abs_nonneg _).trans hD)

/-- Add the quadratic capacity expansion and moving center to the
projected-score comparison, in `L¹` of the original walk measure. -/
theorem centeredScore_transport_l1 (H : StationaryDomain d) (g : Gates F d) (n m : ℕ)
    (hm : m ∈ stationaryUsed d) {R : ℝ} (hR : 0 < R) (x reference center : ℝ)
    (row : ℕ → Fin 2 → ℝ) {b : ℝ}
    (hb : expectation H g n m (fun w =>
      |projectedScore g n m R x reference w - projectedSum g row n m w|) ≤ b) :
    (∫ w, |centeredScore g n m R center w - projectedSum g row n m w| ∂walkMeasure g n m) ≤
      b + (d.rate / R) * expectation H g n m (fun w => massFluctuation (s := s) n m R x w ^ 2) +
        (Real.log 2 / R + |(reference - R ^ 2 * d.rate * x ^ 2) / R - center|) := by
  let Z := projectedScore g n m R x reference
  let Y := projectedSum g row n m
  let sq (w : WordPath n) := massFluctuation (s := s) n m R x w ^ 2
  let c := Real.log 2 / R + |(reference - R ^ 2 * d.rate * x ^ 2) / R - center|
  have hpoint (w : WordPath n) : |centeredScore g n m R center w - Y w| ≤
      c + (|Z w - Y w| + (d.rate / R) * sq w) := by
    have h := centeredScore_error g n m hR x reference center w (M := |massFluctuation (s := s) n m R x w|)
      le_rfl
    calc
      _ ≤ |centeredScore g n m R center w - Z w| + |Z w - Y w| := abs_sub_le _ _ _
      _ ≤ _ := (add_le_add_left h _).trans_eq (by unfold sq c; rw [sq_abs]; ring)
  rw [integral_walkMeasure H g n m hm]
  refine (expectation_mono_paths H g hm (fun w _ => hpoint w)).trans ?_
  rw [expectation_plus_const H g n m hm, expectation_add, expectation_mul]
  exact (add_le_add_right (add_le_add_left hb _) c).trans_eq (by ring)

/-- The three bulk error rates from Volume V after summing a mesh of
length at most `K`, for use with the compact-exit charge. -/
theorem walkDriftCharges_le_rates (n : ℕ) {R L K C Ccontact Ceuler Cmass massSq : ℝ}
    (hR : 0 < R) (hL : 0 ≤ L) (hC : 0 ≤ C) (hcontact₀ : 0 ≤ Ccontact) (heuler₀ : 0 ≤ Ceuler)
    (hmass₀ : 0 ≤ Cmass) (hcount : (n : ℝ) * L ≤ K * R ^ 2) (contact euler : ℕ → ℝ)
    (hcontact : ∀ j < n, contact j ≤ Ccontact * L ^ 3 / R ^ 3)
    (heuler : ∀ j < n, euler j ≤ Ceuler * L ^ 2 / R ^ 3)
    (hmass : massSq ≤ (n : ℝ) * Cmass / R ^ 2) :
    (∑ j ∈ Finset.range n, (contact j + euler j)) + (L / R * C) * massSq ≤
      K * (Ccontact * L ^ 2 / R + Ceuler * L / R + C * Cmass / R) := by
  have hsum : (∑ j ∈ Finset.range n, (contact j + euler j)) ≤
      (n : ℝ) * (Ccontact * L ^ 3 / R ^ 3 + Ceuler * L ^ 2 / R ^ 3) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range n) fun j hj =>
        add_le_add (hcontact j (Finset.mem_range.mp hj)) (heuler j (Finset.mem_range.mp hj)))
  calc
    _ ≤ (n : ℝ) * (Ccontact * L ^ 3 / R ^ 3 + Ceuler * L ^ 2 / R ^ 3) +
        (L / R * C) * ((n : ℝ) * Cmass / R ^ 2) :=
      add_le_add hsum (mul_le_mul_of_nonneg_left hmass (by positivity))
    _ = ((n : ℝ) * L) * ((Ccontact * L ^ 2 + Ceuler * L + C * Cmass) / R ^ 3) := by
      field_simp [hR.ne']
    _ ≤ (K * R ^ 2) * ((Ccontact * L ^ 2 + Ceuler * L + C * Cmass) / R ^ 3) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      field_simp [hR.ne']

end QG.Scalar.Evaporation.AutonomousScoreTransport
