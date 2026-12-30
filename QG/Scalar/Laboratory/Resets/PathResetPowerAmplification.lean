import QG.Scalar.Laboratory.Resets.ResetAmplifiedNumberGraph
import QG.Spectral.Weights

/-! Fixed-head integer number estimates with arbitrary nonnegative spectator costs. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Witness Spectral Recognition
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private cCore from QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph
open private joinOccupation_level from QG.Scalar.Laboratory.Resets.JoinedNumberGraph
open private normSq_columns from QG.Scalar.Laboratory.Resets.ResetAmplifiedNumberGraph

set_option autoImplicit false

variable {n m : ℕ}

/-- A joint number-power weight with ordinary head occupations and an
independent nonnegative spectator cost for each tail occupation. -/
def resetSpectatorPower (d : ℕ) (tail : Occupation m → ℝ) (a : Occupation (n + m)) : ℝ :=
  let p := (joinOccupationEquiv n m).symm a
  (1 + (level p.1 : ℝ) + tail p.2) ^ d

private def shiftedPower (d : ℕ) (t : ℝ) (a : Occupation n) : ℝ :=
  (1 + (level a : ℝ) + t) ^ d

private abbrev shiftedNumber (n d : ℕ) (t : ℝ) :=
  (basisSpectrum (cBasis n) (shiftedPower d t)).operator

private theorem shiftedPower_upper (d : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s + t) ^ d ≤ 2 ^ d * (s ^ d + t ^ d) := by
  have hmax : s + t ≤ 2 * max s t := by
    linarith [le_max_left s t, le_max_right s t]
  calc
    _ ≤ (2 * max s t) ^ d := pow_le_pow_left₀ (add_nonneg hs ht) hmax _
    _ = 2 ^ d * (max s t) ^ d := mul_pow _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total s t with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg hs _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg ht _)

private theorem shiftedGraph_of_number {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {x y : (oscillatorSpace n).E}
    (hy : Graph (numberOp one_pos (coordinateId n) d) x y) :
    ∃ z, Graph (shiftedNumber n d t) x z ∧
      ‖z‖ ≤ 2 ^ d * (‖y‖ + t ^ d * ‖x‖) := by
  let weightLabel : Occupation n → ℝ := fun a => powerWeight d a + t ^ d
  have hweightLabel : Graph (basisSpectrum (cBasis n) weightLabel).operator x (y + (↑(t ^ d) : ℂ) • x) := by
    apply (basisOperator (cBasis n) weightLabel _ _).mpr
    intro a
    have hy' := (numberOp_graph one_pos (coordinateId n) d _ _).mp hy a
    simp only [HilbertBasis.repr_apply_apply] at hy' ⊢
    rw [inner_add_right, inner_smul_right, hy']
    simp only [weightLabel, Complex.ofReal_add]
    ring
  have hle (a : Occupation n) : |shiftedPower d t a| ≤ (2 : ℝ) ^ d * |weightLabel a| := by
    have hs : 0 ≤ 1 + (level a : ℝ) := by positivity
    dsimp only [shiftedPower, weightLabel]
    rw [abs_of_nonneg (pow_nonneg (add_nonneg hs ht) _),
      abs_of_nonneg (add_nonneg (powerWeight_pos _ _).le (pow_nonneg ht _))]
    exact shiftedPower_upper d hs ht
  obtain ⟨z, hz, hNz⟩ := weight_graph_dominated one_pos (coordinateId n)
    (by positivity : 0 ≤ (2 : ℝ) ^ d) hle hweightLabel
  refine ⟨z, hz, hNz.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simpa only [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht _)] using
    norm_add_le y ((↑(t ^ d) : ℂ) • x)

private theorem shifted_number_control {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {x y : (oscillatorSpace n).E} (hy : Graph (shiftedNumber n d t) x y) :
    (∃ z, Graph (numberOp one_pos (coordinateId n) d) x z ∧ ‖z‖ ≤ ‖y‖) ∧
      t ^ d * ‖x‖ ≤ ‖y‖ := by
  have hpos (a : Occupation n) : 0 ≤ shiftedPower d t a := pow_nonneg (by positivity) _
  have hHead (a : Occupation n) : |powerWeight d a| ≤ (1 : ℝ) * |shiftedPower d t a| := by
    rw [abs_of_pos (powerWeight_pos _ _), one_mul, abs_of_nonneg (hpos a)]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right ht) _
  have hTail (a : Occupation n) : |t ^ d| ≤ (1 : ℝ) * |shiftedPower d t a| := by
    rw [abs_of_nonneg (pow_nonneg ht _), one_mul, abs_of_nonneg (hpos a)]
    exact pow_le_pow_left₀ ht (le_add_of_nonneg_left (by positivity)) _
  obtain ⟨z, hz, hNz⟩ := weight_graph_dominated one_pos (coordinateId n) zero_le_one hHead hy
  obtain ⟨u, hu, hNu⟩ := weight_graph_dominated one_pos (coordinateId n) zero_le_one hTail hy
  have hi : Graph (basisSpectrum (cBasis n) (fun _ => t ^ d)).operator x
      ((↑(t ^ d) : ℂ) • x) := by
    apply (basisOperator (cBasis n) _ _ _).mpr
    intro a
    simp only [HilbertBasis.repr_apply_apply, inner_smul_right]
  rw [graphUnique hu hi, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht _),
    one_mul] at hNu
  rw [← numberOp_eq] at hz
  exact ⟨⟨z, hz, by simpa only [one_mul] using hNz⟩, hNu⟩

private theorem shifted_number_transfer (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    {d : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ {x y}, Graph (numberOp one_pos (coordinateId n) d) x y →
      ∃ z, Graph (numberOp one_pos (coordinateId n) d) (U x) z ∧ ‖z‖ ≤ A * ‖y‖)
    {t : ℝ} (ht : 0 ≤ t) {x y : (oscillatorSpace n).E} (hy : Graph (shiftedNumber n d t) x y) :
    ∃ z, Graph (shiftedNumber n d t) (U x) z ∧ ‖z‖ ≤ (2 ^ d * (A + 1)) * ‖y‖ := by
  obtain ⟨⟨p, hp, hpNorm⟩, hTail⟩ := shifted_number_control ht hy
  obtain ⟨q, hq, hqNorm⟩ := hU hp
  obtain ⟨z, hz, hzNorm⟩ := shiftedGraph_of_number ht hq
  refine ⟨z, hz, hzNorm.trans ?_⟩
  rw [U.norm_map, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (add_le_add (hqNorm.trans (mul_le_mul_of_nonneg_left hpNorm hA)) hTail).trans_eq
    (by ring)

private theorem spectator_power_pair
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (hBasis : ∀ a b, J.pair (cBasis n a) (cBasis m b) = cBasis (n + m) (joinOccupation a b))
    (d : ℕ) (tail : Occupation m → ℝ) (b : Occupation m) {x y : (oscillatorSpace n).E}
    (hy : Graph (shiftedNumber n d (tail b)) x y) :
    Graph (basisSpectrum (cBasis (n + m)) (resetSpectatorPower (n := n) d tail)).operator
      (J.pair x (cBasis m b)) (J.pair y (cBasis m b)) := by
  classical
  apply (basisOperator (cBasis (n + m)) _ _ _).mpr
  intro j
  obtain ⟨⟨a, e⟩, rfl⟩ := (joinOccupationEquiv n m).surjective j
  have h := (basisOperator (cBasis n) _ _ _).mp hy a
  simp only [HilbertBasis.repr_apply_apply] at h ⊢
  change ⟪cBasis (n + m) (joinOccupation a e), _⟫_ℂ =
    (resetSpectatorPower d tail (joinOccupation a e) : ℂ) *
      ⟪cBasis (n + m) (joinOccupation a e), _⟫_ℂ
  simp only [← hBasis a e, J.inner, h]
  by_cases he : e = b
  · subst e
    have hWeight : resetSpectatorPower (n := n) d tail (joinOccupation a b) =
        shiftedPower d (tail b) a := by
      change resetSpectatorPower d tail ((joinOccupationEquiv n m) (a,b)) = _
      simp [resetSpectatorPower, shiftedPower]
    rw [hWeight, mul_assoc]
  · simp only [(cBasis m).orthonormal.2 he, mul_zero]

set_option maxHeartbeats 1000000 in
/-- A transfer bound on the fixed head controls any nonnegative spectator
occupation cost. The constant is independent of that cost and tail size. -/
theorem resetAmplified_spectatorPowerGraph
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (hBasis : ∀ a b, J.pair (cBasis n a) (cBasis m b) = cBasis (n + m) (joinOccupation a b))
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (V : Unitary (oscillatorSpace (n + m)) (oscillatorSpace (n + m)))
    (hPair : ∀ u v, V (J.pair u v) = J.pair (U u) v)
    (d : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ {x y}, Graph (numberOp one_pos (coordinateId n) d) x y →
      ∃ z, Graph (numberOp one_pos (coordinateId n) d) (U x) z ∧ ‖z‖ ≤ A * ‖y‖)
    (tail : Occupation m → ℝ) (ht : ∀ b, 0 ≤ tail b)
    {x y : (oscillatorSpace (n + m)).E}
    (hy : Graph (basisSpectrum (cBasis (n + m)) (resetSpectatorPower (n := n) d tail)).operator x y) :
    ∃ z, Graph (basisSpectrum (cBasis (n + m)) (resetSpectatorPower (n := n) d tail)).operator
      (V x) z ∧ ‖z‖ ≤ (2 ^ d * (A + 1)) * ‖y‖ := by
  classical
  let weightLabel := resetSpectatorPower (n := n) d tail
  let T := (basisSpectrum (cBasis (n + m)) weightLabel).operator
  have hCore := (basisDiagonal (cBasis (n + m)) weightLabel).core (basisTotal _) freqMeas
  change IsGraphCore T (Submodule.span ℂ (Set.range (cBasis (n + m))) : Set _) at hCore
  rw [span_occupationBasis one_pos (coordinateId (n + m))] at hCore
  refine extendGraphBound hCore (multClosed _ freqMeas)
    V.toLinearIsometry.toContinuousLinearMap (by positivity) ?_ hy
  rintro _ ⟨p, rfl⟩ w hw
  obtain ⟨s, q, hq, -⟩ := joinedHermite_columns J hBasis p
  let v (j : s) := cBasis m j
  let f (j : s) := cCore n (q j)
  have hx : cCore (n + m) p = ∑ j : s, J.pair (f j) (v j) := hq
  have hv : Orthonormal ℂ v := (cBasis m).orthonormal.comp Subtype.val Subtype.val_injective
  choose g hg _ using fun j : s =>
    shiftedGraph_of_number (ht j.1) (numberOp_poly one_pos (coordinateId n) d (q j))
  choose z hz hzNorm using fun j => shifted_number_transfer U hA hU (ht j.1) (hg j)
  have hSum {f g : s → (oscillatorSpace n).E}
      (h : ∀ j, Graph (shiftedNumber n d (tail j.1)) (f j) (g j)) :
      Graph T (∑ j : s, J.pair (f j) (v j)) (∑ j : s, J.pair (g j) (v j)) := by
    simpa only [one_smul] using graphSum Finset.univ (fun _ : s => (1 : ℂ))
      (fun j => spectator_power_pair J hBasis d tail j.1 (h j))
  have hw' : w = ∑ j : s, J.pair (g j) (v j) := by
    have hh := hSum hg
    rw [← hx] at hh
    exact graphUnique hw hh
  refine ⟨∑ j : s, J.pair (z j) (v j), ?_, ?_⟩
  · change Graph T (V (cCore (n + m) p)) _
    rw [hx, map_sum]
    simp only [hPair]
    exact hSum hz
  · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).mp
    rw [hw', mul_pow, normSq_columns J z v hv, normSq_columns J g v hv, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (pow_le_pow_left₀ (norm_nonneg _) (hzNorm j) 2).trans_eq
      (mul_pow _ _ _)

/-- A fixed head bound for the (d)-th ordinary number power amplifies with
a constant depending only on the head bound and the power. -/
theorem resetAmplified_numberPowerGraph
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (hBasis : ∀ a b, J.pair (cBasis n a) (cBasis m b) = cBasis (n + m) (joinOccupation a b))
    (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (V : Unitary (oscillatorSpace (n + m)) (oscillatorSpace (n + m)))
    (hPair : ∀ u v, V (J.pair u v) = J.pair (U u) v)
    (d : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ {x y}, Graph (numberOp one_pos (coordinateId n) d) x y →
      ∃ z, Graph (numberOp one_pos (coordinateId n) d) (U x) z ∧ ‖z‖ ≤ A * ‖y‖)
    {x y : (oscillatorSpace (n + m)).E}
    (hy : Graph (numberOp one_pos (coordinateId (n + m)) d) x y) :
    ∃ z, Graph (numberOp one_pos (coordinateId (n + m)) d) (V x) z ∧
      ‖z‖ ≤ (2 ^ d * (A + 1)) * ‖y‖ := by
  have hWeight : resetSpectatorPower (n := n) d (fun b : Occupation m => (level b : ℝ)) =
      powerWeight d := by
    funext j
    obtain ⟨⟨a, b⟩, rfl⟩ := (joinOccupationEquiv n m).surjective j
    change resetSpectatorPower d (fun b : Occupation m => (level b : ℝ))
      ((joinOccupationEquiv n m) (a,b)) = powerWeight d (joinOccupation a b)
    simp only [resetSpectatorPower, Equiv.symm_apply_apply, powerWeight, joinOccupation_level, Nat.cast_add]
    congr 1
    ring
  rw [numberOp_eq] at hy ⊢
  rw [← hWeight] at hy ⊢
  exact resetAmplified_spectatorPowerGraph J hBasis U V hPair d hA hU _ (fun _ => Nat.cast_nonneg _) hy

end QG.Scalar.Laboratory
