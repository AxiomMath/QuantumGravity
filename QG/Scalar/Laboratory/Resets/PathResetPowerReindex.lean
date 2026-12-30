import QG.Scalar.Laboratory.Resets.PathResetReindexedRows
import QG.Scalar.Laboratory.Resets.PathResetPowerAmplification

/-! Spectator-independent weighted number powers in the original reset coordinates. -/

noncomputable section

open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Witness Spectral Recognition
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private indexOccupation indexOccupation_surjective indexUnitary indexRepr
  from QG.Scalar.Laboratory.Resets.ResetMemoryReindex

set_option autoImplicit false

private theorem reindex_weight_graph {n m : ℕ} (e : Fin n ≃ Fin m)
    (a : Occupation m → ℝ) (b : Occupation n → ℝ)
    (he : ∀ u, b (indexOccupation e u) = a u) (x y : (oscillatorSpace m).E) :
    Graph (basisSpectrum (occupationGrid n) b).operator (indexUnitary e x) (indexUnitary e y) ↔
      Graph (basisSpectrum (occupationGrid m) a).operator x y := by
  rw [basisOperator, basisOperator]
  constructor
  · intro h u
    simpa only [indexRepr, he] using h (indexOccupation e u)
  · intro h v
    obtain ⟨u, rfl⟩ := indexOccupation_surjective e v
    simpa only [indexRepr, he] using h u

/-- In the original field and memory order, an ordinary fixed-head power
bound controls every weighted number graph whose field weights are at least
one. The constant uses only the head graph bound, the power, and the
maximum of the fixed head weights and one. -/
theorem resetReindexedRotation_weightedNumberPowerGraph
    (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ w i) (m d : ℕ)
    (U : Unitary (oscillatorSpace (m + 4)) (oscillatorSpace (m + 4)))
    {A : ℝ} (hA : 0 ≤ A)
    (hU : ∀ {x y}, Graph (numberOp one_pos (coordinateId (m + 4)) d) x y →
      ∃ z, Graph (numberOp one_pos (coordinateId (m + 4)) d) (U x) z ∧ ‖z‖ ≤ A * ‖y‖) :
    ∃ D ≥ (0 : ℝ), ∀ (k : ℕ)
      (C : Split (oscillatorSpace (m + 4)) (oscillatorSpace k) (oscillatorSpace (m + 4 + k)))
      (_ : C.pair (coordinateVacuum (m + 4)) (coordinateVacuum k) = coordinateVacuum (m + 4 + k))
      (_ : ∀ (q p : Coord (m + 4)) (u v : Coord k),
        C.left.pull (unitaryOp (H := oscillatorSpace (m + 4)) (weylCoord 1 q p)) *
          C.right.pull (unitaryOp (H := oscillatorSpace k) (weylCoord 1 u v)) =
            unitaryOp (H := oscillatorSpace (m + 4 + k))
              (weylCoord 1 (joinCoord q u) (joinCoord p v))),
      let W : Fin (m + k + 4) → ℝ :=
        Fin.append (fun i : Fin (m + k) => w i.val) (fun _ : Fin 4 => (1 : ℝ))
      let T := (basisSpectrum (occupationGrid (m + k + 4))
        (fun v => (1 + ∑ i, W i * (v i : ℝ)) ^ d)).operator
      ∀ {x y}, Graph T x y →
        ∃ z, Graph T (resetReindexedRotation C U x) z ∧ ‖z‖ ≤ D * ‖y‖ := by
  classical
  let weights : Finset ℝ := insert 1 ((Finset.univ : Finset (Fin m)).image (fun i => w i.val))
  have hOne : (1 : ℝ) ∈ weights := Finset.mem_insert_self _ _
  let K := weights.max' ⟨1, hOne⟩
  have hK : 1 ≤ K := Finset.le_max' _ _ hOne
  have hK₀ := zero_le_one.trans hK
  have hwK (i : Fin m) : w i.val ≤ K := by
    have hi : w i.val ∈ weights :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun j : Fin m => w j.val) (Finset.mem_univ i))
    exact Finset.le_max' weights (w i.val) hi
  refine ⟨K ^ d * (2 ^ d * (A + 1)), by positivity, ?_⟩
  intro k C hV hW W T x y hy
  let e := resetMemoryIndex m k
  let E := resetMemoryReindex m k
  let Q := pathLiftRotation C U
  let working (v : Occupation (m + 4 + k)) := (1 + ∑ i, W (e i) * (v i : ℝ)) ^ d
  let original (v : Occupation (m + k + 4)) := (1 + ∑ i, W i * (v i : ℝ)) ^ d
  let head (i : Fin (m + 4)) := W (e (Fin.castAdd k i))
  let tail (b : Occupation k) := ∑ j, W (e (Fin.natAdd (m + 4) j)) * (b j : ℝ)
  have hW₁ (i : Fin (m + k + 4)) : 1 ≤ W i := by
    cases i using Fin.addCases with
    | left j =>
      change 1 ≤ Fin.append (fun i : Fin (m + k) => w i.val) (fun _ : Fin 4 => (1 : ℝ))
        (Fin.castAdd 4 j)
      rw [Fin.append_left]
      exact hw _
    | right j =>
      change 1 ≤ Fin.append (fun i : Fin (m + k) => w i.val) (fun _ : Fin 4 => (1 : ℝ))
        (Fin.natAdd (m + k) j)
      rw [Fin.append_right]
  have hHead₁ (i : Fin (m + 4)) : 1 ≤ head i := hW₁ _
  have hHeadK (i : Fin (m + 4)) : head i ≤ K := by
    cases i using Fin.addCases with
    | left j =>
      change W (resetMemoryIndex m k (Fin.castAdd k (Fin.castAdd 4 j))) ≤ K
      rw [resetMemoryIndex_head]
      change Fin.append (fun i : Fin (m + k) => w i.val) (fun _ : Fin 4 => (1 : ℝ))
        (Fin.castAdd 4 (Fin.castAdd k j)) ≤ K
      rw [Fin.append_left]
      exact hwK j
    | right j =>
      change W (resetMemoryIndex m k (Fin.castAdd k (Fin.natAdd m j))) ≤ K
      rw [resetMemoryIndex_memory]
      change Fin.append (fun i : Fin (m + k) => w i.val) (fun _ : Fin 4 => (1 : ℝ))
        (Fin.natAdd (m + k) j) ≤ K
      rw [Fin.append_right]
      exact hK
  have hTail (b : Occupation k) : 0 ≤ tail b :=
    Finset.sum_nonneg fun j _ => mul_nonneg (zero_le_one.trans (hW₁ _)) (Nat.cast_nonneg _)
  have hLabels (v : Occupation (m + k + 4)) : working (indexOccupation e v) = original v := by
    apply congrArg (fun r : ℝ => (1 + r) ^ d)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hSplit (a : Occupation (m + 4)) (b : Occupation k) :
      working (joinOccupation a b) = (1 + ∑ i, head i * (a i : ℝ) + tail b) ^ d := by
    dsimp only [working, head, tail]
    rw [Fin.sum_univ_add]
    simp only [joinOccupation_left, joinOccupation_right, add_assoc]
  have hBounds (j : Occupation (m + 4 + k)) :
      |resetSpectatorPower d tail j| ≤ (1 : ℝ) * |working j| ∧
        |working j| ≤ K ^ d * |resetSpectatorPower d tail j| := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (joinOccupationEquiv (m + 4) k).surjective j
    have hJoin : resetSpectatorPower d tail ((joinOccupationEquiv (m + 4) k) (a,b)) =
        (1 + (Oscillator.level a : ℝ) + tail b) ^ d := by
      simp only [resetSpectatorPower, Equiv.symm_apply_apply]
    rw [hJoin, show (joinOccupationEquiv (m + 4) k) (a,b) = joinOccupation a b from rfl, hSplit]
    have hLow : (Oscillator.level a : ℝ) ≤ ∑ i, head i * (a i : ℝ) := by
      rw [Oscillator.level, Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_left (Nat.cast_nonneg _) (hHead₁ i)
    have hHigh : (∑ i, head i * (a i : ℝ)) ≤ K * (Oscillator.level a : ℝ) := by
      rw [Oscillator.level, Nat.cast_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hHeadK i) (Nat.cast_nonneg _)
    have hLeft : 0 ≤ 1 + (Oscillator.level a : ℝ) + tail b := by positivity [hTail b]
    have hRight : 0 ≤ 1 + ∑ i, head i * (a i : ℝ) + tail b :=
      hLeft.trans (add_le_add_left (add_le_add_right hLow 1) (tail b))
    have hUpper : 1 + ∑ i, head i * (a i : ℝ) + tail b ≤
        K * (1 + (Oscillator.level a : ℝ) + tail b) := by
      calc
        _ ≤ K + K * (Oscillator.level a : ℝ) + K * tail b := by
          exact add_le_add (add_le_add hK hHigh) (le_mul_of_one_le_left (hTail b) hK)
        _ = _ := by ring
    rw [one_mul, abs_of_nonneg (pow_nonneg hLeft _), abs_of_nonneg (pow_nonneg hRight _)]
    refine ⟨pow_le_pow_left₀ hLeft (add_le_add_left (add_le_add_right hLow 1) (tail b)) _, ?_⟩
    rw [← mul_pow]
    exact pow_le_pow_left₀ hRight hUpper _
  have hWorking : Graph (basisSpectrum (occupationGrid (m + 4 + k)) working).operator
      (E x) (E y) := (reindex_weight_graph e original working hLabels x y).mpr hy
  obtain ⟨p, hp, hpNorm⟩ := weight_graph_dominated one_pos (coordinateId (m + 4 + k))
    zero_le_one (fun j => (hBounds j).1) hWorking
  obtain ⟨q, hq, hqNorm⟩ := resetAmplified_spectatorPowerGraph C (joinedHermite_pair C hV hW)
    U Q (pathLiftRotation_pair C U) d hA hU tail hTail hp
  obtain ⟨z, hz, hzNorm⟩ := weight_graph_dominated one_pos (coordinateId (m + 4 + k))
    (pow_nonneg hK₀ _) (fun j => (hBounds j).2) hq
  refine ⟨E.symm z, ?_, ?_⟩
  · apply (reindex_weight_graph e original working hLabels _ _).mp
    change Graph (basisSpectrum (occupationGrid (m + 4 + k)) working).operator
      (E (E.symm (Q (E x)))) (E (E.symm z))
    rw [E.apply_symm_apply, E.apply_symm_apply]
    exact hz
  · rw [E.symm.norm_map, mul_assoc]
    refine hzNorm.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK₀ _))
    exact hqNorm.trans (mul_le_mul_of_nonneg_left (by simpa only [E.norm_map, one_mul] using hpNorm)
      (by positivity))

end QG.Scalar.Laboratory
