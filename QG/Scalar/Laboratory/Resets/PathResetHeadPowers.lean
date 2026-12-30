import QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph
import QG.Scalar.Laboratory.Resets.ResetNumberRotation

/-! Integer number graph bounds on the fixed finite reset head. -/

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap Topology

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Spectral
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private cCore coreLadder coreLadder_realize coreLadder_weighted number_factor_rows
  from QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph
open private shiftedNumberSchwartz shiftedNumberSchwartz_graph from QG.Scalar.Laboratory.Resets.ResetNumberRotation

variable {n : ℕ}

private abbrev headWeight (n d : ℕ) := weight one_pos (coordinateId n) (powerWeight d)

private def headRealize (n : ℕ) : CorePoly n →ₗ[ℂ] 𝓢(Coord n, ℂ) where
  toFun := schwartzRealize one_pos
  map_add' p q := by
    ext x
    exact congrFun ((realize 1).map_add p q) x
  map_smul' a p := by
    ext x
    exact congrFun ((realize 1).map_smul a p) x

private theorem coreLadder_pair_bound (d : ℕ) (i j : Fin n ⊕ Fin n) (p : CorePoly n) :
    ‖cCore n (headWeight n d (coreLadder i (coreLadder j p)))‖ ≤
      ((2 : ℝ) ^ (2*d) * 2 ^ (2*d+1)) * ‖cCore n (headWeight n (d+1) p)‖ := by
  have h := (coreLadder_weighted (2*d) i (coreLadder j p)).trans
    (mul_le_mul_of_nonneg_left (coreLadder_weighted (2*d+1) j p) (by positivity))
  rw [halfWeight_even, show 2*d+1+1 = 2*(d+1) by omega, halfWeight_even, ← mul_assoc] at h
  exact h

private theorem headNumber_core_transfer (d : ℕ)
    (V : Unitary (oscillatorSpace n) (oscillatorSpace n)) {C : ℝ}
    (h : ∀ p : CorePoly n, ∃ y, Graph (numberOp one_pos (coordinateId n) d) (V (cCore n p)) y ∧
      ‖y‖ ≤ C * ‖cCore n (headWeight n d p)‖) :
    ∀ {x w}, Graph (numberOp one_pos (coordinateId n) d) x w →
      ∃ y, Graph (numberOp one_pos (coordinateId n) d) (V x) y ∧ ‖y‖ ≤ C * ‖w‖ := by
  intro x w hw
  let N := numberOp one_pos (coordinateId n) d
  let i := cCore n
  let a := i.comp (headWeight n d)
  let b := (unitaryOp V).toLinearMap.comp i
  let c := N.toFun.comp (b.codRestrict N.domain fun p => (h p).choose_spec.1.choose)
  have hg (p : CorePoly n) : Graph N (b p) (c p) := ⟨(h p).choose_spec.1.choose, rfl⟩
  have hn (p : CorePoly n) : ‖c p‖ ≤ C * ‖a p‖ := by
    rw [graphUnique (hg p) (h p).choose_spec.1]
    exact (h p).choose_spec.2
  obtain ⟨s, y, t, hi, ho, ht, htNorm⟩ :=
    graph_approx_of_core_bounds (numberOp_closed one_pos (coordinateId n) d) i a b c C hg
      (fun p => numberGraph_norm_le one_pos (coordinateId n) d (hg p)) hn
      ((numberOp_core one_pos (coordinateId n) d x w).mp hw)
  have hxy : y = V x := tendsto_nhds_unique ho.fst_nhds
    ((V.continuous.tendsto x).comp hi.fst_nhds)
  exact ⟨t, hxy ▸ ht, htNorm⟩

/-- A fixed finite reset head preserves every integer number graph on its
maximal domain. The constant uses the order and the finite ladder rows. -/
theorem pathResetHead_numberPowers {U : ResetSchwartzOp n}
    (hU : ResetSchwartzPreservesLadders U) (V : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (hV : ∀ f, (U f).toLp 2 volume = V (f.toLp 2 volume)) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x w}, Graph (numberOp one_pos (coordinateId n) d) x w →
      ∃ y, Graph (numberOp one_pos (coordinateId n) d) (V x) y ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨rows, hr⟩ := hU.rows
  let mass := ∑ i : Fin n, ∑ j, ∑ k, ‖rows (.inl i) j * rows (.inr i) k‖
  let Q (p : CorePoly n) :=
    (∑ i : Fin n, ∑ j, ∑ k, (rows (.inl i) j * rows (.inr i) k) •
      coreLadder k (coreLadder j p)) + p
  have hRows (i : Fin n) (f : 𝓢(Coord n, ℂ)) :
      resetSchwartzLadder (.inr i) (resetSchwartzLadder (.inl i) (U f)) =
        U (∑ j, ∑ k, (rows (.inl i) j * rows (.inr i) k) •
          resetSchwartzLadder k (resetSchwartzLadder j f)) := by
    rw [hr (.inl i), hr (.inr i)]
    congr 1
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hStep (p : CorePoly n) :
      shiftedNumberSchwartz (U (headRealize n p)) = U (headRealize n (Q p)) := by
    rw [shiftedNumberSchwartz, number_factor_rows]
    simp only [hRows, ← map_sum U, ← map_add U]
    congr 1
    simp only [Q, map_add, map_sum, map_smul]
    change _ = _ + schwartzRealize one_pos p
    simp only [show ∀ q : CorePoly n, headRealize n q = schwartzRealize one_pos q from fun _ => rfl,
      coreLadder_realize]
  let K (j : ℕ) : ℝ := (2 : ℝ) ^ (2*j) * 2 ^ (2*j+1)
  have hK (j : ℕ) : 0 ≤ K j := by dsimp only [K]; positivity
  have hMass : 0 ≤ mass := by dsimp only [mass]; positivity
  have hQ (j : ℕ) (p : CorePoly n) :
      ‖cCore n (headWeight n j (Q p))‖ ≤ (K j * mass + 1) * ‖cCore n (headWeight n (j+1) p)‖ := by
    let W := cCore n ∘ₗ headWeight n j
    let Y := ‖cCore n (headWeight n (j+1) p)‖
    have hp : ‖W p‖ ≤ Y := by
      simpa only [W, Y, LinearMap.comp_apply, halfWeight_even] using
        halfWeight_mono_norm one_pos (coordinateId n) (show 2*j ≤ 2*(j+1) by omega) p
    have hs : ‖∑ i : Fin n, ∑ a, ∑ b, (rows (.inl i) a * rows (.inr i) b) •
        W (coreLadder b (coreLadder a p))‖ ≤ K j * mass * Y := by
      calc
        _ ≤ ∑ i : Fin n, ∑ a, ∑ b, ‖rows (.inl i) a * rows (.inr i) b‖ * (K j * Y) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (coreLadder_pair_bound j b a p) (norm_nonneg _)
        _ = _ := by
          simp only [← Finset.sum_mul, mass]
          ring
    change ‖W (Q p)‖ ≤ _
    simp only [Q, map_add, map_sum, map_smul]
    exact (norm_add_le _ _).trans ((add_le_add hs hp).trans_eq (by simp only [add_mul, one_mul, Y]))
  have hCore (p : CorePoly n) :
      (show (oscillatorSpace n).E from coordL2 (U (headRealize n p))) = V (cCore n p) :=
    hV (headRealize n p)
  have hIter (j : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ p : CorePoly n,
      ‖coordL2 (shiftedNumberSchwartz^[j] (U (headRealize n p)))‖ ≤
        C * ‖cCore n (headWeight n j p)‖ := by
    induction j with
    | zero =>
      refine ⟨1, le_rfl, fun p => ?_⟩
      have h0 : powerWeight (n := n) 0 = fun _ => (1 : ℝ) := funext fun _ => pow_zero _
      calc
        _ = ‖V (cCore n p)‖ := congrArg (fun z : (oscillatorSpace n).E => ‖z‖) (hCore p)
        _ = ‖cCore n p‖ := V.norm_map _
        _ ≤ _ := by simp only [one_mul, headWeight, h0, weight_one, Module.End.one_apply, le_rfl]
    | succ j ih =>
      obtain ⟨C, hC, hc⟩ := ih
      have hOne : 1 ≤ K j * mass + 1 := le_add_of_nonneg_left (mul_nonneg (hK j) hMass)
      refine ⟨C * (K j * mass + 1), one_le_mul_of_one_le_of_one_le hC hOne, fun p => ?_⟩
      rw [Function.iterate_succ_apply, hStep, mul_assoc]
      exact (hc (Q p)).trans (mul_le_mul_of_nonneg_left (hQ j p) (zero_le_one.trans hC))
  obtain ⟨C, hC, hNorm⟩ := hIter d
  refine ⟨C, hC, headNumber_core_transfer d V (fun p => ?_)⟩
  let y := coordL2 (shiftedNumberSchwartz^[d] (U (headRealize n p)))
  have hg : Graph (numberOp one_pos (coordinateId n) d) (V (cCore n p)) y :=
    (congrArg (fun z : (oscillatorSpace n).E => Graph (numberOp one_pos (coordinateId n) d) z y)
      (hCore p)).mp (shiftedNumberSchwartz_graph d (U (headRealize n p)))
  exact ⟨y, hg, hNorm p⟩

end QG.Scalar.Laboratory
