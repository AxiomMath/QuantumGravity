import QG.Scalar.Laboratory.Resets.ResetSchwartzLadders
import QG.Scalar.Laboratory.Resets.JoinedHermite
import QG.Scalar.Laboratory.Resets.PhaseVacuumNumberAction
import QG.Oscillator.PolyScale

/-! First number graph control for a finite reset head. -/

noncomputable section

open MeasureTheory Filter
open scoped SchwartzMap BigOperators Topology

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Spectral
open private coordinateId coordL2 numberAction from QG.Scalar.Laboratory.Resets.ResetNumber
open private scale_mul_raise_realize from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private normalized_factor from QG.Scalar.Laboratory.Resets.PhaseVacuumNumberAction
open private weighted_create_bound weighted_annihilate_bound from QG.Oscillator.Weights

variable {n : ℕ}

private abbrev cCore (n : ℕ) := core one_pos (coordinateId n)
private abbrev num (n : ℕ) := numberOp one_pos (coordinateId n) 1
private abbrev cWeight (n : ℕ) := weight one_pos (coordinateId n) (powerWeight 1)

private def coreLadder : Fin n ⊕ Fin n → Module.End ℂ (CorePoly n)
  | .inl i => annihilate 1 i
  | .inr i => create 1 i

private theorem coreLadder_realize (i : Fin n ⊕ Fin n) (p : CorePoly n) :
    resetSchwartzLadder i (schwartzRealize one_pos p) =
      schwartzRealize one_pos (coreLadder i p) := by
  cases i with
  | inl i =>
    apply SchwartzMap.injective_toLp 2 (volume : Measure (Coord n))
    rw [resetSchwartzLadder_lower]
    change coordL2 (coordinateLowerSchwartz i (schwartzRealize one_pos p)) =
      cCore n (annihilate 1 i p)
    rw [coordinateLowerSchwartz_toLp, normalizedLower_realize]
  | inr i =>
    rw [resetSchwartzLadder_raise]
    exact scale_mul_raise_realize i p

private theorem coreLadder_weighted (k : ℕ) (i : Fin n ⊕ Fin n) (p : CorePoly n) :
    ‖cCore n (weight one_pos (coordinateId n) (halfWeight k) (coreLadder i p))‖ ≤
      (2 : ℝ)^k * ‖cCore n (weight one_pos (coordinateId n) (halfWeight (k + 1)) p)‖ := by
  cases i with
  | inl i => exact weighted_annihilate_bound one_pos (coordinateId n) k i p
  | inr i => exact weighted_create_bound one_pos (coordinateId n) k i p

private theorem coreTwoLadders_bound (i j : Fin n ⊕ Fin n) (p : CorePoly n) :
    ‖cCore n (coreLadder i (coreLadder j p))‖ ≤ 2 * ‖cCore n (cWeight n p)‖ := by
  have h0 : halfWeight (n := n) 0 = fun _ => (1 : ℝ) := funext fun _ => pow_zero _
  have h2 : halfWeight (n := n) 2 = powerWeight 1 := halfWeight_even 1
  have h := (coreLadder_weighted 0 i (coreLadder j p)).trans
    (mul_le_mul_of_nonneg_left (coreLadder_weighted 1 j p) (by positivity))
  simpa only [h0, h2, weight_one, Module.End.one_apply, pow_zero, pow_one, one_mul] using h

private theorem number_factor_rows (f : 𝓢(Coord n, ℂ)) :
    numberAction f = ∑ i : Fin n,
      resetSchwartzLadder (.inr i) (resetSchwartzLadder (.inl i) f) := by
  rw [normalized_factor]
  simp only [resetSchwartzLadder_lower, resetSchwartzLadder_raise]
  rfl

private theorem numberGraph_core_transfer
    (V : Unitary (oscillatorSpace n) (oscillatorSpace n)) {C : ℝ}
    (h : ∀ p : CorePoly n, ∃ y, Graph (num n) (V (cCore n p)) y ∧
      ‖y‖ ≤ C * ‖cCore n (cWeight n p)‖) :
    ∀ {x w}, Graph (num n) x w → ∃ y, Graph (num n) (V x) y ∧ ‖y‖ ≤ C * ‖w‖ := by
  intro x w hw
  let i := cCore n
  let a := i.comp (cWeight n)
  let b := (unitaryOp V).toLinearMap.comp i
  let c := (num n).toFun.comp (b.codRestrict (num n).domain fun p => (h p).choose_spec.1.choose)
  have hg (p : CorePoly n) : Graph (num n) (b p) (c p) :=
    ⟨(h p).choose_spec.1.choose, rfl⟩
  have hn (p : CorePoly n) : ‖c p‖ ≤ C * ‖a p‖ := by
    rw [graphUnique (hg p) (h p).choose_spec.1]
    exact (h p).choose_spec.2
  obtain ⟨s, y, t, hi, ho, ht, htNorm⟩ :=
    graph_approx_of_core_bounds (numberOp_closed one_pos (coordinateId n) 1) i a b c C hg
      (fun p => numberGraph_norm_le one_pos (coordinateId n) 1 (hg p)) hn
      ((numberOp_core one_pos (coordinateId n) 1 x w).mp hw)
  have hxy : y = V x := tendsto_nhds_unique ho.fst_nhds
    ((V.continuous.tendsto x).comp hi.fst_nhds)
  exact ⟨t, hxy ▸ ht, htNorm⟩

/-- A fixed finite reset head preserves the maximal first number graph.
The bound uses just the finite ladder rows of this head. -/
theorem resetHead_firstNumberGraph {U : ResetSchwartzOp n}
    (hU : ResetSchwartzPreservesLadders U) (V : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (hV : ∀ f, (U f).toLp 2 volume = V (f.toLp 2 volume)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {x w}, Graph (num n) x w →
      ∃ y, Graph (num n) (V x) y ∧ ‖y‖ ≤ C * ‖w‖ := by
  obtain ⟨rows, hr⟩ := hU.rows
  let mass := ∑ i : Fin n, ∑ j, ∑ k, ‖rows (.inl i) j * rows (.inr i) k‖
  refine ⟨1 + 2 * mass, ?_, numberGraph_core_transfer V ?_⟩
  · have hm : 0 ≤ mass := by positivity
    linarith
  intro p
  let f := schwartzRealize one_pos p
  have hv : (show (oscillatorSpace n).E from coordL2 (U f)) = V (cCore n p) := hV f
  have hg : Graph (num n) (V (cCore n p))
      (coordL2 (U f) + coordL2 (numberAction (U f))) :=
    (congrArg (fun z : (oscillatorSpace n).E =>
      Graph (num n) z (coordL2 (U f) + coordL2 (numberAction (U f)))) hv).mp
        (coordinateSchwartz_numberGraph (U f))
  refine ⟨_, hg, ?_⟩
  let L := SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume
  have ht (i : Fin n) :
      resetSchwartzLadder (.inr i) (resetSchwartzLadder (.inl i) (U f)) =
        ∑ j, ∑ k, (rows (.inl i) j * rows (.inr i) k) •
          U (resetSchwartzLadder k (resetSchwartzLadder j f)) := by
    rw [hr (.inl i), hr (.inr i)]
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  have hcore (j k : Fin n ⊕ Fin n) :
      L (U (resetSchwartzLadder k (resetSchwartzLadder j f))) =
        V (cCore n (coreLadder k (coreLadder j p))) := by
    rw [SchwartzMap.toLpCLM_apply, hV]
    simp only [f, coreLadder_realize]
    rfl
  change ‖L (U f) + L (numberAction (U f))‖ ≤ _
  rw [number_factor_rows, map_sum]
  simp only [ht, map_sum, map_smul, hcore]
  have hx : ‖L (U f)‖ ≤ ‖cCore n (cWeight n p)‖ := by
    calc
      _ = ‖V (cCore n p)‖ := congrArg (fun v : (oscillatorSpace n).E => ‖v‖) hv
      _ = ‖cCore n p‖ := V.norm_map _
      _ ≤ _ := numberGraph_norm_le one_pos (coordinateId n) 1
        (numberOp_poly one_pos (coordinateId n) 1 p)
  have hsum : ‖∑ i : Fin n, ∑ j, ∑ k, (rows (.inl i) j * rows (.inr i) k) •
      V (cCore n (coreLadder k (coreLadder j p)))‖ ≤ 2 * mass * ‖cCore n (cWeight n p)‖ := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j, ∑ k, ‖rows (.inl i) j * rows (.inr i) k‖ *
          (2 * ‖cCore n (cWeight n p)‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_smul, V.norm_map]
        exact mul_le_mul_of_nonneg_left (coreTwoLadders_bound k j p) (norm_nonneg _)
      _ = _ := by
        simp only [← Finset.sum_mul, mass]
        ring
  exact (norm_add_le _ _).trans ((add_le_add hx hsum).trans_eq (by ring))

end QG.Scalar.Laboratory
