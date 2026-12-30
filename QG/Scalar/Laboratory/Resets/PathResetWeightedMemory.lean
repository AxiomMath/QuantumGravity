import QG.Scalar.Laboratory.Paths.PathPacketNumber
import QG.Scalar.Laboratory.Resets.ResetAmplifiedNumberGraph
import QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy
import QG.Spectral.Weights

/-! Additive occupation graphs for the installed memory packet and field reads. -/

noncomputable section

open Filter
open scoped BigOperators InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Spectral Recognition
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private occupationGrid from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private shiftedNumberSchwartz shiftedNumberSchwartz_graph from QG.Scalar.Laboratory.Resets.ResetNumberRotation
open private normSq_columns from QG.Scalar.Laboratory.Resets.ResetAmplifiedNumberGraph
open private resetFieldRead_columns from QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy

set_option autoImplicit false

private def weightedMemoryLabel {n : ℕ} (d : ℕ) (W : Fin n → ℝ) (a : Occupation n) : ℝ :=
  (1 + ∑ i, W i * (a i : ℝ)) ^ d

private abbrev weightedMemoryNumber {n : ℕ} (d : ℕ) (W : Fin n → ℝ) :=
  (basisSpectrum (occupationGrid n) (weightedMemoryLabel d W)).operator

private theorem weightedMemoryLabel_append {n m : ℕ} (d : ℕ) (W : Fin n → ℝ) (V : Fin m → ℝ)
    (a : Occupation n) (b : Occupation m) :
    weightedMemoryLabel d (Fin.append W V) (joinOccupation a b) =
      (1 + ∑ i, W i * (a i : ℝ) + ∑ j, V j * (b j : ℝ)) ^ d := by
  simp only [weightedMemoryLabel, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    joinOccupation_left, joinOccupation_right, add_assoc]

variable {c : Constants} {l : Layout} {r : ℝ} {n : ℕ}

/-- The installed packet paired with the field vacuum has the same bound
for every set of field weights and all finite coordinate regulators. -/
theorem pathPacket_weightedNumberPowerGraph (R : Reset l r c) (d : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ (n : ℕ) (W : Fin n → ℝ)
      (C : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n + 4)))
      (_ : C.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n + 4))
      (_ : ∀ (q p : Coord n) (u v : Coord 4),
        C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
          C.right.pull (unitaryOp (H := pathMemory) (weylCoord 1 u v)) =
            unitaryOp (H := oscillatorSpace (n + 4)) (weylCoord 1 (joinCoord q u) (joinCoord p v))),
      ∃ y, Graph (weightedMemoryNumber d (Fin.append W (fun _ : Fin 4 => (1 : ℝ))))
        (C.pair (coordinateVacuum n) (pathPacketVector R)) y ∧ ‖y‖ ≤ D := by
  let w : pathMemory.E := coordL2 (shiftedNumberSchwartz^[d] (pathPacketSchwartz R))
  have hw : Graph (numberOp one_pos (coordinateId 4) d) (pathPacketVector R) w := by
    rw [← pathPacketSchwartz_toLp]
    exact shiftedNumberSchwartz_graph d (pathPacketSchwartz R)
  refine ⟨‖w‖, norm_nonneg _, fun n W C hV hW => ⟨C.pair (coordinateVacuum n) w, ?_, ?_⟩⟩
  · apply (basisOperator (occupationGrid (n + 4)) _ _ _).mpr
    intro j
    obtain ⟨⟨a, b⟩, rfl⟩ := (joinOccupationEquiv n 4).surjective j
    have hb := (numberOp_graph one_pos (coordinateId 4) d _ _).mp hw b
    erw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply] at hb
    simp only [HilbertBasis.repr_apply_apply]
    change ⟪occupationGrid (n + 4) (joinOccupation a b), C.pair (occupationGrid n 0) w⟫_ℂ =
      (weightedMemoryLabel d (Fin.append W (fun _ : Fin 4 => (1 : ℝ))) (joinOccupation a b) : ℂ) *
        ⟪occupationGrid (n + 4) (joinOccupation a b), C.pair (occupationGrid n 0) (pathPacketVector R)⟫_ℂ
    erw [← joinedHermite_pair C hV hW a b, C.inner, C.inner, hb]
    by_cases ha : a = 0
    · subst a
      have hLabel : weightedMemoryLabel d (Fin.append W (fun _ : Fin 4 => (1 : ℝ)))
          (joinOccupation (0 : Occupation n) b) = powerWeight d b := by
        simp [weightedMemoryLabel_append, powerWeight, Oscillator.level, Nat.cast_sum]
      simp only [orthonormal_iff_ite.mp (occupationGrid n).orthonormal, ite_true, one_mul, hLabel]
      rfl
    · rw [(occupationGrid n).orthonormal.2 ha, zero_mul, zero_mul, mul_zero]
  · have hInner : ⟪C.pair (coordinateVacuum n) w, C.pair (coordinateVacuum n) w⟫_ℂ = ⟪w,w⟫_ℂ := by
      rw [C.inner]
      change ⟪occupationGrid n 0, occupationGrid n 0⟫_ℂ * ⟪w,w⟫_ℂ = ⟪w,w⟫_ℂ
      simp only [orthonormal_iff_ite.mp (occupationGrid n).orthonormal, ite_true, one_mul]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hInner, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

variable (J : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n + 4)))
variable (hBasis : ∀ a b, J.pair (occupationGrid n a) (occupationGrid 4 b) =
  occupationGrid (n + 4) (joinOccupation a b))

include hBasis in
private theorem fieldWeightedGraph_pair (d : ℕ) (W : Fin n → ℝ)
    {u y : (oscillatorSpace n).E} (h : Graph (weightedMemoryNumber d W) u y) (v : pathMemory.E) :
    Graph (weightedMemoryNumber d (Fin.append W (fun _ : Fin 4 => (0 : ℝ))))
      (J.pair u v) (J.pair y v) := by
  apply (basisOperator (occupationGrid (n + 4)) _ _ _).mpr
  intro j
  obtain ⟨⟨a, b⟩, rfl⟩ := (joinOccupationEquiv n 4).surjective j
  have ha := (basisOperator (occupationGrid n) _ _ _).mp h a
  simp only [HilbertBasis.repr_apply_apply] at ha ⊢
  change ⟪occupationGrid (n + 4) (joinOccupation a b), J.pair y v⟫_ℂ =
    (weightedMemoryLabel d (Fin.append W (fun _ : Fin 4 => (0 : ℝ))) (joinOccupation a b) : ℂ) *
      ⟪occupationGrid (n + 4) (joinOccupation a b), J.pair u v⟫_ℂ
  erw [← hBasis a b, J.inner, J.inner, ha]
  rw [weightedMemoryLabel_append]
  simp only [weightedMemoryLabel, zero_mul, Finset.sum_const_zero, add_zero, mul_assoc]

include hBasis in
private theorem fieldWeightedGraph_read_core (d : ℕ) (W : Fin n → ℝ)
    (P : Op (oscillatorSpace n)) (B : ℝ)
    (hP : ∀ {u y}, Graph (weightedMemoryNumber d W) u y → (ev u P).re ≤ B * ‖y‖ ^ 2)
    (p : CorePoly (n + 4)) {y : (oscillatorSpace (n + 4)).E}
    (hy : Graph (weightedMemoryNumber d (Fin.append W (fun _ : Fin 4 => (0 : ℝ))))
      (core one_pos (coordinateId (n + 4)) p) y) :
    (ev (core one_pos (coordinateId (n + 4)) p) (J.left.pull P)).re ≤ B * ‖y‖ ^ 2 := by
  classical
  obtain ⟨s, q, hq, -⟩ := joinedHermite_columns J hBasis p
  let f (j : s) := core one_pos (coordinateId n) (q j)
  let g (j : s) := core one_pos (coordinateId n) (weight one_pos (coordinateId n) (weightedMemoryLabel d W) (q j))
  let v (j : s) := occupationGrid 4 j
  have hv : Orthonormal ℂ v := (occupationGrid 4).orthonormal.comp Subtype.val Subtype.val_injective
  have hx : core one_pos (coordinateId (n + 4)) p = ∑ j : s, J.pair (f j) (v j) := hq
  have hG (j : s) : Graph (weightedMemoryNumber d W) (f j) (g j) :=
    weight_graph one_pos (coordinateId n) (weightedMemoryLabel d W) (q j)
  have hSum : Graph (weightedMemoryNumber d (Fin.append W (fun _ : Fin 4 => (0 : ℝ))))
      (∑ j : s, J.pair (f j) (v j)) (∑ j : s, J.pair (g j) (v j)) := by
    simpa only [one_smul] using graphSum Finset.univ (fun _ : s => (1 : ℂ))
      (fun j => fieldWeightedGraph_pair J hBasis d W (hG j) (v j))
  have hy' : y = ∑ j : s, J.pair (g j) (v j) := graphUnique (hx ▸ hy) hSum
  rw [hx, hy', resetFieldRead_columns J f v hv, Complex.re_sum, normSq_columns J g v hv, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hP (hG j)

/-- A bounded test on the field keeps its graph estimate after pullback
through the original field and four-slot memory split. -/
theorem pathWeightedNumberPower_left_read
    (hV : J.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n + 4))
    (hW : ∀ (q p : Coord n) (u v : Coord 4),
      J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := pathMemory) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n + 4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (d : ℕ) (W : Fin n → ℝ) (hw : ∀ i, 1 ≤ W i) (P : Op (oscillatorSpace n)) {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ {u y}, Graph (weightedMemoryNumber d W) u y → (ev u P).re ≤ B * ‖y‖ ^ 2)
    {u y : (oscillatorSpace (n + 4)).E}
    (hy : Graph (weightedMemoryNumber d (Fin.append W (fun _ : Fin 4 => (1 : ℝ)))) u y) :
    (ev u (J.left.pull P)).re ≤ B * ‖y‖ ^ 2 := by
  let W₀ := Fin.append W (fun _ : Fin 4 => (0 : ℝ))
  let W₁ := Fin.append W (fun _ : Fin 4 => (1 : ℝ))
  have hDom (a : Occupation (n + 4)) :
      |weightedMemoryLabel d W₀ a| ≤ 1 * |weightedMemoryLabel d W₁ a| := by
    obtain ⟨⟨f, m⟩, rfl⟩ := (joinOccupationEquiv n 4).surjective a
    change |weightedMemoryLabel d W₀ (joinOccupation f m)| ≤ 1 * |weightedMemoryLabel d W₁ (joinOccupation f m)|
    simp only [W₀, W₁, weightedMemoryLabel_append, zero_mul, Finset.sum_const_zero, add_zero, one_mul]
    have hField : 0 ≤ 1 + ∑ i, W i * (f i : ℝ) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (hw i)) (Nat.cast_nonneg _))
    have hMem : 0 ≤ ∑ i, (m i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [abs_of_nonneg (pow_nonneg hField _), abs_of_nonneg (pow_nonneg (add_nonneg hField hMem) _)]
    exact pow_le_pow_left₀ hField (le_add_of_nonneg_right hMem) _
  obtain ⟨z, hz, hzNorm⟩ := weight_graph_dominated one_pos (coordinateId (n + 4)) zero_le_one hDom hy
  have hCore := (basisDiagonal (occupationGrid (n + 4)) (weightedMemoryLabel d W₀)).core (basisTotal _) freqMeas
  change IsGraphCore (weightedMemoryNumber d W₀) (Submodule.span ℂ (Set.range (occupationGrid (n + 4))) : Set _) at hCore
  rw [span_occupationBasis one_pos (coordinateId (n + 4))] at hCore
  obtain ⟨a, b, hAB, ha, hb⟩ := hCore.approximate hz
  let A := J.left.pull P
  have hRead : Tendsto (fun j => (ev (a j) A).re) atTop (𝓝 ((ev u A).re)) :=
    (Complex.continuous_re.tendsto _).comp (ha.inner (𝕜 := ℂ) ((A.continuous.tendsto _).comp ha))
  have hBound : (ev u A).re ≤ B * ‖z‖ ^ 2 := by
    refine le_of_tendsto_of_tendsto hRead ((hb.norm.pow 2).const_mul B) (Eventually.of_forall fun j => ?_)
    obtain ⟨p, hp⟩ := (hAB j).1
    have hpGraph := (hAB j).2
    change (ev (a j) A).re ≤ B * ‖b j‖ ^ 2
    rw [← hp] at hpGraph ⊢
    exact fieldWeightedGraph_read_core J (joinedHermite_pair J hV hW) d W P B hP p hpGraph
  exact hBound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (by simpa only [one_mul] using hzNorm) _) hB)

end QG.Scalar.Laboratory
