import QG.Scalar.Scattering.UpperClock.Operators.UpperCellPairEstimate
import QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

/-! The finite-count base dynamics of a compressed upper energy cell. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay RadialGroup LogMass QG.Scalar.Scattering

open private countP countCore mem_countCore from QG.Scalar.Scattering.UpperClock.Operators.UpperCellGroup
open private adjoint_commute_of_projection cellRadial_cell_left
  from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private lowerClock_selfAdjoint_of_skew
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}

private def upperCellInput (F : CellFrame.Data x M X) (j : ℕ) : Op x.H :=
  compress d V F j * cellProjection x M j

private theorem upperCellInput_cell (F : CellFrame.Data x M X) (j : ℕ) :
    cellProjection x M j * upperCellInput (d := d) (V := V) F j =
      upperCellInput (d := d) (V := V) F j := by
  rw [upperCellInput, ← mul_assoc, (compress_cell_commute F j).symm.eq,
    mul_assoc, cellProjection_idempotent]

private theorem upperCellInput_count (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (j : ℕ) {n : ℕ} {u : x.H.E} (hu : finiteCount x n u) :
    finiteCount x n (upperCellInput (d := d) (V := V) F j u) :=
  compress_finiteCount F hc j n (cellProjection_count x M j n hu)

private theorem upperCellInput_energy (F : CellFrame.Data x M X) (j : ℕ) (u : x.H.E) :
    boundedEnergy x (c.mass * M.edge (j+1)) (upperCellInput (d := d) (V := V) F j u) := by
  have h := DFunLike.congr_fun (upperCellInput_cell (d := d) (V := V) F j) u
  change cellProjection x M j (upperCellInput (d := d) (V := V) F j u) = _ at h
  rw [← h]
  exact cellProjection_boundedEnergy x M j _

private theorem upperCellInput_adjoint_count (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (j : ℕ) {n : ℕ} {v : x.H.E} (hv : finiteCount x n v) :
    finiteCount x n ((upperCellInput (d := d) (V := V) F j).adjoint v) := by
  let E := countP x n
  obtain ⟨hP, hL⟩ := hc j _ measurableSet_Iic
  have hd : Commute (compress d V F j) E :=
    ((Commute.one_left E).sub_left hL).mul_left ((Commute.one_left E).sub_left hP)
  have he : IsSelfAdjoint E := x.F.number.symm _ measurableSet_Iic
  have hD := adjoint_commute_of_projection hd he
  have hvD : finiteCount x n ((compress d V F j).adjoint v) := by
    change E ((compress d V F j).adjoint v) = _
    exact (DFunLike.congr_fun hD.symm.eq v).trans (congrArg (compress d V F j).adjoint hv)
  rw [upperCellInput, show (compress d V F j * cellProjection x M j).adjoint =
    cellProjection x M j * (compress d V F j).adjoint from by
      change star (compress d V F j * cellProjection x M j) = _
      rw [star_mul, (cellProjection_selfAdjoint x M j).star_eq]
      rfl]
  exact cellProjection_count x M j n hvD

private def upperCellSandwich (D B K : Op x.H) : Op x.H :=
  (Complex.I / 4) • (D.adjoint * (B * K + K * B) * D)

private theorem upperCellSandwich_apply (D B K : Op x.H) (v : x.H.E) :
    upperCellSandwich D B K v = (Complex.I / 4) • D.adjoint (B (K (D v)) + K (B (D v))) := rfl

private theorem upperCellSandwich_selfAdjoint {D B K : Op x.H} (hB : star B = -B)
    (hK : IsSelfAdjoint K) : IsSelfAdjoint (upperCellSandwich D B K) := by
  have hs : star (B * K + K * B) = -(B * K + K * B) := by
    rw [star_add, star_mul, star_mul, hB, hK.star_eq, mul_neg, neg_mul, ← neg_add, add_comm]
  have hd : star (D.adjoint * (B * K + K * B) * D) =
      -(D.adjoint * (B * K + K * B) * D) := by
    rw [star_mul, star_mul, hs]
    change D.adjoint * (-(B*K+K*B) * star (star D)) = _
    rw [star_star, neg_mul, mul_neg, mul_assoc]
  change star ((Complex.I / 4) • _) = _
  rw [star_smul, hd, star_div₀, show star (4 : ℂ) = 4 by simp,
    show star Complex.I = -Complex.I from Complex.conj_I, neg_div, smul_neg, neg_smul, neg_neg]
  rfl

private theorem upperCellSandwich_norm (D B K : Op x.H) :
    ‖upperCellSandwich D B K‖ ≤ (‖D.adjoint‖ * ‖B‖ * ‖D‖ / 2) * ‖K‖ := by
  have h₁ : ‖B*K + K*B‖ ≤ 2 * ‖B‖ * ‖K‖ := by
    calc
      _ ≤ ‖B*K‖ + ‖K*B‖ := norm_add_le _ _
      _ ≤ ‖B‖ * ‖K‖ + ‖K‖ * ‖B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by ring
  have h₂ : ‖D.adjoint * (B*K + K*B) * D‖ ≤ ‖D.adjoint‖ * (2 * ‖B‖ * ‖K‖) * ‖D‖ := by
    calc
      _ ≤ ‖D.adjoint * (B*K+K*B)‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ ‖D.adjoint‖ * ‖B*K+K*B‖ * ‖D‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ _ := by gcongr
  rw [upperCellSandwich, norm_smul, norm_div, Complex.norm_I, Complex.norm_ofNat]
  convert mul_le_mul_of_nonneg_left h₂ (by norm_num : 0 ≤ (1 / 4 : ℝ)) using 1; ring

private def upperCellInputCore (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (j : ℕ) (u : collisionCoreSubmodule x) : collisionCoreSubmodule x :=
  ⟨upperCellInput (d := d) (V := V) F j u, u.property.choose, c.mass * M.edge (j+1), upperCellInput_energy F j u,
    upperCellInput_count F hc j u.property.choose_spec.choose_spec.2⟩

private def upperCellRadialInputCore (F : CellFrame.Data x M X) (hc : CompressionCount d V F)
    (T : Carrier x ϑ width) (j : ℕ) (u : collisionCoreSubmodule x) : collisionCoreSubmodule x :=
  ⟨cellRadial (M := M) T j (upperCellInput (d := d) (V := V) F j u),
    cellRadial_collisionCore T j (upperCellInputCore F hc j u).property⟩

private def upperCellBaseValue (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ)
    (u : collisionCoreSubmodule x) : x.H.E :=
  (Complex.I/4) • (upperCellInput (d := d) (V := V) F j).adjoint
    (cellRadial (M := M) T j (L.operator (upperCellInputCore F hc j u)) +
      L.operator (upperCellRadialInputCore F hc T j u))

private theorem upperCellBaseValue_count (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ)
    (u : collisionCoreSubmodule x) {n : ℕ} (hu : finiteCount x n u) :
    finiteCount x (n+1) (upperCellBaseValue L F hc T j u) := by
  have hD : finiteCount x n (upperCellInputCore F hc j u) := upperCellInput_count F hc j hu
  have hB : finiteCount x n (upperCellRadialInputCore F hc T j u) := cellRadial_finiteCount T j n hD
  have h₁ := cellRadial_finiteCount (M := M) T j (n+1) (L.count _ hD)
  have h₂ := L.count _ hB
  have hsum : finiteCount x (n+1)
      (cellRadial (M := M) T j (L.operator (upperCellInputCore F hc j u)) +
        L.operator (upperCellRadialInputCore F hc T j u)) := by
    unfold finiteCount at h₁ h₂ ⊢
    rw [map_add, h₁, h₂]
  have he := upperCellInput_adjoint_count F hc j hsum
  unfold finiteCount at he ⊢
  rw [upperCellBaseValue, map_smul, he]

private def upperCellBaseCut (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (T : Carrier x ϑ width) (j N : ℕ) : Op x.H :=
  upperCellSandwich (upperCellInput (d := d) (V := V) F j) (cellRadial (M := M) T j)
    (L.compression (c.mass * M.edge (j+1)) N)

private theorem upperCellBaseCut_eq (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) {n N : ℕ}
    (hN : n+1 ≤ N) (u : collisionCoreSubmodule x) (hu : finiteCount x n u) :
    upperCellBaseCut (d := d) (V := V) L F T j N u = upperCellBaseValue L F hc T j u := by
  have h₁ := L.compression_eq_core (upperCellInputCore F hc j u)
    (upperCellInput_energy F j u) (upperCellInput_count F hc j hu) hN
  have h₂ := L.compression_eq_core (upperCellRadialInputCore F hc T j u)
    (cellRadial_boundedEnergy T j _) (cellRadial_finiteCount T j n (upperCellInput_count F hc j hu)) hN
  change L.compression _ N (upperCellInput (d := d) (V := V) F j u) = _ at h₁
  change L.compression _ N (cellRadial (M := M) T j (upperCellInput (d := d) (V := V) F j u)) = _ at h₂
  rw [upperCellBaseCut, upperCellSandwich_apply, h₁, h₂]
  rfl

private theorem upperCellBaseCut_stable (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) {n N : ℕ}
    (hN : n+1 ≤ N) {v : x.H.E} (hv : finiteCount x n v) :
    ∃ u : collisionCoreSubmodule x, (u : x.H.E) = cellProjection x M j v ∧
      finiteCount x n u ∧ upperCellBaseCut (d := d) (V := V) L F T j N v = upperCellBaseValue L F hc T j u := by
  let P := cellProjection x M j
  let u : collisionCoreSubmodule x := ⟨P v, n, c.mass * M.edge (j+1),
    cellProjection_boundedEnergy x M j v, cellProjection_count x M j n hv⟩
  have hD : upperCellInput (d := d) (V := V) F j (P v) = upperCellInput (d := d) (V := V) F j v := by
    change compress d V F j (P (P v)) = compress d V F j (P v)
    rw [show P (P v) = P v from DFunLike.congr_fun (cellProjection_idempotent x M j) v]
  have hn : finiteCount x n u := cellProjection_count x M j n hv
  refine ⟨u, rfl, hn, ?_⟩
  rw [← upperCellBaseCut_eq L F hc T j hN u hn]
  simp only [upperCellBaseCut, upperCellSandwich_apply]
  change _ = (Complex.I/4) • (upperCellInput (d := d) (V := V) F j).adjoint
    (cellRadial (M := M) T j (L.compression _ N (upperCellInput (d := d) (V := V) F j (P v))) +
      L.compression _ N (cellRadial (M := M) T j (upperCellInput (d := d) (V := V) F j (P v))))
  rw [hD]

private def upperCellBaseCountAction (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (hT : star T.op = -T.op) (j : ℕ) :
    FiniteCount.Action x.H := by
  let D := upperCellInput (d := d) (V := V) F j
  let B := cellRadial (M := M) T j
  let E := c.mass * M.edge (j+1)
  let C := ‖D.adjoint‖ * ‖B‖ * ‖D‖ / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine {
    core := countCore x
    mono := fun n m h v hv => (mem_countCore x m v).mpr (finiteCount_mono h ((mem_countCore x n v).mp hv))
    dense := (dense_collisionCore x).mono (by
      rintro v ⟨n, _, _, hn⟩
      exact Set.mem_iUnion.mpr ⟨n, (mem_countCore x n v).mpr hn⟩)
    compression := upperCellBaseCut (d := d) (V := V) L F T j
    selfAdjoint := fun N => upperCellSandwich_selfAdjoint (cellRadial_skew T j hT)
      (L.compression_selfAdjoint E N)
    C := 1 + C * L.compressionConstant E
    C_pos := by linarith [mul_nonneg hC (L.compressionConstant_pos E).le]
    norm_le := ?_
    propagate := ?_
    consistent := ?_ }
  · intro N
    calc
      _ ≤ C * ‖L.compression E N‖ := upperCellSandwich_norm _ _ _
      _ ≤ C * (L.compressionConstant E * ((N : ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (L.compression_norm_le E N) hC
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · intro N n v hN hv
    obtain ⟨u, _, hu, he⟩ := upperCellBaseCut_stable L F hc T j hN ((mem_countCore x n v).mp hv)
    rw [he]
    exact (mem_countCore x (n+1) _).mpr (upperCellBaseValue_count L F hc T j u hu)
  · intro N n v hN hv
    obtain ⟨u, hu, _, he⟩ := upperCellBaseCut_stable L F hc T j hN ((mem_countCore x n v).mp hv)
    obtain ⟨w, hw, _, hf⟩ := upperCellBaseCut_stable L F hc T j (le_rfl : n+1 ≤ n+1)
      ((mem_countCore x n v).mp hv)
    rw [he, hf, show u = w from Subtype.ext (hu.trans hw.symm)]

end QG.Canonical.UpperClock
