import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixReturn
import QG.Scalar.Fields.Returns.Closing.RareReturnStoneTaylor

/-! Ordinary Weyl displacement on a returned bounded number slice. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Recognition QG.Witness
open QG.Canonical.StationFlags QG.Scalar.Fields
open private stationColumnMove from QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixColumns
open private stationOrdinaryLift stationOrdinaryLift_op
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationScaledOrbit stationLift_stone stationLift_zero
  from QG.Scalar.Measurements.Stations.Readout.StationQuadrature

set_option autoImplicit false

private theorem stationNumberMove_norm_le_one {H : Hilbert} {ι Key : Type}
    (R : Columns H (StationNumberLabel ι Key)) (i : ι) (n m : ℕ) :
    ‖stationNumberMove R i n m‖ ≤ 1 := by
  unfold stationNumberMove stationColumnMove
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact (mul_le_mul (LinearIsometry.norm_toContinuousLinearMap_le _)
    (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem stationBoundedQuadrature_norm_le {H : Hilbert} {ι Key : Type}
    (R : Columns H (StationNumberLabel ι Key)) (cap : ℕ) (j : AxisIndex ι) :
    ‖stationBoundedQuadrature R cap j‖ ≤ 2 * ((cap : ℝ) + 1)^2 := by
  have hSqrt : Real.sqrt ((cap : ℝ) + 1) ≤ (cap : ℝ) + 1 :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by linarith only [Nat.cast_nonneg (α := ℝ) cap]))
  have hMove (r : ℝ) (hr : r ≤ (cap : ℝ) + 1) (n m : ℕ) :
      ‖Real.sqrt r • stationNumberMove R j.1 n m‖ ≤ (cap : ℝ) + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (stationNumberMove_norm_le_one R j.1 n m)).trans
      ((Real.sqrt_le_sqrt hr).trans hSqrt)
  unfold stationBoundedQuadrature
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.range (cap + 1), (2 * ((cap : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' : (n : ℝ) ≤ (cap : ℝ) := by
        exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      dsimp only
      have hup := hMove ((n : ℝ) + 1) (by linarith) n (n + 1)
      have hdown := hMove (n : ℝ) (by linarith) n (n - 1)
      split
      · rw [norm_smul, Complex.norm_I, one_mul]
        exact (norm_sub_le _ _).trans ((add_le_add hup hdown).trans_eq (by ring))
      · exact (norm_add_le _ _).trans ((add_le_add hup hdown).trans_eq (by ring))
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]; ring

/-- On the returned image of an equipment-number slice, the ordinary
axis has a linear Weyl displacement bound with a polynomial cutoff cost. -/
theorem stationWeylAxis {c : Constants} {x : Realized c} {w : Field x}
    {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
    {R : Columns lab.equipment (StationNumberLabel ι Key)}
    {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
    {G : ℝ → AxisIndex ↥I → Amp} (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (D : Return lab T I G) (hF : StationSharpColumns (T := T) (R := R)
      (I := I) (key := key) F) (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (j : AxisIndex ↥I) (cap : ℕ) (v : lab.H.E)
    (hv : lab.split.right.pull (stationColumnProjection R {b | b.1 j.1.val ≤ cap}) v = v)
    (t : ℝ) :
    let u := stationPrefixReturned D F v
    ‖lab.split.left.pull (unitaryOp (x.F.D (t • G 0 j))) u - u‖ ≤
      2 * ((cap : ℝ) + 1)^2 * |t| * ‖v‖ := by
  intro u
  let B := stationBoundedQuadrature R cap (j.1.val,j.2)
  let z := stationPrefixReturned D F (lab.split.right.pull B v)
  let U := stationOrdinaryLift lab (G 0 j)
  let a := Real.sqrt (2 : ℝ)
  have ha : a ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hInv : a⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by dsimp only [a]; exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num))
  have hValid : Amplitude (G 0 j) := by
    rcases j with ⟨j,_|_⟩
    · exact (hG.1 j).1
    · exact (hG.1 j).2
  have hDeriv : HasDerivAt (fun r => stationScaledOrbit lab (G 0 j) r u) (Complex.I • z) 0 :=
    stationPrefixReturned_axis_derivative D hF j cap v hv
  have hScale : HasDerivAt (fun r : ℝ => a⁻¹ * r) a⁻¹ 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul a⁻¹
  have hOrbit (r : ℝ) : stationScaledOrbit lab (G 0 j) (a⁻¹ * r) u = U r u := by
    change U (a * (a⁻¹ * r)) u = U r u
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hAt : HasDerivAt (fun r => U r u) (Complex.I • (a⁻¹ • z)) 0 := by
    have h := (show HasDerivAt _ _ (a⁻¹ * (0 : ℝ)) by simpa only [mul_zero] using hDeriv).scomp 0 hScale
    change HasDerivAt (fun r => stationScaledOrbit lab (G 0 j) (a⁻¹ * r) u)
      (a⁻¹ • (Complex.I • z)) 0 at h
    simpa only [hOrbit, smul_comm a⁻¹ Complex.I] using h
  obtain ⟨A, hA, _⟩ := stationLift_stone w lab hValid
  have hGraph : Graph A.operator u (a⁻¹ • z) := (hA.2 _ _).mp hAt
  have hB : ‖lab.split.right.pull B‖ ≤ 2 * ((cap : ℝ) + 1)^2 :=
    (pullNorm lab.split.right.toOperation B).trans (stationBoundedQuadrature_norm_le R cap _)
  have hz : ‖a⁻¹ • z‖ ≤ (2 * ((cap : ℝ) + 1)^2) * ‖v‖ := by
    have haNonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg haNonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) hInv).trans ?_
    rw [show ‖z‖ = ‖lab.split.right.pull B v‖ from (stationPrefixReturned D F).norm_map _]
    exact ((lab.split.right.pull B).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg v))
  have h := rareReturn_stone_move hA hGraph 0 t
  change ‖U t u - U 0 u‖ ≤ |t - 0| * ‖a⁻¹ • z‖ at h
  rw [show U 0 u = u from stationLift_zero S hS lab _ u, sub_zero] at h
  have he : U t u = lab.split.left.pull (unitaryOp (x.F.D (t • G 0 j))) u :=
    DFunLike.congr_fun (stationOrdinaryLift_op lab _ t) u
  rw [← he]
  exact (h.trans (mul_le_mul_of_nonneg_left hz (abs_nonneg t))).trans_eq (by ring)

end QG.Scalar.Measurements.Stations
