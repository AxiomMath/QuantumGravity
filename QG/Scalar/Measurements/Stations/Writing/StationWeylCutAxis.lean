import QG.Scalar.Measurements.Stations.Writing.StationWeylAxis

/-! Ordinary Weyl commutator on a self-adjoint equipment compression. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Recognition
open QG.Canonical.StationFlags QG.Scalar.Fields
open QG.Scalar.Records (split_commute)
open private stationOrdinaryLift stationOrdinaryLift_op
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

/-- The two sides of the axis commutator pay the same returned displacement cost. -/
theorem stationWeylCutAxis (S : Sectors x.H) (hS : x.F = S.fock c.hbar)
    (D : Return lab T I G) (hF : StationSharpColumns (T := T) (R := R)
      (I := I) (key := key) F) (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    (cap : ℕ) (P : Op lab.equipment) (A : Op lab.H) (hA : IsSelfAdjoint A)
    (hn : ‖lab.split.right.pull P‖ ≤ 1)
    (hp : ∀ i : ↥I, ∀ v, lab.split.right.pull (stationColumnProjection R {b | b.1 i.val ≤ cap})
      (lab.split.right.pull P v) = lab.split.right.pull P v)
    (he : A = lab.split.right.pull P * unitaryOp (stationPrefixReturned D F) *
      lab.split.right.pull P) (j : AxisIndex ↥I) (t : ℝ) (v : lab.H.E) :
    let W := lab.split.left.pull (unitaryOp (x.F.D (t • G 0 j)))
    ‖W (A v) - A (W v)‖ ≤ 4 * ((cap : ℝ) + 1)^2 * |t| * ‖v‖ := by
  intro W
  let Q := lab.split.right.pull P
  let U := stationPrefixReturned D F
  let V := stationOrdinaryLift lab (G 0 j) t
  let C := 2 * ((cap : ℝ) + 1)^2 * |t|
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hQ (y : lab.H.E) : ‖Q y‖ ≤ ‖y‖ :=
    (Q.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) hn)
  have hComm (y : lab.H.E) : W (Q y) = Q (W y) :=
    DFunLike.congr_fun (split_commute lab.split (unitaryOp (x.F.D (t • G 0 j))) P).eq y
  have hOut (y : lab.H.E) : ‖W (A y) - A y‖ ≤ C * ‖y‖ := by
    rw [show A y = Q (U (Q y)) from DFunLike.congr_fun he y, hComm, ← map_sub]
    calc
      _ ≤ ‖W (U (Q y)) - U (Q y)‖ := hQ _
      _ ≤ C * ‖Q y‖ := stationWeylAxis S hS D hF hG j cap (Q y) (hp j.1 y) t
      _ ≤ _ := mul_le_mul_of_nonneg_left (hQ y) hC
  have hV : unitaryOp V = W := stationOrdinaryLift_op lab (G 0 j) t
  have hInv (y : lab.H.E) : ‖W.adjoint y - y‖ = ‖W y - y‖ := by
    rw [← hV, show (unitaryOp V).adjoint = unitaryOp V.symm from V.adjoint_eq_symm]
    change ‖V.symm y - y‖ = ‖V y - y‖
    rw [← V.norm_map (V.symm y - y), map_sub, V.apply_symm_apply, norm_sub_rev]
  have hIn : ‖A * (W - 1)‖ ≤ C := by
    rw [← ContinuousLinearMap.adjoint.norm_map (A * (W - 1))]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
    change ‖(star (A * (W - 1))) y‖ ≤ _
    rw [star_mul, star_sub, star_one]
    change ‖(W.adjoint - 1) (A.adjoint y)‖ ≤ _
    rw [show A.adjoint = A from hA.star_eq, sub_apply, one_apply_eq_self, hInv]
    exact hOut y
  have hDiff : W (A v) - A (W v) = (W (A v) - A v) - (A * (W - 1)) v := by
    simp only [mul_apply_eq_comp, sub_apply, one_apply_eq_self, map_sub]
    abel
  rw [hDiff]
  calc
    _ ≤ ‖W (A v) - A v‖ + ‖(A * (W - 1)) v‖ := norm_sub_le _ _
    _ ≤ C * ‖v‖ + C * ‖v‖ := add_le_add (hOut v)
      (((A * (W - 1)).le_opNorm v).trans (mul_le_mul_of_nonneg_right hIn (norm_nonneg v)))
    _ = _ := by dsimp only [C]; ring

end QG.Scalar.Measurements.Stations
