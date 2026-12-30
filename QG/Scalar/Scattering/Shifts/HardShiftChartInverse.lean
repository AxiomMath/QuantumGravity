import QG.Scalar.Scattering.Shifts.HardShiftChart
import QG.Scalar.Scattering.Shifts.HardShiftGeometry
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardShell

/-! Every outgoing point of the physical hard-shift support lies in
the exact double-boost chart. -/

noncomputable section
open Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

theorem hardShiftMask_complement_cone (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) : total k - nullVec (k 2) ∈ futureCone := by
  have hg := hardShiftMask_energyGap c hB hsmall hk hm
  change ‖(total k).2 - k 2‖ < energy k - radius k
  refine (norm_sub_le _ _).trans_lt ?_
  change ‖(total k).2‖ + radius k < energy k - radius k
  linarith [show 0 ≤ radius k from norm_nonneg _]

theorem exists_hardShiftTriple_eq {k : Shell 3} (hP : total k ∈ futureCone)
    (hq : total k - nullVec (k 2) ∈ futureCone) :
    ∃ n : Angle, hardShiftTriple (total k) (k 2) n = k := by
  let P := total k
  let q := k 2
  let Q := hardShiftComplement P q
  let f : Shell 2 := fun j => (rest P (nullVec (k j.castSucc))).2
  let L := Boson.inverseBoost (pairBoost P hP)
  have hn (j : Fin 2) : nullVec (f j) = L.L (nullVec (k j.castSucc)) :=
    (Boson.momentum_null L _).symm
  have hsum : (∑ j : Fin 2, nullVec (k j.castSucc)) = P - nullVec q := by
    have h := Fin.sum_univ_castSucc (fun j : Fin 3 => nullVec (k j))
    change P = _ + nullVec q at h
    exact eq_sub_of_add_eq h.symm
  have ht : total f = Q := by
    simp only [total, hn, ← map_sum, hsum]
    rfl
  have hQ : Q ∈ futureCone := by
    have hPr : (P.1, -P.2) ∈ futureCone := by
      change ‖-P.2‖ < P.1
      simpa only [norm_neg] using (show ‖P.2‖ < P.1 from hP)
    exact lorentz_mem_futureCone (pairBoost (P.1, -P.2) hPr) hq
  obtain ⟨n, hn'⟩ := pair_has_restAngle f (ht ▸ hQ)
  rw [ht] at hn'
  refine ⟨n, funext fun j => Fin.lastCases ?_ (fun j => ?_) j⟩
  · exact Fin.snoc_last _ _
  · rw [hardShiftTriple, Fin.snoc_castSucc, ← hn', hn]
    change (boostTo P (rest P (nullVec (k j.castSucc)))).2 = _
    rw [boostTo_rest P hP]
    rfl

end QG.Scalar.Scattering
