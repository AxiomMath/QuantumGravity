import QG.Scalar.Laboratory.Communication.Controllers.JointPrice
import QG.Scalar.Laboratory.Communication.Controllers.UniformOpening
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! Pay for the signed wait using fixed joint graph prices in both
directions of the spectral identification. -/

noncomputable section

open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Laboratory.Registration

open ScalarModel Boson
open private QG.Scalar.Integration.RegisteredCutOrders.free_joint from QG.Scalar.Integration.Emission.RegisteredSignedWait

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- The exact free flight preserves the intermediate graph norm. Thus one
stage absorbs the squared composed price for every signed wait. -/
theorem pricedWait {c : Constants} (r : Registration c) {P Q : JointPrice}
    (hP : P.Controls c (r.x.J.trans r.x.energyMap))
    (hQ : Q.Controls c (r.x.J.trans r.x.energyMap).symm)
    (m : ℕ) {j : ℕ} (hj : ((P.trans Q).price m)^2 ≤ (j : ℝ)) :
    WaitBound r.x completedSectors j m ((P.trans Q).input m) := by
  let M := (P.trans Q).price m
  let U := r.x.J.trans r.x.energyMap
  let A := completedSectors.jointEnergy c.hbar 1
  have hF : r.x.F = completedSectors.fock c.hbar := r.fock.trans rfl
  have hWait (t : ℝ) (v w : r.x.H.E)
      (hw : Graph (A.power ((P.trans Q).input m)) v w) :
      A.graphBound m (r.x.J.symm (r.x.wait t (r.x.J v))) (M * ‖w‖) := by
    obtain ⟨z, hz, hzb⟩ := hP (Q.input m) v w hw
    have ht : Graph (A.power (Q.input m)) (r.x.F.free t (U v)) (r.x.F.free t z) := by
      rw [hF]
      exact QG.Scalar.Integration.RegisteredCutOrders.free_joint completedSectors c.hbar (Q.input m) t hz
    obtain ⟨y, hy, hyb⟩ := hQ m _ _ ht
    have hNorm : ‖y‖ ≤ Q.price m * ‖z‖ := hyb.trans_eq
      (congrArg (fun a : ℝ => Q.price m * a) (Scattering.free_norm (x := r.x) t z))
    rw [Fields.response_cut_wait_spectral r.x]
    exact ⟨y, hy, hNorm.trans ((mul_le_mul_of_nonneg_left hzb (Q.nonneg m)).trans_eq
      (mul_assoc _ _ _).symm)⟩
  rintro D v ⟨y, hy, hPrice⟩ t
  choose z hz hNorm using fun i => hWait t _ _ (hy i)
  simp only [LinearIsometryEquiv.apply_symm_apply] at hz
  refine ⟨z, hz, ?_⟩
  have hRow (i : ℕ) : ENNReal.ofReal (‖z i‖^2) ≤
      ENNReal.ofReal (M^2) * ENNReal.ofReal (‖y i‖^2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hNorm i) _)
  refine (ENNReal.tsum_le_tsum hRow).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hj) hPrice).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), pow_succ']

end QG.Scalar.Measurements.Laboratory.Registration
