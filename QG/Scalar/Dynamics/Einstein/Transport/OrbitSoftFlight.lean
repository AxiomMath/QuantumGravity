import QG.Scalar.Dynamics.Einstein.Transport.OrbitWaitCount
import QG.Scalar.Dynamics.Einstein.Transport.OrbitWaitJoint
import QG.Scalar.Dynamics.Einstein.MarkedWords.ParticleChanges
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleClockNorm
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftMotion

/-! `sp:II:dy:fit` and `sp:II:dy:high`. A small fitted restart allows the leading free
unitary at all signed observation dates on the wait. Keep that implementer and the moving
centre in the joint expansion. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Canonical Scattering Recognition QG.Spectral
open private broadMotion_linear_correction from QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftMotion
open private graphBound_to_norm_rare from QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareExpansion
open private amp_real_smul from QG.Scalar.Fields.Operators.Continuity
open private normAmp_smul_eq from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x}
    {pack : Packets x} {collision : CollisionData}

def SoftOrbitFlight (f : Factors x) (S : Sectors x.H) (stage : ℝ → ℕ) : Prop :=
  ∀ {L t : ℕ → ℝ} {y : ℕ → Amp}, Tendsto L atTop atTop →
    (∃ B : ℝ, ∀ᶠ n in atTop, |t n| ≤ B) → FittedCentre c L y →
    (∀ m, Tendsto (fun n => xNorm m (y n)) atTop (𝓝 0)) →
    Tendsto (fun n => xNorm 1 (y n) ^ 2 * (1 + (stage ((L n) ^ 5) : ℝ))) atTop (𝓝 0) →
    CutExpansion S c.hbar L
      (fun n => particleFlight f S (L n) (t n) (y n) (freeFlight (t n) (y n)))
      (fun n => freeCutTangent (t n))

theorem soft_orbit_flight (R₀ : RadialProduct.Data pack collision f)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hControl : GraphControl x.F.energy f.radial)
    (hLower : ∀ loss : ℝ, 0 < loss → loss < 1 → ∀ m : ℕ, AppliedLowerGain R₀ S loss 0 m)
    (hUpper : RareReturnUpperInsertionGain R₀ S)
    {d₀ : ℝ} (hd₀ : 0 < d₀)
    (hRadial : ClosingListHomogeneous (x := x) f.radial d₀)
    (hRadialInv : ClosingListHomogeneous (x := x) f.radial.symm d₀)
    (hOrders : ∀ n : ℕ, QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ n n ∧
      QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial.symm univ n n)
    (hOrder : QG.Scalar.Integration.JointOrders x.F f.radial) :
    SoftOrbitFlight f S R₀.d.windows.stage := by
  intro L t y hL hTime hy hZero hSmall
  obtain ⟨B,hB⟩ := hTime
  have hFirst : QG.Scalar.Integration.PowerOrderOn x.F.energy f.radial univ 1 1 := by
    simpa only [Nat.cast_one] using (hOrders 1).1
  have lower := hLower (1/2) (by norm_num) (by norm_num)
  obtain ⟨ε,hε,hGraph⟩ := softReached_moving_clock R₀ S hF lower hUpper
    hd₀ hRadial hRadialInv hOrders
  obtain ⟨δ,hδ,hLarge⟩ := orbit_wait_large_count R₀ S hF lower hUpper
  obtain ⟨η,hη,hNorm⟩ := response_reached_clock_norm R₀ S hF hControl hLower hUpper hFirst
  choose M hM using fun m => (hZero m).bddAbove_range
  have hBound (n m : ℕ) : xNorm m (y n) ≤ M m := hM m (mem_range_self n)
  have hPos (m : ℕ) : 0 ≤ M m := (Real.sqrt_nonneg _).trans (hBound 0 m)
  let a (n : ℕ) := L n • toAmp c (y n)
  let g (n : ℕ) := freeFlight (t n) (a n)
  let U (n : ℕ) := ((pulseLabFrame x S (L n) (a n)).trans (pulseRadialWait f (L n * t n))).trans
    (pulseLabFrame x S (L n) (g n)).symm
  let V (n : ℕ) := responseFree x (t n)
  let E := S.jointEnergy c.hbar 1
  have ha : ∀ᶠ n in atTop, Amplitude (a n) := .of_forall fun n => line_valid (hy.valid n) _
  have hg : ∀ᶠ n in atTop, g n = freeFlight (t n) (a n) := .of_forall fun _ => rfl
  have hCentre : BroadCentre c L a := by
    refine ⟨M,hPos,fun ξ hξ => ?_⟩
    filter_upwards [(hZero 1).eventually_le_const hξ] with n hn
    exact ⟨y n,hy.smooth n,hBound n,hy.valid n,hn,rfl⟩
  have hPoly : ∀ᶠ n in atTop, normAmp (a n) ≤ (L n)^2 := by
    filter_upwards [hL.eventually_gt_atTop 0,hy.size 0 1 one_pos] with n hl hn
    rw [zero_add,Real.rpow_one] at hn
    dsimp only [a]
    rw [amp_real_smul,normAmp_smul_eq (hy.valid n),Complex.norm_real,Real.norm_of_nonneg hl.le,pow_two]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans ((le_abs_self _).trans hn)) hl.le
  have hScale (l : ℝ) : x.F.scaling l = S.scaling l := by rw [hF]; rfl
  have hClock (n : ℕ) (v : x.H.E) : U n v = softMovingClock f S (L n) (t n) (a n) v := by
    simp only [U,LinearIsometryEquiv.trans_apply,pulseLabFrame,LinearIsometryEquiv.symm_trans,
      hScale,g,pulseRadialWait_apply,softMovingClock]
  have hTrans : PulseTransport x L U := by
    intro m _ ξ hξ
    obtain ⟨k,hk,hRun⟩ := hGraph m hξ
    refine ⟨k,hk,?_⟩
    filter_upwards [hL.eventually (hRun M hPos B),hB,hSmall.eventually_le_const hε]
      with n hRun ht hStage
    intro R hR hRange v D hv hTop
    rw [hClock]
    exact hRun (hy.smooth n) (hBound n) (hy.valid n) hStage hR hRange hv hTop ht
  have hRapid := hLarge M hPos hL t ⟨B,hB⟩ (a := a)
    ((hSmall.eventually_le_const hδ).mono fun n hn =>
      ⟨y n,hy.smooth n,hBound n,hy.valid n,hn,rfl⟩) hg
  have hU := orbit_wait_joint (f := f) S hF hL hOrder t ha hg hPoly
    (fun v hv m ξ hξ => ⟨m,broadWait_laboratory_energy S hF hL hCentre v hv m (ξ := ξ) hξ⟩)
    hTrans hRapid
  obtain ⟨k,_,hNorm⟩ := hNorm M hPos (ξ := 1/8) (by norm_num)
  apply particle_flight_free hF
  intro v hv p _
  let q (n : ℕ) := V n (v n) - U n (v n)
  have hq : JointColumn E L q := (hv.responseFree hF t).sub (hU v hv)
  have hSmallNorm : ∀ᶠ n in atTop, ‖q n‖ ≤ L n^(-(3/2:ℝ)) := by
    have hIn (j : ℕ) := jointColumn_energy v S hL hv j (1/8) (by norm_num)
    have hT := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hL).eventually_ge_atTop
      (B/c.hbar)
    filter_upwards [hL.eventually hNorm,hSmall.eventually_le_const hη,
      hL.eventually_ge_atTop 1,hIn 0,hIn k,hT,hB] with n hn hStage hl h₀ hk ht hTime
    have hl' := zero_lt_one.trans_le hl
    have hTop : x.F.energy.graphBound k (v n) (L n^(1/8:ℝ)*(1:ℝ)^k) := by
      simpa only [one_pow,mul_one,hF] using hk
    have h0 : ‖v n‖ ≤ L n^(1/8:ℝ) := graphBound_to_norm_rare (x := x)
      (by simpa only [hF,Nat.cast_zero] using h₀)
    change ‖x.F.free (t n) (v n) - U n (v n)‖ ≤ _
    rw [norm_sub_rev,hClock]
    refine (hn (hy.smooth n) (hBound n) (hy.valid n) hStage
      (R := 1) le_rfl (Real.one_le_rpow hl (by norm_num)) h0 hTop (t n)).trans ?_
    rw [one_pow,mul_one]
    calc
      _ ≤ (L n)^(1/4:ℝ) * L n^(-2+1/8:ℝ) * L n^(1/8:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((div_le_div_of_nonneg_right hTime c.quantum.le).trans ht) (Real.rpow_nonneg hl'.le _))
          (Real.rpow_nonneg hl'.le _)
      _ = _ := by rw [← Real.rpow_add hl',← Real.rpow_add hl']; norm_num
  refine ⟨fun n => (L n:ℂ) • q n,
    broadMotion_linear_correction E (S.joint_nonnegative c.quantum zero_le_one) hL hq hSmallNorm,?_⟩
  filter_upwards [hL.eventually_gt_atTop 0] with n hn
  have hne := Complex.ofReal_ne_zero.mpr hn.ne'
  rw [responseParticleStep_eq_softMovingClock,← hClock,smul_smul,inv_mul_cancel₀ hne,one_smul]
  change ‖U n (v n) - (V n (v n) - (V n (v n) - U n (v n)))‖ ≤ _
  rw [sub_sub_cancel,sub_self,norm_zero]
  exact Real.rpow_nonneg hn.le _

end QG.Scalar.Dynamics.Einstein
