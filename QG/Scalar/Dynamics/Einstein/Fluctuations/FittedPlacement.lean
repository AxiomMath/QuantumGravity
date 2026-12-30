import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingAction
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedMargin
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedFrequency
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Fields.Operators.Marks

/-! Both ends of the installed cut on a fitted marked orbit. The same
square margin covers the moving fitted centres and the zero centre. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private response_square_enclosure from QG.Scalar.Fields.Probes.Moments.ResponseWeakPlacement

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {f : Factors x} {A : Shear c}
    {S : Sectors x.H} {B : WhiteBasis} {e : Canonical.Background x} {U : Set History}
    {L : ℕ → ℝ} {d h : ℕ → History} {y : ℕ → Amp}

/-- The cut with just the regular and particle maps following the shear. -/
def unplacedFrame (w : Field x) (f : Factors x) (L : ℝ) (y : Amp) : Unitary x.H x.H :=
  ((cutFrame w L y).trans x.J.symm).trans (f.regular.trans f.particle)

/-- The actual physical first kick of the fitted point acts on an
arbitrary cut vector, before either change of identification. -/
theorem cutFrame_displacement (w : Field x) (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) {l : ℝ} (hl : 0 < l)
    {z : Amp} (hz : Amplitude (toAmp c z)) :
    let g := toAmp c z
    let p := responseLargeKickCenterLabel A hl g
    let Q := responseLargeKickQuadratic A hl g
    Amplitude p ∧ ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ v : x.H.E,
      x.J.symm (cutFrame w l z v) =
        ω • S.scaling l (S.displacement (l • p) (Q.action S B (-1/c.hbar) v)) := by
  have hDil : dilate l (l • toAmp c z) = l • dilate l (toAmp c z) := dilate_smul_amp l l _
  obtain ⟨ha,ω,hω,h⟩ := response_large_first_kick_displaced_center w A S B hx hl hz
  refine ⟨ha,ω,hω,fun v => ?_⟩
  rw [cutFrame, cutEntry, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hF, ← hDil]
  exact h v

private theorem placement_tail {J : ℝ} (hLow : NewtonLowSquare f S J) (v : x.H.E) :
    ‖newtonPlacement f v - v‖ ≤ 2 * ‖responseSquareCut S ((J/2)/c.length^2) v‖ := by
  let r := responseSquareCut S ((J/2)/c.length^2) v
  have hEq : newtonPlacement f v - v = newtonPlacement f r - r := by
    conv_lhs =>
      rw [← response_square_enclosure S ((J/2)/c.length^2) v, map_add, hLow v]
    dsimp only [r]
    abel
  rw [hEq, two_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-- `sp:II:face-tests`. Each joint column admits the pre-placement identification with
rapid error. The weighted distance is required only in order six on the fitted physical
orbit. -/
theorem cutFrame_placement (w : Field x) (hAssigned : Assigned x f)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {J : ℝ} (hProtect : Canonical.BH.protectedCentres w e J)
    (hLow : NewtonLowSquare f S J) (hGood : Canonical.GoodFamily e U)
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n))
    (hy : FittedCentre c L y)
    (hClose : Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (h n))) atTop (𝓝 0))
    {v : ℕ → x.H.E} (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    ∀ p > (0 : ℝ), ∀ᶠ n in atTop,
      ‖cutFrame w (L n) (y n) (v n) - unplacedFrame w f (L n) (y n) (v n)‖ ≤ L n ^ (-p) := by
  let z (n : ℕ) := Canonical.follow e (h n)
  let g (n : ℕ) := toAmp c (y n)
  let F (n : ℕ) := responseLargeKickCenterLabel A (hp n) (g n)
  have hFreq := fitted_center_frequency A L hp y z (R := e.bound * e.small)
    (Eventually.of_forall fun n => ⟨hy.smooth n 6, hy.valid n⟩)
    (Eventually.of_forall fun n => ⟨(mark_bound e hGood (hd n) (hm n)).1 6,
      mark_toAmp e hGood (hd n) (hm n)⟩)
    (Eventually.of_forall fun n => (mark_bound e hGood (hd n) (hm n)).2) hClose
  have hGap := fitted_center_margin hAssigned w e A S B hx hProtect U hGood L hL hp d h hd hm g hFreq
  have hLength : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
  have hFitted (n : ℕ) := cutFrame_displacement w hx hF (hp n) (hy.valid n)
  have hAmp (n : ℕ) : Amplitude (F n) := (hFitted n).1
  have hColumn := hy.action A S B hL hp hv (-1/c.hbar)
  have hTail := joint_displaced_square_rapid S c hL hAmp
    (half_pos (inv_pos.mpr (pow_pos hLength 2))) hGap (hy.soft A hL hp) hColumn
  intro p hP
  filter_upwards [hL.eventually_ge_atTop (2 : ℝ), hTail (p+1) (by positivity)] with n hn ht
  obtain ⟨ω, hω, hωv⟩ := (hFitted n).2
  let u := cutFrame w (L n) (y n) (v n)
  have hDiff : ‖u - unplacedFrame w f (L n) (y n) (v n)‖ =
      ‖newtonPlacement f (x.J.symm u) - x.J.symm u‖ := by
    rw [← newton_placement_difference hAssigned, LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hDiff]
  refine (placement_tail hLow _).trans ?_
  dsimp only [u]
  rw [hωv, map_smul, norm_smul, hω, one_mul]
  refine (mul_le_mul hn ht (norm_nonneg _) (hp n).le).trans_eq ?_
  calc
    _ = L n ^ (1 : ℝ) * L n ^ (-(p+1)) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add (hp n), show (1 : ℝ) + -(p+1) = -p by ring]

end QG.Scalar.Dynamics.Einstein
