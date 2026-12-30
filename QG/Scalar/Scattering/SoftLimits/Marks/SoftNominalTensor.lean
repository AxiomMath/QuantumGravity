import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkContinuity
import QG.Scalar.Scattering.Shifts.HardShiftSoft

/-! The signed TT numerator after removing the common soft dilation. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private Tsoft_dilate from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
open private continuousAt_unitDirection_of_ne_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private norm_unitDirection_eq_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
open private rest_null_spatial_ne_zero from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private RecoilInput recoilTotal recoilRestTotal recoilAxis recoilNominal recoilNominal_eq
  recoil_nullVec_zero timelike_pair_leg_ne_zero contDiffAt_timelike_rest
  contDiffAt_unit_direction contDiffAt_rest_leg contDiffAt_timelike_boost
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil

private theorem softNominal_continuousAt (p : Shell 2) (hP : total p ∈ futureCone) (i : Fin 2) :
    ContinuousAt (fun z : Shell 2 × Space3 => nominal (Fin.snoc z.1 z.2) i) (p, 0) := by
  let x : RecoilInput := (total p, nullVec (p 0), 0)
  have hHard : ContDiffAt ℝ ∞ (fun y : RecoilInput => y.1) x := contDiff_fst.contDiffAt
  have hFirst : ContDiffAt ℝ ∞ (fun y : RecoilInput => y.2.1) x := by fun_prop
  have hTotal : ContDiffAt ℝ ∞ recoilTotal x := by unfold recoilTotal; fun_prop
  have hTotalEq : recoilTotal x = total p := by simp only [recoilTotal, x, add_zero]
  have hTimelike : recoilTotal x ∈ futureCone := hTotalEq ▸ hP
  have hRest : ContDiffAt ℝ ∞ recoilRestTotal x :=
    contDiffAt_timelike_rest hTotal hHard hTimelike
  have hRestEq : recoilRestTotal x = (invariantMass (total p), 0) := by
    simpa only [recoilRestTotal, hTotalEq, x] using rest_totalMomentum (total p) hP
  have hm := invariantMass_pos_of_future _ hP
  have hRestTimelike : recoilRestTotal x ∈ futureCone := by
    rw [hRestEq]
    change ‖(0 : Space3)‖ < invariantMass (total p)
    rwa [norm_zero]
  have hAxis : ContDiffAt ℝ ∞ recoilAxis x := contDiff_snd.contDiffAt.comp x
    (contDiffAt_timelike_rest hRest
      (contDiffAt_timelike_rest hTotal hFirst hTimelike) hRestTimelike)
  have hAxisNe : recoilAxis x ≠ 0 := by
    rw [recoilAxis, hRestEq, rest_at_rest _ hm, hTotalEq]
    exact rest_null_spatial_ne_zero hP (timelike_pair_leg_ne_zero p hP 0)
  have hNominal : ContDiffAt ℝ ∞ (recoilNominal i) x :=
    contDiffAt_timelike_boost hTotal
      (contDiffAt_rest_leg hTotal (contDiffAt_unit_direction hAxis hAxisNe) hTimelike i) hTimelike
  let y (z : Shell 2 × Space3) : RecoilInput := (total z.1, nullVec (z.1 0), nullVec z.2)
  have hY : Continuous y := by unfold y total nullVec; fun_prop
  have hy : y (p, 0) = x := by simp only [y, x, recoil_nullVec_zero]
  have h := hNominal.continuousAt.comp_of_eq hY.continuousAt hy
  simpa only [Function.comp_def, y, recoilNominal_eq] using h

-- Only one emitter's gap is needed to pass to the limit in a tensor entry.
private theorem softNominal_Tsoft_continuousAt {V : Four} {l : Space3} (hl : l ≠ 0)
    (hgap : V.1 - ⟪V.2,l⟫_ℝ ≠ 0) (u v : Axis) :
    ContinuousAt (fun q : Four × Space3 => Tsoft q.1 q.2 u v) (V,l) := by
  let M (q : Four × Space3) : Mat3 := Matrix.of fun i j => q.1.2 i * q.1.2 j
  have hCoord (i : Axis) : Continuous (fun l : Space3 => l i) := by fun_prop
  have hP (i j : Axis) :
      ContinuousAt (fun q : Four × Space3 => Project q.2 i j) (V,l) := by
    simp only [Project, Matrix.of_apply]
    exact continuousAt_const.sub ((((hCoord i).comp continuous_snd).continuousAt.mul
      ((hCoord j).comp continuous_snd).continuousAt).div
        ((continuous_norm.comp continuous_snd).continuousAt.pow 2)
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hl)))
  have hM (i j : Axis) : Continuous (fun q => M q i j) := by
    simp only [M, Matrix.of_apply]
    exact ((hCoord i).comp continuous_fst.snd).mul ((hCoord j).comp continuous_fst.snd)
  have hPM (i j : Axis) :
      ContinuousAt (fun q : Four × Space3 => (Project q.2 * M q) i j) (V,l) := by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun b _ => (hP i b).mul (hM b j).continuousAt
  have hTT : ContinuousAt (fun q : Four × Space3 => TTproject q.2 (M q) u v) (V,l) := by
    simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hPMP : ContinuousAt (fun q : Four × Space3 => (Project q.2 * M q * Project q.2) u v)
        (V,l) := by
      simp only [Matrix.mul_apply]
      exact tendsto_finsetSum _ fun b _ => (hPM u b).mul (hP b v)
    have hTrace : ContinuousAt (fun q : Four × Space3 => (Project q.2 * M q).trace) (V,l) := by
      simp only [Matrix.trace, Matrix.diag]
      exact tendsto_finsetSum _ fun b _ => hPM b b
    exact hPMP.sub ((hTrace.div_const 2).mul (hP u v))
  have hDen : Continuous (fun q : Four × Space3 => q.1.1 - ⟪q.1.2,q.2⟫_ℝ) :=
    continuous_fst.fst.sub (continuous_fst.snd.inner continuous_snd)
  exact (hDen.continuousAt.inv₀ hgap).mul hTT

/-- Dividing by the common dilation leaves the TT tensor of the original
hard leg in the limiting marked direction, at a nonzero emitter gap. -/
theorem hardShift_soft_tensor {ι : Type*} {d : Filter ι} {a : ι → ℝ}
    {p : ι → Shell 2} {l : ι → Space3} {p₀ : Shell 2} {l₀ : Space3}
    (ha : Tendsto a d (𝓝[>] 0)) (hp : Tendsto p d (𝓝 p₀))
    (hl : Tendsto l d (𝓝 l₀)) (hP : total p₀ ∈ futureCone) (hL : l₀ ≠ 0)
    (i : Fin 2) (hsep : ‖p₀ i‖ - ⟪p₀ i,unitDirection l₀⟫_ℝ ≠ 0) (u v : Axis) :
    Tendsto (fun n => soft (a n • Fin.snoc (p n) (a n ^ 5 • l n)) i (tt u v) / a n -
      Tsoft (nullVec (p n i)) (unitDirection (l n)) u v) d (𝓝 0) := by
  let q (n : ι) : Space3 := a n ^ 5 • l n
  let k (n : ι) : Shell 3 := Fin.snoc (p n) (q n)
  have haPos : ∀ᶠ n in d, 0 < a n := ha.eventually self_mem_nhdsWithin
  have haZero : Tendsto a d (𝓝 0) := ha.mono_right nhdsWithin_le_nhds
  have hq : Tendsto q d (𝓝 0) := by
    have h := (haZero.pow 5).smul hl
    simpa only [zero_pow (by decide : 5 ≠ 0), zero_smul] using h
  have hLast (n : ι) : k n 2 = q n := Fin.snoc_last (α := fun _ : Fin 3 => Space3) _ _
  have hTotalEq (n : ι) : total (k n) = total (p n) + nullVec (q n) := total_shell_snoc _ _
  have hTotalCont : Continuous (total (n := 2)) := by unfold total nullVec; fun_prop
  have hNull : Continuous nullVec := by unfold nullVec; fun_prop
  have hTotal : Tendsto (fun n => total (p n)) d (𝓝 (total p₀)) :=
    hTotalCont.continuousAt.tendsto.comp hp
  have hFull : Tendsto (fun n => total (k n)) d (𝓝 (total p₀)) := by
    have hMark : Tendsto (fun n => nullVec (q n)) d (𝓝 (nullVec 0)) :=
      hNull.continuousAt.tendsto.comp hq
    simpa only [hTotalEq, recoil_nullVec_zero, add_zero] using hTotal.add hMark
  have hCone := hFull.eventually (isOpen_futureCone.mem_nhds hP)
  have hPairCone := hTotal.eventually (isOpen_futureCone.mem_nhds hP)
  have hNominal : Tendsto (fun n => nominal (k n) i) d (𝓝 (nullVec (p₀ i))) := by
    have h := (softNominal_continuousAt p₀ hP i).tendsto.comp (hp.prodMk_nhds hq)
    simpa only [Function.comp_def, k, hardShift_nominal_zero p₀ hP i] using h
  have hLeg : Tendsto (fun n => p n i) d (𝓝 (p₀ i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hp
  have hBare : Tendsto (fun n => nullVec (p n i)) d (𝓝 (nullVec (p₀ i))) :=
    hNull.continuousAt.tendsto.comp hLeg
  have hDir : Tendsto (fun n => unitDirection (l n)) d (𝓝 (unitDirection l₀)) :=
    (continuousAt_unitDirection_of_ne_zero hL).tendsto.comp hl
  have hDirNe : unitDirection l₀ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm_unitDirection_eq_one hL]
    exact one_ne_zero
  have hCont := softNominal_Tsoft_continuousAt (V := nullVec (p₀ i)) hDirNe hsep u v
  have hNominalTT := hCont.tendsto.comp (hNominal.prodMk_nhds hDir)
  have hBareTT := hCont.tendsto.comp (hBare.prodMk_nhds hDir)
  have hDiff := hNominalTT.sub hBareTT
  rw [sub_self] at hDiff
  refine hDiff.congr' ?_
  filter_upwards [haPos, hCone, hPairCone] with n hn hFn hPn
  have hComplement : total (k n) - nullVec (k n 2) ∈ futureCone := by
    rwa [hLast, hTotalEq, add_sub_cancel_right]
  change Tsoft (nominal (k n) i) (unitDirection (l n)) u v -
      Tsoft (nullVec (p n i)) (unitDirection (l n)) u v =
    Tsoft (nominal (a n • k n) i) (unitDirection ((a n • k n) 2)) u v / a n -
      Tsoft (nullVec (p n i)) (unitDirection (l n)) u v
  rw [hardShift_nominal_smul hn (k n) hFn hComplement i, Pi.smul_apply, hLast,
    unitDirection_pos_smul _ hn, show q n = a n ^ 5 • l n from rfl,
    unitDirection_pos_smul _ (pow_pos hn 5), Tsoft_dilate hn,
    Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hn.ne']

/-- The divided TT component obeys the hard-energy bound throughout the
marked shell, including near angular alignment. -/
theorem hardShift_soft_tensor_div_le {a : ℝ} (ha : 0 < a) (k : Shell 3)
    (hk : markedShell (a • k)) (i : Fin 2) (u v : Axis) :
    |soft (a • k) i (tt u v) / a| ≤ 2 * energy k := by
  have hE : energy (a • k) = a * energy k := congrArg Prod.fst (total_smul a ha.le k)
  rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
  simpa only [hE, mul_left_comm, mul_comm (energy k) a, mul_assoc] using
    hardShiftSoft_le (a • k) i hk.1 hk.2.2.1 (tt u v)

end QG.Scalar.Scattering
