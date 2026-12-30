import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
import QG.Scalar.Scattering.Shifts.HardShiftSpinAction
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
import QG.Scalar.Scattering.Collision.Angular.PairAngles
import QG.Scalar.Scattering.Radial.RadialHardDilation

/-! The scaled hard-shift frames and angular sample at a vanishing mark. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

open private continuousAt_rest_joint continuousAt_unitDirection_of_ne_zero
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedWindowContinuity
open private nullVec_smul from QG.Scalar.Scattering.SoftLimits.Packets.Hard
open private hardShift_cone_of_future from QG.Scalar.Scattering.Shifts.HardShiftSpinAction
open private unitDirection_pos_smul from QG.Scalar.Scattering.Collision.Occupation.MarkedRestRadial
open private boostTo_smul from QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
open private rest_smul_total from QG.Scalar.Scattering.Radial.RadialHardDilation
open private direction_opposite_first from QG.Scalar.Scattering.PhaseSpace.Rest

private theorem softIncoming_rest_smul (P : Four) (b : ℝ) (q : Four) :
    rest P (b • q) = b • rest P q :=
  boostTo_smul (P.1, -P.2) b q

private theorem softIncoming_rest_tendsto {ι : Type*} {d : Filter ι}
    {A B : ι → Four} {P q : Four} (hP : P ∈ futureCone)
    (hA : Tendsto A d (𝓝 P)) (hB : Tendsto B d (𝓝 q)) :
    Tendsto (fun r => rest (A r) (B r)) d (𝓝 (rest P q)) :=
  (continuousAt_rest_joint hP q).tendsto.comp (hA.prodMk_nhds hB)

set_option maxHeartbeats 1000000 in
/-- When the rescaled third leg tends to zero, the lab total, recoil frame,
shifted total and active angular sample tend to the hard pair's coordinates. -/
theorem hardShift_soft_frames (c : Constants) {ι : Type*} {d : Filter ι}
    {a : ι → ℝ} {k : ι → Shell 3} {z : ι → Sample} {p : Shell 2}
    (ha : ∀ᶠ r in d, 0 < a r)
    (hk : Tendsto (fun r => (a r)⁻¹ • k r) d (𝓝 (Fin.snoc p 0)))
    (hp : total p ∈ futureCone)
    (hz : ∀ᶠ r in d, markedShell (k r) ∧ activeSample (k r) (z r)) (i : Fin 2) :
    ∃ n : Angle, p = boostedRestPair (total p) n ∧
      Tendsto (fun r => (a r)⁻¹ • total (k r)) d (𝓝 (total p)) ∧
      Tendsto (fun r => (a r)⁻¹ • recoil (k r)) d (𝓝 (invariantMass (total p), 0)) ∧
      Tendsto (fun r => (a r)⁻¹ • shifted c (k r) i (z r).1) d (𝓝 (total p)) ∧
      Tendsto (fun r => direction (k r)) d (𝓝 n.val) ∧
      Tendsto (fun r => (z r).2) d (𝓝 n) := by
  let P := total p
  let m := invariantMass P
  let Q : Four := (m, 0)
  let K (r : ι) : Shell 3 := (a r)⁻¹ • k r
  have hm : 0 < m := invariantMass_pos_of_future _ hp
  have hQ : Q ∈ futureCone := by change ‖(0 : Space3)‖ < m; simpa only [norm_zero] using hm
  obtain ⟨n, hn⟩ := pair_has_restAngle p hp
  have hTotalC : Continuous (total (n := 3)) := by unfold total nullVec; fun_prop
  have hNullC : Continuous nullVec := by unfold nullVec; fun_prop
  have hKTotal : Tendsto (fun r => total (K r)) d (𝓝 P) := by
    have hEq : total (Fin.snoc p (0 : Space3)) = P := by
      simp only [total_shell_snoc, show nullVec (0 : Space3) = 0 by simp [nullVec], add_zero, P]
    rw [← hEq]
    exact hTotalC.continuousAt.tendsto.comp hk
  have hKLast : Tendsto (fun r => K r 2) d (𝓝 0) := by
    have h := (continuous_apply (Fin.last 2)).continuousAt.tendsto.comp hk
    change Tendsto (fun r => K r (Fin.last 2)) d
      (𝓝 (Fin.snoc (α := fun _ : Fin 3 => Space3) p 0 (Fin.last 2))) at h
    rw [Fin.snoc_last] at h
    exact h
  have hKFirst : Tendsto (fun r => K r 0) d (𝓝 (p 0)) := by
    have h := (continuous_apply (0 : Fin 3)).continuousAt.tendsto.comp hk
    change Tendsto (fun r => K r 0) d (𝓝 (Fin.snoc (α := fun _ : Fin 3 => Space3) p 0 0)) at h
    rw [Fin.snoc_apply_zero] at h
    exact h
  have hTotal : Tendsto (fun r => (a r)⁻¹ • total (k r)) d (𝓝 P) := by
    refine hKTotal.congr' <| ha.mono fun r har => ?_
    exact total_smul _ (inv_pos.mpr har).le _
  have hEnergy : Tendsto (fun r => (a r)⁻¹ * energy (k r)) d (𝓝 P.1) :=
    continuous_fst.continuousAt.tendsto.comp hTotal
  have hMomentum : Tendsto (fun r => (a r)⁻¹ • (total (k r)).2) d (𝓝 P.2) :=
    continuous_snd.continuousAt.tendsto.comp hTotal
  have hRadius : Tendsto (fun r => (a r)⁻¹ * radius (k r)) d (𝓝 0) := by
    have h := hKLast.norm
    rw [norm_zero] at h
    refine h.congr' <| ha.mono fun r har => ?_
    simp only [K, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr har).le, radius]
  have hRatio : Tendsto (fun r => Canonical.HardShift.ratio (k r)) d (𝓝 0) := by
    have hE : 0 < P.1 := (norm_nonneg _).trans_lt hp
    have h := hRadius.div hEnergy hE.ne'
    rw [zero_div] at h
    refine h.congr' <| ha.mono fun r har => ?_
    exact mul_div_mul_left _ _ (inv_pos.mpr har).ne'
  have hComplement : Tendsto (fun r => total (K r) - nullVec (K r 2)) d (𝓝 P) := by
    simpa only [Function.comp_apply, show nullVec (0 : Space3) = 0 by simp [nullVec], sub_zero] using
      hKTotal.sub (hNullC.continuousAt.tendsto.comp hKLast)
  have hKRecoil : Tendsto (fun r => recoil (K r)) d (𝓝 Q) := by
    have h := softIncoming_rest_tendsto (P := P) hp hKTotal hComplement
    rw [rest_totalMomentum P hp] at h
    exact h
  have recoil_eq : (fun r => recoil (K r)) =ᶠ[d] (fun r => (a r)⁻¹ • recoil (k r)) := by
    filter_upwards [ha, hz] with r har hzr
    have hb := inv_pos.mpr har
    simp only [K, recoil, total_smul _ hb.le, Pi.smul_apply, nullVec_smul _ hb.le,
      ← smul_sub, rest_smul_total hb (future_total_of_massShell hzr.1.1),
      softIncoming_rest_smul]
  have hRecoil := hKRecoil.congr' recoil_eq
  have hShiftDelta : Tendsto (fun r => ((a r)⁻¹ • shifted c (k r) i (z r).1).1 -
      ((a r)⁻¹ • total (k r)).1) d (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (by simpa only [mul_zero] using hRadius.const_mul (5/2))
    filter_upwards [ha, hz] with r har hzr
    change |(a r)⁻¹ * (shifted c (k r) i (z r).1).1 - (a r)⁻¹ * energy (k r)| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr har)]
    calc
      _ ≤ (a r)⁻¹ * ((5/2) * radius (k r)) :=
        mul_le_mul_of_nonneg_left
          (hardShift_energy_displacement c (k r) i hzr.2.1.le) (inv_pos.mpr har).le
      _ = (5/2) * ((a r)⁻¹ * radius (k r)) := mul_left_comm _ _ _
  have hShiftTime : Tendsto (fun r => ((a r)⁻¹ • shifted c (k r) i (z r).1).1) d (𝓝 P.1) := by
    have hTotalTime : Tendsto (fun r => ((a r)⁻¹ • total (k r)).1) d (𝓝 P.1) := hEnergy
    simpa only [sub_add_cancel, zero_add] using hShiftDelta.add hTotalTime
  have hShift : Tendsto (fun r => (a r)⁻¹ • shifted c (k r) i (z r).1) d (𝓝 P) :=
    hShiftTime.prodMk_nhds hMomentum
  let u := rest P (nullVec (p 0))
  have hFirstNull : Tendsto (fun r => nullVec (K r 0)) d (𝓝 (nullVec (p 0))) :=
    hNullC.continuousAt.tendsto.comp hKFirst
  have hFirstRest : Tendsto (fun r => rest (total (K r)) (nullVec (K r 0))) d (𝓝 u) :=
    softIncoming_rest_tendsto (P := P) hp hKTotal hFirstNull
  have hSpatial : Tendsto (fun r => (rest (recoil (K r))
      (rest (total (K r)) (nullVec (K r 0)))).2) d (𝓝 (rest Q u).2) :=
    continuous_snd.continuousAt.tendsto.comp (softIncoming_rest_tendsto hQ hKRecoil hFirstRest)
  have hOpposite : (rest Q u).2 = opposite m n.val 0 := by
    change (rest (m, 0) (rest P (nullVec (p 0)))).2 = _
    rw [rest_at_rest m hm, congrFun hn 0, rest_boostedRestPair_spatial P hp]
  have hOppositeNe : opposite m n.val 0 ≠ 0 := by
    change (m/2) • n.val ≠ 0
    have hnNorm := mem_sphere_zero_iff_norm.mp n.property
    exact smul_ne_zero (half_pos hm).ne' (norm_ne_zero_iff.mp (by rw [hnNorm]; exact one_ne_zero))
  have hKDirection : Tendsto (fun r => direction (K r)) d (𝓝 n.val) := by
    rw [hOpposite] at hSpatial
    rw [← direction_opposite_first m hm n]
    exact (continuousAt_unitDirection_of_ne_zero hOppositeNe).tendsto.comp hSpatial
  have hDirection : Tendsto (fun r => direction (k r)) d (𝓝 n.val) := by
    refine hKDirection.congr' ?_
    filter_upwards [ha, hz, recoil_eq] with r har hzr hrec
    have hb := inv_pos.mpr har
    simp only [direction, hrec, K, total_smul _ hb.le, Pi.smul_apply, nullVec_smul _ hb.le,
      rest_smul_total hb (future_total_of_massShell hzr.1.1),
      rest_smul_total hb (hardShift_cone_of_future hzr.1.2.1),
      softIncoming_rest_smul, Prod.smul_snd, unitDirection_pos_smul _ hb]
  have hCap : Tendsto (fun r => dist (z r).2.val (direction (k r))) d (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hSmall : ∀ᶠ r in d, Canonical.HardShift.ratio (k r) ^ 2 < ε^2/2 :=
      (by simpa only [zero_pow two_ne_zero] using hRatio.pow 2 :
        Tendsto (fun r => Canonical.HardShift.ratio (k r) ^ 2) d (𝓝 0)).eventually_lt_const
          (by positivity)
    filter_upwards [hz, hSmall] with r hzr hr
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    apply (sq_lt_sq₀ dist_nonneg hε.le).mp
    have hzNorm := mem_sphere_zero_iff_norm.mp (z r).2.property
    rw [dist_comm, dist_eq_norm, norm_sub_sq_real, hzr.1.2.2.1, hzNorm]
    have hAngle := hzr.2.2
    linarith only [hAngle, hr]
  refine ⟨n, hn, hTotal, hRecoil, hShift, hDirection, tendsto_subtype_rng.mpr ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun r => dist_triangle (z r).2.val (direction (k r)) n.val) ?_
  simpa only [zero_add] using hCap.add (tendsto_iff_dist_tendsto_zero.mp hDirection)

end QG.Scalar.Scattering
