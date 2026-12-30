import QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil
import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform

/-! Uniform control of the nominal pair when a soft mark is added to a timelike pair. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private norm_unitDirection_eq_one from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform
open private rest_null_spatial_ne_zero from QG.Scalar.Scattering.Shifts.HardShiftGeometry
open private RecoilInput recoilTotal recoilRestTotal recoilAxis recoilNominal recoilNominal_eq
  recoil_nullVec_zero timelike_pair_leg_ne_zero contDiffAt_timelike_rest
  contDiffAt_unit_direction contDiffAt_rest_leg contDiffAt_timelike_boost
  from QG.Scalar.Scattering.SoftLimits.Packets.SoftRecoil

/-- The two nominal legs in the lab frame, with the total including the mark. -/
def softNominalPair (k : Shell 3) : Shell 2 :=
  fun i => (boostTo (total k)
    (nullVec (opposite (invariantMass (total k)) (direction k) i))).2

private theorem softNominalPair_eq_nominal (k : Shell 3) (hP : total k ∈ futureCone)
    (hn : ‖direction k‖ = 1) :
    softNominalPair k = fun i => (nominal k i).2 := by
  let m := invariantMass (total k)
  have hm : 0 < m := invariantMass_pos_of_future _ hP
  funext i
  have hleg : restLeg (total k) (direction k) i =
      nullVec (opposite m (direction k) i) := by
    apply Prod.ext
    · have hpos : 0 ≤ m / 2 := (half_pos hm).le
      have hneg : -m / 2 = -(m / 2) := neg_div _ _
      fin_cases i
      · change m / 2 = ‖(m / 2) • direction k‖
        rw [norm_smul, Real.norm_of_nonneg hpos, hn, mul_one]
      · change m / 2 = ‖(-m / 2) • direction k‖
        rw [hneg, norm_smul, norm_neg, Real.norm_of_nonneg hpos, hn, mul_one]
    · rfl
  simp only [softNominalPair, nominal, hleg, m]

private theorem softNominalPair_recoil_local (p : Shell 2) (hp : total p ∈ futureCone) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : Shell 2 × Space3 in 𝓝 (p, 0),
      let k : Shell 3 := Fin.snoc z.1 z.2
      total k ∈ futureCone ∧ ‖direction k‖ = 1 ∧ total (softNominalPair k) = total k ∧
        dist (softNominalPair k) z.1 ≤ C * ‖z.2‖ := by
  let base : RecoilInput := (total p, nullVec (p 0), 0)
  let F (x : RecoilInput) : Shell 2 := fun i => (recoilNominal i x).2
  have hHard : ContDiffAt ℝ ∞ (fun x : RecoilInput => x.1) base := contDiff_fst.contDiffAt
  have hFirst : ContDiffAt ℝ ∞ (fun x : RecoilInput => x.2.1) base := by fun_prop
  have hTotal : ContDiffAt ℝ ∞ recoilTotal base := by unfold recoilTotal; fun_prop
  have hTotalEq : recoilTotal base = total p := by simp [recoilTotal, base]
  have hTimelike : recoilTotal base ∈ futureCone := hTotalEq ▸ hp
  have hRest : ContDiffAt ℝ ∞ recoilRestTotal base :=
    contDiffAt_timelike_rest hTotal hHard hTimelike
  have hRestEq : recoilRestTotal base = (invariantMass (total p), 0) := by
    simpa only [recoilRestTotal, hTotalEq, base] using rest_totalMomentum (total p) hp
  have hm := invariantMass_pos_of_future _ hp
  have hRestTimelike : recoilRestTotal base ∈ futureCone := by
    rw [hRestEq]
    change ‖(0 : Space3)‖ < invariantMass (total p)
    rwa [norm_zero]
  have hAxis : ContDiffAt ℝ ∞ recoilAxis base := contDiff_snd.contDiffAt.comp base
    (contDiffAt_timelike_rest hRest
      (contDiffAt_timelike_rest hTotal hFirst hTimelike) hRestTimelike)
  have hAxisNe : recoilAxis base ≠ 0 := by
    rw [recoilAxis, hRestEq, rest_at_rest _ hm, hTotalEq]
    exact rest_null_spatial_ne_zero hp (timelike_pair_leg_ne_zero p hp 0)
  have hF : ContDiffAt ℝ ∞ F base := contDiffAt_pi.mpr fun i =>
    contDiff_snd.contDiffAt.comp base
      (contDiffAt_timelike_boost hTotal
        (contDiffAt_rest_leg hTotal (contDiffAt_unit_direction hAxis hAxisNe) hTimelike i)
        hTimelike)
  obtain ⟨C, s, hs, hLip⟩ := (hF.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  let x (z : Shell 2 × Space3) : RecoilInput := (total z.1, nullVec (z.1 0), nullVec z.2)
  let x₀ (z : Shell 2 × Space3) : RecoilInput := (total z.1, nullVec (z.1 0), 0)
  have hHardTotal : Continuous (fun z : Shell 2 × Space3 => total z.1) := by
    unfold total nullVec
    fun_prop
  have hx : Continuous x := by unfold x total nullVec; fun_prop
  have hx₀ : Continuous x₀ := by unfold x₀ total nullVec; fun_prop
  have hxBase : x (p, 0) = base := by simp only [x, base, recoil_nullVec_zero]
  have hx₀Base : x₀ (p, 0) = base := rfl
  have hNear : Tendsto x (𝓝 (p, 0)) (𝓝 base) :=
    hx.continuousAt.tendsto.trans (le_of_eq (congrArg nhds hxBase))
  have hNear₀ : Tendsto x₀ (𝓝 (p, 0)) (𝓝 base) :=
    hx₀.continuousAt.tendsto.trans (le_of_eq (congrArg nhds hx₀Base))
  have hTotalNear : ∀ᶠ z in 𝓝 (p, (0 : Space3)), recoilTotal (x z) ∈ futureCone :=
    hNear.eventually (hTotal.continuousAt.tendsto.eventually
      (isOpen_futureCone.mem_nhds hTimelike))
  have hAxisNear : ∀ᶠ z in 𝓝 (p, (0 : Space3)), recoilAxis (x z) ≠ 0 :=
    hNear.eventually (hAxis.continuousAt.eventually_ne hAxisNe)
  have hHardNear : ∀ᶠ z : Shell 2 × Space3 in 𝓝 (p, 0), total z.1 ∈ futureCone :=
    hHardTotal.continuousAt.preimage_mem_nhds (isOpen_futureCone.mem_nhds hp)
  refine ⟨C, C.coe_nonneg, ?_⟩
  filter_upwards [hNear.eventually hs, hNear₀.eventually hs, hTotalNear, hAxisNear, hHardNear]
    with z hz hz₀ hzt hza hzh
  let k : Shell 3 := Fin.snoc z.1 z.2
  have hfirst : k 0 = z.1 0 := Fin.snoc_apply_zero (α := fun _ : Fin 3 => Space3) _ _
  have hlast : k 2 = z.2 := Fin.snoc_last (α := fun _ : Fin 3 => Space3) _ _
  have htotal : total k = recoilTotal (x z) := total_shell_snoc z.1 z.2
  have hcone : total k ∈ futureCone := htotal ▸ hzt
  have hdir : direction k = unitDirection (recoilAxis (x z)) := by
    simp only [direction, recoil, recoilAxis, recoilRestTotal, recoilTotal, htotal, hfirst,
      hlast, x, add_sub_cancel_right]
  have hunit : ‖direction k‖ = 1 := hdir ▸ norm_unitDirection_eq_one hza
  let n : Angle := ⟨direction k, mem_sphere_zero_iff_norm.mpr hunit⟩
  have hconserve : total (softNominalPair k) = total k := total_boostedRestPair _ hcone n
  have hMarked : F (x z) = softNominalPair k := by
    rw [softNominalPair_eq_nominal k hcone hunit]
    funext i
    exact congrArg Prod.snd (recoilNominal_eq z.1 z.2 i)
  have hZero : F (x₀ z) = z.1 := by
    funext i
    change (recoilNominal i (total z.1, nullVec (z.1 0), (0 : Four))).2 = z.1 i
    rw [← recoil_nullVec_zero, recoilNominal_eq, hardShift_nominal_zero z.1 hzh]
    rfl
  have hd : dist (x z) (x₀ z) = ‖z.2‖ := by
    simp [dist_eq_norm, x, x₀, nullVec]
  refine ⟨hcone, hunit, hconserve, ?_⟩
  simpa only [hMarked, hZero, hd] using hLip.dist_le_mul _ hz _ hz₀

/-- On any compact family of timelike hard pairs, a single mark radius
and a single linear recoil bound work, including at the zero mark. -/
theorem softNominalPair_recoil (V : Set (Shell 2)) (hV : IsCompact V)
    (hTimelike : ∀ p ∈ V, total p ∈ futureCone) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ k : Shell 3, firstTwo k ∈ V → ‖k 2‖ ≤ δ →
        total k ∈ futureCone ∧ ‖direction k‖ = 1 ∧ total (softNominalPair k) = total k ∧
          dist (softNominalPair k) (firstTwo k) ≤ C * ‖k 2‖ := by
  classical
  choose C hC hLocal using fun p : V => softNominalPair_recoil_local p (hTimelike p p.2)
  choose U hU W hW hBox using fun p : V => mem_nhds_prod_iff.mp (hLocal p)
  obtain ⟨t, hCover⟩ := hV.elim_nhds_subcover' (fun p hp => U ⟨p, hp⟩) (fun p hp => hU ⟨p, hp⟩)
  have hMark : (⋂ p ∈ t, W p) ∈ 𝓝 (0 : Space3) :=
    (Filter.biInter_finset_mem t).mpr fun p _ => hW p
  obtain ⟨r, hr, hRadius⟩ := Metric.mem_nhds_iff.mp hMark
  refine ⟨∑ p ∈ t, C p, Finset.sum_nonneg (fun p _ => hC p), r / 2, half_pos hr, ?_⟩
  intro k hk hsoft
  obtain ⟨p, hpt, hpk⟩ := mem_iUnion₂.mp (hCover hk)
  have hMarkMem : k 2 ∈ W p := by
    have hball : k 2 ∈ Metric.ball (0 : Space3) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hsoft.trans_lt (half_lt_self hr)
    exact mem_iInter₂.mp (hRadius hball) p hpt
  have hsnoc : (Fin.snoc (firstTwo k) (k 2) : Shell 3) = k := by
    have hinit : firstTwo k = Fin.init k := by
      funext i
      fin_cases i <;> rfl
    rw [hinit]
    exact Fin.snoc_init_self k
  have hResult := hBox p (show (firstTwo k, k 2) ∈ U p ×ˢ W p from ⟨hpk, hMarkMem⟩)
  change total (Fin.snoc (firstTwo k) (k 2)) ∈ futureCone ∧
    ‖direction (Fin.snoc (firstTwo k) (k 2))‖ = 1 ∧
    total (softNominalPair (Fin.snoc (firstTwo k) (k 2))) =
      total (Fin.snoc (firstTwo k) (k 2)) ∧
    dist (softNominalPair (Fin.snoc (firstTwo k) (k 2))) (firstTwo k) ≤ C p * ‖k 2‖ at hResult
  rw [hsnoc] at hResult
  obtain ⟨hcone, hunit, htotal, hdist⟩ := hResult
  refine ⟨hcone, hunit, htotal, hdist.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact Finset.single_le_sum (fun q _ => hC q) hpt

end QG.Scalar.Scattering
