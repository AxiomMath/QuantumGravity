import QG.Scalar.Scattering.SoftLimits.Marks.SoftNominal
import QG.Scalar.Scattering.Radial.RadialHardChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The nominal emitter's direction varies at most linearly in the soft recoil. -/

noncomputable section
open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private contDiffAt_boostFormula from QG.Scalar.Scattering.Radial.RadialHardChart
open private rest_null_spatial_ne_zero from QG.Scalar.Scattering.Shifts.HardShiftGeometry

private theorem contDiffAt_timelike_mass {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {P : X → Four} (hP : ContDiffAt ℝ ∞ P x) (ht : P x ∈ futureCone) :
    ContDiffAt ℝ ∞ (fun y => invariantMass (P y)) x := by
  have hE := contDiff_fst.contDiffAt.comp x hP
  have hv := contDiff_snd.contDiffAt.comp x hP
  have hm := (Real.sqrt_pos.mp (invariantMass_pos_of_future _ ht)).ne'
  exact (((hE.neg.mul hE).add (hv.inner ℝ hv)).neg).sqrt hm

private theorem contDiffAt_timelike_boost {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {P k : X → Four} (hP : ContDiffAt ℝ ∞ P x) (hk : ContDiffAt ℝ ∞ k x)
    (ht : P x ∈ futureCone) : ContDiffAt ℝ ∞ (fun y => boostTo (P y) (k y)) x := by
  have hm := invariantMass_pos_of_future _ ht
  have hE : 0 < (P x).1 := (norm_nonneg _).trans_lt ht
  exact contDiffAt_boostFormula (contDiff_fst.contDiffAt.comp x hP)
    (contDiffAt_timelike_mass hP ht) (contDiff_snd.contDiffAt.comp x hP) hk
    (fun _ => rfl) hm.ne' (add_pos hE hm).ne'

private theorem contDiffAt_timelike_rest {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {P k : X → Four} (hP : ContDiffAt ℝ ∞ P x) (hk : ContDiffAt ℝ ∞ k x)
    (ht : P x ∈ futureCone) : ContDiffAt ℝ ∞ (fun y => rest (P y) (k y)) x := by
  have ht' : ((P x).1, -(P x).2) ∈ futureCone := by
    change ‖-(P x).2‖ < (P x).1
    rwa [norm_neg]
  exact contDiffAt_timelike_boost ((contDiff_fst.contDiffAt.comp x hP).prodMk
    (contDiff_snd.contDiffAt.comp x hP).neg) hk ht'

private theorem contDiffAt_unit_direction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {v : X → Space3} (hv : ContDiffAt ℝ ∞ v x) (hne : v x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => unitDirection (v y)) x :=
  ((hv.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hv

private theorem contDiffAt_rest_leg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {P : X → Four} {v : X → Space3} (hP : ContDiffAt ℝ ∞ P x)
    (hv : ContDiffAt ℝ ∞ v x) (ht : P x ∈ futureCone) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun y => restLeg (P y) (v y) i) x := by
  have hm := contDiffAt_timelike_mass hP ht
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun y =>
      (invariantMass (P y) / 2, (invariantMass (P y) / 2) • v y)) x
    exact (hm.div_const 2).prodMk ((hm.div_const 2).smul hv)
  · change ContDiffAt ℝ ∞ (fun y =>
      (invariantMass (P y) / 2, (-invariantMass (P y) / 2) • v y)) x
    exact (hm.div_const 2).prodMk ((hm.neg.div_const 2).smul hv)

-- The hard total, first hard leg, and added four-momentum are independent here.
private abbrev RecoilInput := Four × Four × Four

private def recoilTotal (x : RecoilInput) : Four := x.1 + x.2.2

private def recoilRestTotal (x : RecoilInput) : Four := rest (recoilTotal x) x.1

private def recoilAxis (x : RecoilInput) : Space3 :=
  (rest (recoilRestTotal x) (rest (recoilTotal x) x.2.1)).2

private def recoilNominal (i : Fin 2) (x : RecoilInput) : Four :=
  boostTo (recoilTotal x) (restLeg (recoilTotal x) (unitDirection (recoilAxis x)) i)

private theorem recoil_nullVec_zero : nullVec (0 : Space3) = 0 := by
  unfold nullVec
  rw [norm_zero]
  rfl

private theorem recoilNominal_eq (p : Shell 2) (q : Space3) (i : Fin 2) :
    recoilNominal i (total p, nullVec (p 0), nullVec q) = nominal (Fin.snoc p q) i := by
  let k : Shell 3 := Fin.snoc p q
  have hfirst : k 0 = p 0 := Fin.snoc_apply_zero (α := fun _ : Fin 3 => Space3) q p
  have hlast : k 2 = q := Fin.snoc_last (α := fun _ : Fin 3 => Space3) q p
  have htotal : total k = total p + nullVec q := total_shell_snoc p q
  change _ = nominal k i
  simp only [recoilNominal, recoilAxis, recoilRestTotal, recoilTotal, nominal, direction, recoil,
    hfirst, hlast, htotal, add_sub_cancel_right]

private theorem timelike_pair_leg_ne_zero (p : Shell 2) (hp : total p ∈ futureCone)
    (i : Fin 2) : p i ≠ 0 := by
  change ‖(total p).2‖ < (total p).1 at hp
  fin_cases i
  · intro h
    change p 0 = 0 at h
    simp [total, Fin.sum_univ_two, h, nullVec] at hp
  · intro h
    change p 1 = 0 at h
    simp [total, Fin.sum_univ_two, h, nullVec] at hp

private theorem contDiffAt_recoil_nominal_direction (p : Shell 2) (hp : total p ∈ futureCone)
    (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun x => unitDirection (recoilNominal i x).2)
      (total p, nullVec (p 0), (0 : Four)) := by
  let x : RecoilInput := (total p, nullVec (p 0), 0)
  have hH : ContDiffAt ℝ ∞ (fun y : RecoilInput => y.1) x := contDiff_fst.contDiffAt
  have hk : ContDiffAt ℝ ∞ (fun y : RecoilInput => y.2.1) x := by fun_prop
  have hP : ContDiffAt ℝ ∞ recoilTotal x := by unfold recoilTotal; fun_prop
  have hPx : recoilTotal x = total p := by simp [recoilTotal, x]
  have hPt := hPx ▸ hp
  have hR : ContDiffAt ℝ ∞ recoilRestTotal x := contDiffAt_timelike_rest hP hH hPt
  have hRx : recoilRestTotal x = (invariantMass (total p), 0) := by
    simpa only [recoilRestTotal, hPx, x] using rest_totalMomentum (total p) hp
  have hm := invariantMass_pos_of_future _ hp
  have hRt : recoilRestTotal x ∈ futureCone := by
    rw [hRx]
    change ‖(0 : Space3)‖ < invariantMass (total p)
    rwa [norm_zero]
  have hA : ContDiffAt ℝ ∞ recoilAxis x := contDiff_snd.contDiffAt.comp x
    (contDiffAt_timelike_rest hR (contDiffAt_timelike_rest hP hk hPt) hRt)
  have hAx : recoilAxis x ≠ 0 := by
    rw [recoilAxis, hRx, rest_at_rest _ hm, hPx]
    exact rest_null_spatial_ne_zero hp (timelike_pair_leg_ne_zero p hp 0)
  have hN : ContDiffAt ℝ ∞ (fun y => (recoilNominal i y).2) x := contDiff_snd.contDiffAt.comp x
    (contDiffAt_timelike_boost hP (contDiffAt_rest_leg hP
      (contDiffAt_unit_direction hA hAx) hPt i) hPt)
  have hzero : recoilNominal i x = nullVec (p i) := by
    rw [show x = (total p, nullVec (p 0), nullVec 0) by simp only [x, recoil_nullVec_zero],
      recoilNominal_eq, hardShift_nominal_zero p hp]
  exact contDiffAt_unit_direction hN (by
    change (recoilNominal i x).2 ≠ 0
    rw [hzero]
    exact timelike_pair_leg_ne_zero p hp i)

/-- Near a timelike hard pair with no mark, the emission-angle error is
bounded by a constant times the mark norm, uniformly over nearby hard pairs. -/
theorem hardShift_emissionAngle_recoil (p : Shell 2) (hp : total p ∈ futureCone) (i : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : Shell 2 × Space3 in 𝓝 (p, 0),
      |emissionAngle (Fin.snoc z.1 z.2) i -
        (1 - ⟪unitDirection (z.1 i), unitDirection z.2⟫_ℝ)| ≤ C * ‖z.2‖ := by
  let F := fun x : RecoilInput => unitDirection (recoilNominal i x).2
  let x := fun z : Shell 2 × Space3 => (total z.1, nullVec (z.1 0), nullVec z.2)
  let x₀ := fun z : Shell 2 × Space3 => (total z.1, nullVec (z.1 0), (0 : Four))
  have hF : ContDiffAt ℝ 1 F (total p, nullVec (p 0), (0 : Four)) :=
    (contDiffAt_recoil_nominal_direction p hp i).of_le (by simp)
  obtain ⟨C, s, hs, hLip⟩ := hF.exists_lipschitzOnWith
  have htotal : Continuous (fun z : Shell 2 × Space3 => total z.1) := by
    unfold total nullVec
    fun_prop
  have hnull : Continuous nullVec := by unfold nullVec; fun_prop
  have hfirst : Continuous (fun z : Shell 2 × Space3 => nullVec (z.1 0)) :=
    hnull.comp ((continuous_apply 0).comp continuous_fst)
  have hx : Continuous x := htotal.prodMk (hfirst.prodMk (hnull.comp continuous_snd))
  have hx₀ : Continuous x₀ := htotal.prodMk (hfirst.prodMk continuous_const)
  have hsx : ∀ᶠ z in 𝓝 (p, (0 : Space3)), x z ∈ s :=
    hx.continuousAt.preimage_mem_nhds (by simpa only [x, recoil_nullVec_zero] using hs)
  have hsx₀ : ∀ᶠ z in 𝓝 (p, (0 : Space3)), x₀ z ∈ s :=
    hx₀.continuousAt.preimage_mem_nhds hs
  have hcone : ∀ᶠ z : Shell 2 × Space3 in 𝓝 (p, 0), total z.1 ∈ futureCone :=
    htotal.continuousAt.preimage_mem_nhds (isOpen_futureCone.mem_nhds hp)
  refine ⟨C, C.coe_nonneg, ?_⟩
  filter_upwards [hsx, hsx₀, hcone] with z hz hz₀ hzt
  have hd : ‖x z - x₀ z‖ = ‖z.2‖ := by
    simp [x, x₀, nullVec]
  have hD := hLip.dist_le_mul _ hz _ hz₀
  simp only [dist_eq_norm, hd] at hD
  have hA : F (x z) = unitDirection (nominal (Fin.snoc z.1 z.2) i).2 := by
    dsimp only [F, x]
    rw [recoilNominal_eq]
  have hB : F (x₀ z) = unitDirection (z.1 i) := by
    dsimp only [F, x₀]
    rw [← recoil_nullVec_zero, recoilNominal_eq, hardShift_nominal_zero z.1 hzt]
    rfl
  let d := unitDirection z.2
  have hlast : (Fin.snoc z.1 z.2 : Shell 3) 2 = z.2 := Fin.snoc_last _ _
  change |emissionAngle (Fin.snoc z.1 z.2) i - (1 - ⟪unitDirection (z.1 i), d⟫_ℝ)| ≤ _
  rw [emissionAngle, hlast, ← hA, ← hB]
  change |(1 - ⟪F (x z), d⟫_ℝ) - (1 - ⟪F (x₀ z), d⟫_ℝ)| ≤ _
  rw [show (1 - ⟪F (x z), d⟫_ℝ) - (1 - ⟪F (x₀ z), d⟫_ℝ) =
    -⟪F (x z) - F (x₀ z), d⟫_ℝ by rw [inner_sub_left]; ring, abs_neg]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_unitDirection_le_one _)).trans hD)

end QG.Scalar.Scattering
