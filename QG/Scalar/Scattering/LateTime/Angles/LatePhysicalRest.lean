import QG.Scalar.Scattering.LateTime.Angles.LateFramePull
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

/-! The actual rest momenta of a laboratory shell. For a positive
laboratory leg and mass floor δ the moving rest legs retain δ²/2. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private measurable_rawRestShape from QG.Scalar.Scattering.Collision.Occupation.MarkedRestPermutation
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

variable {r : ℕ} {q : Shell r} {δ : ℝ}

def latePhysicalRest (q : Shell r) : Shell r :=
  invariantMass (total q) • restShape q

theorem measurable_latePhysicalRest (r : ℕ) : Measurable (latePhysicalRest (r:=r)) := by
  have hm : Measurable (fun q : Shell r => invariantMass (total q)) := by
    unfold invariantMass total nullVec minkowski
    fun_prop
  exact hm.smul (measurable_rawRestShape r)

theorem late_physical_total (hq : total q ∈ futureCone) :
    total (latePhysicalRest q) = (invariantMass (total q),0) := by
  rw [latePhysicalRest,total_smul _ (invariantMass_pos_of_future _ hq).le,total_restShape q hq]
  simp

theorem late_physical_map {P : Four} (hP : P ∈ futureCone) (he : total q = P) :
    momentumMap (inverseBoost (pairBoost P hP)) ∘ q = latePhysicalRest q := by
  subst P
  funext a
  change (rest (total q) (nullVec (q a))).2 =
    invariantMass (total q) • ((invariantMass (total q))⁻¹ • (rest (total q) (nullVec (q a))).2)
  rw [smul_inv_smul₀ (invariantMass_pos_of_future _ hP).ne']

theorem late_physical_floor (hδ : 0 < δ) (hq : LateLabRegion δ 1 q) (a : Fin r) :
    δ^2/2 ≤ ‖latePhysicalRest q a‖ := by
  have hP := hq.future hδ
  let M := invariantMass (total q)
  have hm : 0 < M := hδ.trans_le hq.mass
  have he := congrArg Prod.fst (nullVec_shellAt (restShape q) hm.le (total q) hP a)
  rw [shellAt_restShape q hP] at he
  change ‖q a‖ = (boostTo (total q) (M • nullVec (restShape q a))).1 at he
  simp only [boostTo,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,nullVec,real_inner_smul_right] at he
  have h : ‖q a‖ ≤ 2 * ‖restShape q a‖ := by
    rw [he]
    change ((total q).1 * (M * ‖restShape q a‖) + M * ⟪(total q).2, restShape q a⟫_ℝ) / M ≤ _
    rw [div_le_iff₀ hm]
    have hp : ‖(total q).2‖ ≤ 1 := (show ‖(total q).2‖ < (total q).1 from hP).le.trans hq.energy
    have hi := (real_inner_le_norm (total q).2 (restShape q a)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp)
    linarith only [mul_le_mul_of_nonneg_left hi hm.le,
      mul_le_of_le_one_left (mul_nonneg hm.le (norm_nonneg (restShape q a))) hq.energy]
  rw [latePhysicalRest,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hm.le]
  have hprod := mul_le_mul hq.mass (show δ/2 ≤ ‖restShape q a‖ by linarith [hq.leg a])
    (half_pos hδ).le hm.le
  exact le_trans (le_of_eq (by ring)) hprod

private theorem late_mass_motion {B : ℝ} (hP : total q ∈ futureCone)
    (he : (total q).1 ≤ 1)
    (h : LateMotion (fun p : Shell r => Real.log (invariantMass (total p))) q B) :
    LateMotion (fun p : Shell r => invariantMass (total p)) q B := by
  have hm := invariantMass_pos_of_future _ hP
  let f := fun p : Shell r => invariantMass (total p)
  let g := fun p => Real.log (f p)
  have hx : LateMotion Real.exp (g q) 1 := by
    refine ⟨Real.contDiff_exp.contDiffAt,?_⟩
    rw [← norm_deriv_eq_norm_fderiv,Real.deriv_exp,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (Real.exp_log hm).le.trans ((mass_le_lab_energy _ hP).trans he)
  have h' := LateMotion.comp (g:=g) h hx
  have hf : f =ᶠ[𝓝 q] fun z => Real.exp (g z) := by
    have hc : Continuous f := by unfold f invariantMass total nullVec minkowski; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hm)] with z hz
    exact (Real.exp_log hz).symm
  refine ⟨h'.1.congr_of_eventuallyEq hf,?_⟩
  change ‖fderiv ℝ f q‖ ≤ _
  rw [hf.fderiv_eq]
  simpa only [one_mul] using h'.2

theorem late_physical_motion (r : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (1 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ q : Shell r,
      LateLabRegion δ 1 q → LateMotion latePhysicalRest q (C/δ^b) := by
  obtain ⟨a,C,hC,hshape⟩ := late_shape_map_jet r
  obtain ⟨b,H,hH,hlog⟩ := late_lab_spin_jet r
  refine ⟨a+b,1+C+H,by linarith,?_⟩
  intro δ hδ q hq
  have hP := hq.future hδ.1
  have hm := invariantMass_pos_of_future _ hP
  have hs := hshape _ hδ q hP hq.energy hq.mass
    (fun i => norm_pos_iff.mp (hδ.1.trans_le (hq.leg i)))
  have hd := late_mass_motion hP hq.energy (hlog _ hδ q hP hq.energy hq.mass hq.leg).1
  have hleft : ‖invariantMass (total q)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg hm.le]
    exact (mass_le_lab_energy _ hP).trans hq.energy
  have hright : ‖restShape q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun i => (shell_leg_norm_le_total _ i).trans (by rw [total_restShape _ hP])
  refine ⟨hd.1.smul hs.1,?_⟩
  unfold latePhysicalRest
  rw [fderiv_fun_smul (hd.1.differentiableAt one_ne_zero) (hs.1.differentiableAt one_ne_zero)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply,add_div]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hleft).trans
    (hs.2.trans (late_lab_enlarge hδ hC (le_add_of_nonneg_left zero_le_one) (by omega))))
    ((mul_le_of_le_one_right (norm_nonneg _) hright).trans
      (hd.2.trans (late_lab_enlarge hδ hH le_rfl (by omega))))

end QG.Scalar.Scattering
