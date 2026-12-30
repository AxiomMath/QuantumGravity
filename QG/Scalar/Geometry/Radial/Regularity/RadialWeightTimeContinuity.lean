import QG.Scalar.Geometry.Radial.Evolution.RadialCentreFreeSecants
import QG.Scalar.Geometry.MassVariation.MassRayMixed

/-! Continuity and the compact-date uniform bound for the time coefficient
in the conjugated radial physical equation. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry

open private radialWeightExponent radial_weight_formula from QG.Scalar.Geometry.Radial.Evolution.RadialTemporalWeight
open private contDiffOn_timeDeriv_of_joint from QG.Scalar.Geometry.MassVariation.MassRayMixed

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private theorem radial_centre_auxiliary_joint (A : Canonical.BH.Continuation g J)
    (q : AuxiliarySlot) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × Space3 => auxiliarySlot (A.a p.1) q p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  let I := Icc (t-1) (t+1)
  have ht : t ∈ Ioo (t-1) (t+1) := ⟨by linarith, by linarith⟩
  have hN : I ×ˢ (univ : Set Space3) ∈ 𝓝 (t,x) :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono_left Ioo_subset_Icc_self)
  exact (radial_centre_auxiliary_joint_on_compact A (K := I) isCompact_Icc q n).contDiffAt hN

private theorem radial_centre_sqrt_weight_joint (A : Canonical.BH.Continuation g J)
    (c : Component) (j : Option Axis) (n : ℕ) :
    ContDiff ℝ n (fun p : ℝ × Space3 => Real.sqrt (radialPrincipalWeight A p.1 p.2 c j)) := by
  let U (p : ℝ × Space3) := 1 + (A.a p.1).1.1 p.2
  let N (p : ℝ × Space3) := 1 + (A.a p.1).2.1 p.2
  have hU : ContDiff ℝ n U := contDiff_const.add (radial_centre_auxiliary_joint A (false, none) n)
  have hN : ContDiff ℝ n N := contDiff_const.add (radial_centre_auxiliary_joint A (true, none) n)
  have hu (p : ℝ × Space3) : U p ≠ 0 := by
    change 1 + (A.a p.1).1.1 p.2 ≠ 0
    rw [((A.lift p.1).2.2.2.1 p.2).1]
    have hψ := regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift p.1)) p.2
    have h := one_le_pow₀ hψ (n := 4)
    linarith
  have he : (fun p : ℝ × Space3 => N p * U p ^ radialWeightExponent c j) =
      fun p => radialPrincipalWeight A p.1 p.2 c j := funext fun p => radial_weight_formula A p.1 p.2 c j
  have hn := hN.mul (hU.rpow_const_of_ne (p := radialWeightExponent c j) hu)
  rw [he] at hn
  apply hn.sqrt
  intro p
  obtain ⟨m, hm, _, _, h⟩ := radial_principal_weight_margins_on_compact A
    (K := {p.1}) isCompact_singleton
  exact (hm.trans_le (h p.1 (mem_singleton _) p.2 c j).1).ne'

/-- The time derivative of the square-root weight is jointly continuous
on the actual continuation in time and physical space. -/
theorem radial_centre_sqrt_weight_time_deriv_continuous (A : Canonical.BH.Continuation g J)
    (c : Component) (j : Option Axis) :
    Continuous (fun p : ℝ × Space3 =>
      deriv (fun s => Real.sqrt (radialPrincipalWeight A s p.2 c j)) p.1) := by
  have hSmooth : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1)
      (fun p : ℝ × Space3 => Real.sqrt (radialPrincipalWeight A p.1 p.2 c j))
      (univ ×ˢ univ) := by
    simpa only [univ_prod_univ, contDiffOn_univ, zero_add, Nat.cast_one] using
      radial_centre_sqrt_weight_joint A c j 1
  have h := contDiffOn_timeDeriv_of_joint isOpen_univ (n := 0) hSmooth
  simpa only [univ_prod_univ, continuousOn_univ] using h.continuousOn

/-- The time coefficient required by the conjugated remainder budget
is spatially measurable with one bound on each compact date set. -/
theorem radial_centre_sqrt_weight_time_coefficient_on_compact
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) :
    ∃ D ≥ (0 : ℝ), ∀ t ∈ K, ∀ c j,
      (let Hdot (x : Space3) := deriv (fun s => Real.sqrt (radialPrincipalWeight A s x c j)) t
       MeasureTheory.AEStronglyMeasurable Hdot MeasureTheory.volume ∧ ∀ x, ‖Hdot x‖ ≤ D) := by
  obtain ⟨D,hD,h⟩ := radial_centre_sqrt_weight_rate_bound A hK
  refine ⟨D,hD,fun t ht c j => ⟨?_,?_⟩⟩
  · exact ((radial_centre_sqrt_weight_time_deriv_continuous A c j).comp
      (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact fun x => Real.norm_eq_abs _ ▸ h t ht x c j

end QG.Scalar.Geometry.Dirichlet
