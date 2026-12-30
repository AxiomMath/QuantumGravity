import QG.Scalar.Geometry.Radial.Mesh.RadialNativePath
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalSpectrum
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalWeightMargins

/-! Actual pointwise temporal rates of the Volume IV symmetrizer. -/

noncomputable section
open Filter Set Matrix
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Geometry QG.Geometry.Hamiltonian

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private def radialWeightExponent (c : Component) (j : Option Axis) : ℝ :=
  match c, j with
  | .inr _, none => -3 / 2
  | .inr _, some _ => 1 / 2
  | .inl _, none => 1 / 2
  | .inl _, some _ => -3 / 2

private theorem radial_weight_formula (A : Canonical.BH.Continuation g J) (t : ℝ) (x : Space3)
    (c : Component) (j : Option Axis) :
    (1 + (A.a t).2.1 x) * (1 + (A.a t).1.1 x) ^ radialWeightExponent c j =
      radialPrincipalWeight A t x c j := by
  obtain ⟨h₂, h₆⟩ := radial_wave_coefficient_physical_readout A t x
  cases c <;> cases j <;> first | exact h₂ | exact h₆

/-- Pointwise temporal differentiability of the actual lapse correction.
It follows from joint smoothness on compact time neighbourhoods. -/
theorem radial_centre_lapse_differentiable (A : Canonical.BH.Continuation g J) (t : ℝ) (x : Space3) :
    DifferentiableAt ℝ (fun s => (A.a s).2.1 x) t := by
  let I := Icc (t-1) (t+1)
  have hJoint := radial_centre_auxiliary_joint_on_compact A (K := I) isCompact_Icc (true, none) 1
  have ht : t ∈ Ioo (t-1) (t+1) := ⟨by linarith, by linarith⟩
  have hN : I ×ˢ (univ : Set Space3) ∈ 𝓝 (t,x) :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
      (Set.prod_mono_left Ioo_subset_Icc_self)
  have hc := hJoint.contDiffAt hN
  have hLine : HasDerivAt (fun s : ℝ => (s,x)) ((1,0) : ℝ × Space3) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hLine).differentiableAt

/-- The actual temporal square-root derivative has a formula involving
only the lapse time derivative and the diagonal ADM metric rate.
The weights are taken on the original radial solution. -/
theorem radial_centre_sqrt_weight_temporal_rate (A : Canonical.BH.Continuation g J)
    (t : ℝ) (x : Space3) (c : Component) (j : Option Axis) :
    let z := A.a t
    let N := 1 + z.2.1 x
    let U := 1 + z.1.1 x
    let p := radialWeightExponent c j
    let W := radialPrincipalWeight A t x c j
    let X := generator units (Energy.data (A.y t)) (Energy.potentials z) (1 + z.2.1) z.2.2 x
    HasDerivAt (fun s => Real.sqrt (radialPrincipalWeight A s x c j))
      ((deriv (fun s => (A.a s).2.1 x) t * U ^ p +
        N * (X.metric.trace / 3 * (p * U ^ (p - 1)))) / (2 * Real.sqrt W)) t := by
  intro z N U p W X
  have hU : 0 < U := by
    change 0 < 1 + (A.a t).1.1 x
    rw [((A.lift t).2.2.2.1 x).1]
    have hp := regularSolve_conformal_ge_one (regularSolve_toAmp_of_represents (A.lift t)) x
    linarith only [zero_lt_one.trans_le (one_le_pow₀ hp (n := 4))]
  have hW : 0 < W := by
    obtain ⟨m, hm, _, _, hBound⟩ := radial_principal_weight_margins_on_compact A
      (K := {t}) isCompact_singleton
    exact hm.trans_le (hBound t (mem_singleton t) x c j).1
  have hN := (radial_centre_lapse_differentiable A t x).hasDerivAt.const_add 1
  have hConform := (radial_centre_conformal_temporal_rate A t x).const_add 1
  have hP := hConform.rpow_const (p := p) (Or.inl hU.ne')
  have hMul := hN.fun_mul hP
  have he : (fun s => (1 + (A.a s).2.1 x) * (1 + (A.a s).1.1 x) ^ p) =
      fun s => radialPrincipalWeight A s x c j := funext fun s => radial_weight_formula A s x c j
  rw [he] at hMul
  have hd := hMul.sqrt hW.ne'
  apply hd.congr_deriv
  dsimp only [U, N, X]
  ring

end QG.Scalar.Geometry.Dirichlet
