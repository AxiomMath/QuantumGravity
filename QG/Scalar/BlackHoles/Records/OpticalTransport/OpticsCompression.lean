import QG.Scalar.BlackHoles.Records.OpticalTransport.InstalledApertureProjection

/-! Analysis and synthesis on the literal radial optics basis. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open private opticsLp opticsLp_norm opticsLp_ae opticsLp_basis from
  QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy
open private momentum optical_momentum_band from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms

local notation "WaveL2" => (ℝ →₂[volume] ℂ)

variable {d : Mesh} {R : ℝ} {a : Aperture d R}

/-- The literal embedding of the finite optical carrier into radial Lebesgue space. -/
def opticsSynthesis (O : Optics a) : (Dits O.n).E →ₗᵢ[ℂ] WaveL2 where
  toLinearMap := {
    toFun := opticsLp O
    map_add' u v := by
      rw [opticsLp_basis O (u + v), opticsLp_basis O u, opticsLp_basis O v]
      simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
    map_smul' c v := by
      rw [opticsLp_basis O (c • v), opticsLp_basis O v, Finset.smul_sum]
      simp only [RingHom.id_apply, inner_smul_right, smul_smul] }
  norm_map' := opticsLp_norm O

theorem opticsSynthesis_ae (O : Optics a) (v : (Dits O.n).E) :
    (opticsSynthesis O v : Wave) =ᵐ[volume] O.V v :=
  opticsLp_ae O v

/-- Analysis in the same basis is the adjoint of the isometric synthesis. -/
def opticsAnalysis (O : Optics a) : WaveL2 →L[ℂ] (Dits O.n).E :=
  (opticsSynthesis O).toContinuousLinearMap.adjoint

theorem opticsAnalysis_inner (O : Optics a) (v : (Dits O.n).E) (f : WaveL2) :
    ⟪v, opticsAnalysis O f⟫_ℂ = ⟪opticsSynthesis O v, f⟫_ℂ :=
  (opticsSynthesis O).toContinuousLinearMap.adjoint_inner_right v f

theorem opticsAnalysis_norm_le (O : Optics a) (f : WaveL2) : ‖opticsAnalysis O f‖ ≤ ‖f‖ := by
  calc
    _ ≤ ‖opticsAnalysis O‖ * ‖f‖ := (opticsAnalysis O).le_opNorm f
    _ ≤ ‖f‖ := by
      unfold opticsAnalysis
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        fun v => by simp)

theorem opticsAnalysis_synthesis (O : Optics a) (v : (Dits O.n).E) :
    opticsAnalysis O (opticsSynthesis O v) = v := by
  apply ext_inner_left ℂ
  intro w
  rw [opticsAnalysis_inner, (opticsSynthesis O).inner_map_map]

theorem opticsSynthesis_analysis (O : Optics a) (f : WaveL2) :
    opticsSynthesis O (opticsAnalysis O f) = opticsProjection O f := by
  change opticsLp O (opticsAnalysis O f) = _
  rw [opticsLp_basis, opticsProjection]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun c : ℂ => c • opticsLp O (ket j)) (opticsAnalysis_inner O (ket j) f)

/-- The installed free Hamiltonian is the exact compression of radial
frequency multiplication. -/
theorem opticsAnalysis_momentum (O : Optics a) (v : (Dits O.n).E) :
    opticsAnalysis O (radialLp (optical_momentum_band (O.unit v v).2)) = O.H v := by
  apply ext_inner_left ℂ
  intro u
  rw [opticsAnalysis_inner, (O.forms u v).1]
  exact radialLp_inner (O.unit u u).2 (optical_momentum_band (O.unit v v).2)

end QG.Scalar.Records
