import QG.Scalar.Geometry.Dirichlet.ScalarAction
import QG.Scalar.Geometry.Dirichlet.ScalarConfiguration
import QG.Scalar.Geometry.Dirichlet.ConfigurationPair
import QG.Scalar.Geometry.Dirichlet.FieldPath
import QG.Scalar.Geometry.Dirichlet.MomentumPair
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Geometry.Flow.SliceSmooth

/-! Both scalar equations follow from testing the stationary
energy in compact scalar directions. Continuity upgrades
the weak identity to every point in space. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Geometry.Dirichlet
open ScalarModel Canonical QG.Geometry Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000

variable {c : Constants} {B : StationaryEnergy c} {y : Amp} {a : Aux}

theorem equal_of_compact_test {f g : Function3} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ q : Test, HasCompactSupport ⇑q → (∫ x, f x * q x) = ∫ x, g x * q x) :
    f = g := by
  refine Measure.eq_of_ae_eq (show f =ᵐ[volume] g from ?_) hf hg
  refine ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable ?_
  intro φ hφ hφc
  let q : Test := hφc.toSchwartzMap hφ
  change (∫ x, q x * f x) = ∫ x, q x * g x
  simp_rw [mul_comm (q _)]
  exact h q hφc

theorem generator_phi_continuous (hs : SmoothEnergy y) (ha : Energy.Stationary c y 0 a) :
    Continuous (fun x => (Hamiltonian.generator c (Energy.data y) (Energy.potentials a)
      (1 + a.2.1) a.2.2 x).phi) := by
  have hr := Energy.regularPoint_of_stationary ha hs
  have hmat : Continuous ((Energy.data y).metric c (Energy.potentials a)) :=
    continuous_pi fun i => continuous_pi fun j => (hr.metric i j).continuous
  have hφ : ContDiff ℝ 1 (Energy.data y).phi := (Energy.position_smooth hs sc).of_le (by norm_num)
  refine (((continuous_const (y := (1 : ℝ))).add hr.n.continuous).mul
    ((Energy.velocity_smooth hs sc).continuous.div (Real.continuous_sqrt.comp hmat.matrix_det)
      (fun x => (Real.sqrt_pos.mpr (hr.positive x).det_pos).ne'))).add ?_
  exact continuous_finsetSum _ fun i _ => (hr.v i).continuous.mul (partialD_continuous hφ i)

namespace PhaseGradient
variable (G : PhaseGradient B)

/-- The Fourier scalar velocity equals the local Hamiltonian generator
with the actual solved lapse, shift and metric. -/
theorem scalar_configuration (hy : inBall G.radius y) (hs : SmoothEnergy y) :
    velocity (G.grad y) sc = fun x =>
      (Hamiltonian.generator c (Energy.data y) (Energy.potentials (B.lift y))
        (1 + (B.lift y).2.1) (B.lift y).2.2 x).phi := by
  have hb : inBall B.radius y := ⟨hy.1, hy.2.trans_le G.subset⟩
  have ha : Energy.Stationary c y 0 (B.lift y) := (B.constrained y hb hs).1
  have hg := G.grad_smoothEnergy hy hs
  apply equal_of_compact_test (Energy.velocity_smooth hg sc).continuous
    (generator_phi_continuous hs ha)
  intro q hq
  let z : Label := ((0, 0), (0, q))
  have hz := CarrierLabels.smoothLabels c z
  have hD := B.free_deriv hb hs hz
  rw [G.slope_eq hy (hz 2)] at hD
  rw [← scalar_momentum_pair c hg q]
  exact hD.unique (scalar_momentum_deriv hs ha q hq)

/-- The Hamiltonian force on scalar momentum is the divergence of the
densitized scalar current, with the sign fixed by configuration tests. -/
theorem scalar_momentum (hy : inBall G.radius y) (hs : SmoothEnergy y) :
    velocity (vectorField (G.grad y)) sc = fun x =>
      (Hamiltonian.generator c (Energy.data y) (Energy.potentials (B.lift y))
        (1 + (B.lift y).2.1) (B.lift y).2.2 x).pi := by
  have hb : inBall B.radius y := ⟨hy.1, hy.2.trans_le G.subset⟩
  have ha : Energy.Stationary c y 0 (B.lift y) := (B.constrained y hb hs).1
  have hg := G.grad_smoothEnergy hy hs
  have hv : SmoothEnergy (vectorField (G.grad y)) :=
    fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hg (m + 1))).1)).1
  apply equal_of_compact_test (Energy.velocity_smooth hv sc).continuous
    (generator_pi_continuous hs ha)
  intro q hq
  let z : Label := ((0, q), (0, 0))
  have hz := CarrierLabels.smoothLabels c z
  have hD := B.free_deriv hb hs hz
  rw [G.slope_eq hy (hz 2)] at hD
  apply neg_injective
  rw [← scalar_configuration_pair c hg q]
  exact hD.unique (scalar_configuration_deriv hs ha q hq)

/-- Pointwise scalar Hamilton equations in the reconstructed metric. -/
theorem solves_scalar {s T : ℝ} {f : ℝ → Amp} (hr : s ≤ G.radius)
    (hf : solves s G.grad y f T) {t : ℝ} (ht : t ∈ Set.Ioo (-T) T) (r : Space3) :
    let a := B.lift (f t)
    let V := Hamiltonian.generator c (Energy.data (f t)) (Energy.potentials a)
      (1 + a.2.1) a.2.2 r
    HasDerivAt (fun u => position (f u) sc r) V.phi t ∧
      HasDerivAt (fun u => velocity (f u) sc r) V.pi t := by
  obtain ⟨hb, hs, _⟩ := hf.2 t (Set.Ioo_subset_Icc_self ht)
  have hy : inBall G.radius (f t) := ⟨hb.1, hb.2.trans_le hr⟩
  have hp := solves_position_deriv hf ht sc r
  have hm := solves_velocity_deriv hf ht sc r
  rw [G.scalar_configuration hy hs] at hp
  rw [G.scalar_momentum hy hs] at hm
  exact ⟨hp, hm⟩

end PhaseGradient
end QG.Scalar.Geometry.Dirichlet
