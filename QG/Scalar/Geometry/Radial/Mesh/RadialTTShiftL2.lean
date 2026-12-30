import QG.Scalar.Geometry.Radial.Mesh.RadialTTShift

/-! The Fourier price of the shifted longitudinal tensor uses the L²
input and the H² price of the spatial coefficient gradient. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Boson.TensorTests

open private momentumDecay momentumDecay_memLp localInvNorm localInvNorm_memLp
  from QG.Scalar.Geometry.Dirichlet.Fourier

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The commutator coefficient price is bounded by one inhomogeneous
order-two norm of its Fourier gradient. This also gives integrability
of the coefficient spectrum itself in Cartesian dimension three. -/
theorem radial_screen_coefficient_integrable :
    ∃ D : ℝ≥0∞, D < ∞ ∧ ∀ {d : Space3 → ℂ}, Measurable d →
      let w := fun k : Space3 => (1 + ‖k‖ ^ 2) * (‖k‖ * ‖d k‖)
      MemLp w 2 volume →
      Integrable d ∧ MemLp (fun k => ‖k‖ * ‖d k‖) 1 volume ∧
        eLpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume ≤ D * eLpNorm w 2 volume := by
  refine ⟨eLpNorm momentumDecay 2 volume, momentumDecay_memLp.eLpNorm_lt_top, ?_⟩
  intro d hd w hw
  let f (k : Space3) := ‖k‖ * ‖d k‖
  have hEq : momentumDecay • w = f := by
    funext k
    change (1 + ‖k‖ ^ 2)⁻¹ * ((1 + ‖k‖ ^ 2) * f k) = f k
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 1 + ‖k‖ ^ 2 ≠ 0), one_mul]
  have hf : MemLp f 1 volume := hEq ▸ momentumDecay_memLp.smul hw
  have hBound : eLpNorm f 1 volume ≤ eLpNorm momentumDecay 2 volume * eLpNorm w 2 volume := by
    rw [← hEq]
    exact eLpNorm_smul_le_mul_eLpNorm momentumDecay_memLp.aestronglyMeasurable hw.aestronglyMeasurable
  have hMajor := memLp_one_iff_integrable.mp ((momentumDecay_memLp.add localInvNorm_memLp).smul
    (r := 1) hw)
  have hD : Integrable d := by
    refine hMajor.mono' hd.aestronglyMeasurable ?_
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    change ‖d k‖ ≤ (momentumDecay k + localInvNorm k) * w k
    have hpos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hW : 0 ≤ w k := by positivity
    by_cases hi : ‖k‖ < 1
    · have hloc : localInvNorm k = ‖k‖⁻¹ := by simp [localInvNorm, hi]
      have hh : ‖k‖⁻¹ * w k = (1 + ‖k‖ ^ 2) * ‖d k‖ := by
        change ‖k‖⁻¹ * ((1 + ‖k‖ ^ 2) * (‖k‖ * ‖d k‖)) = _
        rw [mul_left_comm, ← mul_assoc ‖k‖⁻¹, inv_mul_cancel₀ hpos.ne', one_mul]
      calc
        ‖d k‖ ≤ (1 + ‖k‖ ^ 2) * ‖d k‖ := le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
        _ = ‖k‖⁻¹ * w k := hh.symm
        _ ≤ _ := by
          rw [hloc]
          have hm : 0 ≤ momentumDecay k := by unfold momentumDecay; positivity
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hm) hW
    · have hm : momentumDecay k * w k = f k := congrFun hEq k
      calc
        ‖d k‖ ≤ ‖k‖ * ‖d k‖ := le_mul_of_one_le_left (norm_nonneg _) (le_of_not_gt hi)
        _ = momentumDecay k * w k := hm.symm
        _ = _ := by simp [localInvNorm, hi]
  exact ⟨hD, hf, hBound⟩

/-- The differentiated screen of a scalar times a longitudinal tensor
has no derivative loss. The screen-kernel premise is furnished by
`radial_screen_longitudinal` for the angular longitudinal symbol. -/
theorem radial_screen_shift_output_L2 :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (d : Space3 → ℂ) (u : Amp)
      (b : Component) (i : Axis), Measurable d →
      (∀ a, Measurable (fun k => u k a)) → (∀ a, MemLp (fun k => u k a) 2 volume) →
      (∀ k, radialMeshFibreProjection k (u k) b = 0) →
      let w := fun k : Space3 => (1 + ‖k‖ ^ 2) * (‖k‖ * ‖d k‖)
      MemLp w 2 volume →
      let H := fun k : Space3 => (Complex.I * (k i : ℂ)) *
        ∑ a, screenCoordinate a k b * ∫ q, d q * u (k - q) a
      MemLp H 2 volume ∧ eLpNorm H 2 volume ≤
        C * eLpNorm w 2 volume * ∑ a, eLpNorm (fun k => u k a) 2 volume := by
  obtain ⟨C, _, hC⟩ := radial_screen_commutator_L2
  obtain ⟨D, hD, hCoeff⟩ := radial_screen_coefficient_integrable
  refine ⟨‖C‖ₑ * D, ENNReal.mul_lt_top enorm_lt_top hD, ?_⟩
  intro d u b i hd hu hu₂ hZero w hw H
  obtain ⟨hd₁, hDerivative, hW⟩ := hCoeff hd hw
  have he := radial_screen_commutator_outputDerivative_ae hd hd₁ hu hu₂ b i hZero
  let F (a : Component) (k : Space3) :=
    ∫ q, radialScreenCommutatorKernel true d (fun l => u l a) a b i k q
  have hF (a : Component) := (hC d (fun k => u k a) a b i true hd (hu a) hDerivative (hu₂ a)).2
  have hSum : (fun k => ∑ a, F a k) = ∑ a, F a := by
    funext k
    simp only [Finset.sum_apply]
  have hMF : MemLp (fun k => ∑ a, F a k) 2 volume :=
    memLp_finsetSum Finset.univ (fun a _ => (hF a).1)
  change (fun k => ∑ a, F a k) =ᵐ[volume] H at he
  rw [hSum] at hMF he
  refine ⟨hMF.ae_eq he, ?_⟩
  rw [← eLpNorm_congr_ae he]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => (hF a).2.trans ?_
  rw [mul_assoc ‖C‖ₑ D]
  gcongr

end QG.Scalar.Geometry
