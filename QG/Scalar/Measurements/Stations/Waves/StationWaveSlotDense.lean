import QG.Scalar.Geometry.Dirichlet.Fourier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Extension of the scalar slot estimate from local smooth tests. -/

open MeasureTheory Set QG.ScalarModel QG.Scalar.Geometry
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem stationWaveSlotDense {T : FourierLp →L[ℝ] Radial} {M : ℝ}
    {D : Set Space3} (hd : IsOpen D)
    (test : ∀ f : FourierLp, ∀ g : Space3 → ℂ, ⇑f =ᵐ[volume] g →
      ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ D →
      ‖T f‖ ≤ M * ‖f‖)
    (u : FourierLp) (hu : ∀ᵐ k ∂volume, u k ≠ 0 → k ∈ D) :
    ‖T u‖ ≤ M * ‖u‖ := by
  let S : Submodule ℂ FourierLp :=
    { carrier := {f | ∃ g : Space3 → ℂ, ⇑f =ᵐ[volume] g ∧
        ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ D}
      zero_mem' := by
        exact ⟨0, Lp.coeFn_zero _ _ _, contDiff_const, HasCompactSupport.zero, by simp⟩
      add_mem' := by
        rintro f₁ f₂ ⟨g₁, he₁, hg₁, hc₁, hs₁⟩ ⟨g₂, he₂, hg₂, hc₂, hs₂⟩
        exact ⟨g₁ + g₂, (Lp.coeFn_add _ _).trans (he₁.add he₂), hg₁.add hg₂, hc₁.add hc₂,
          (tsupport_add g₁ g₂).trans (union_subset hs₁ hs₂)⟩
      smul_mem' := by
        rintro c f ⟨g, he, hg, hc, hs⟩
        refine ⟨c • g, (Lp.coeFn_smul c f).trans ?_, hg.const_smul c, hc.smul_left,
          (tsupport_smul_subset_right (fun _ => c) g).trans hs⟩
        exact he.mono fun k hk => congrArg (fun z : ℂ => c • z) hk }
  have hClosure : u ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    refine (Submodule.mem_orthogonal _ _).2 ?_
    intro v hv
    have hvD : ∀ᵐ k ∂volume, k ∈ D → v k = 0 := by
      apply hd.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (((Lp.memLp v).locallyIntegrable (by norm_num)).locallyIntegrableOn D)
      intro g hg hc hs
      let gC : Space3 → ℂ := Complex.ofReal ∘ g
      have hgC : ContDiff ℝ ∞ gC := Complex.ofRealCLM.contDiff.comp hg
      have hcC : HasCompactSupport gC := hc.comp_left Complex.ofReal_zero
      have hsC : tsupport gC ⊆ D := (tsupport_comp_subset Complex.ofReal_zero g).trans hs
      have hLp : MemLp gC 2 volume := hgC.continuous.memLp_of_hasCompactSupport hcC
      have hMem : hLp.toLp gC ∈ S := ⟨gC, hLp.coeFn_toLp, hgC, hcC, hsC⟩
      have hOrth := (Submodule.mem_orthogonal S v).1 hv _ hMem
      rw [L2.inner_def] at hOrth
      refine (integral_congr_ae ?_).trans hOrth
      filter_upwards [hLp.coeFn_toLp] with k hk
      change g k • v k = ⟪hLp.toLp gC k, v k⟫_ℂ
      rw [hk, RCLike.inner_apply']
      simp only [gC, Function.comp_apply, Complex.conj_ofReal, Complex.real_smul]
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hvD, hu] with k hvk huk
    by_cases hk : u k = 0
    · simp only [hk, inner_zero_right, Pi.zero_apply]
    · simp only [hvk (huk hk), inner_zero_left, Pi.zero_apply]
  have hClosed : IsClosed {f : FourierLp | ‖T f‖ ≤ M * ‖f‖} :=
    isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)
  have hTest : (S : Set FourierLp) ⊆ {f : FourierLp | ‖T f‖ ≤ M * ‖f‖} := by
    rintro f ⟨g, he, hg, hc, hs⟩
    exact test f g he hg hc hs
  exact closure_minimal hTest hClosed hClosure

end QG.Scalar.Measurements.Stations
