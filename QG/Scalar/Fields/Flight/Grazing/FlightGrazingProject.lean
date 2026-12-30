import QG.Scalar.Fields.Flight.Grazing.FlightGrazingFourier
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingScreen

/-! Apply the physical screen projection to the moving Cartesian Fourier series. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The projected Fourier series retains the derivative, error estimate and
localized tail bound on the physical screen. -/
theorem flight_grazing_project :
    ∃ P : (Component → Lp ℂ 2 (volume : Measure Space3)) →L[ℂ] amplitudeSpace,
    let C := Real.sqrt (Fintype.card Component)
    ‖P‖ ≤ C ∧
    (∀ u, Amplitude (frameRep (P u).val)) ∧
    (∀ (v : Component → ℝ → Lp ℂ 2 (volume : Measure Space3))
       (w D : Component → Lp ℂ 2 (volume : Measure Space3)) (t ε : ℝ),
       0 ≤ ε → (∀ a, HasDerivAt (v a) (w a) t ∧ ‖Complex.I • w a - D a‖ ≤ ε) →
       HasDerivAt (fun s => P (fun a => v a s)) (P w) t ∧ ‖Complex.I • P w - P D‖ ≤ C*ε) ∧
    ∀ (u : Component → Lp ℂ 2 (volume : Measure Space3)) (f : Component → 𝓢(Space3, ℂ)),
      (∀ a, ⇑(u a) =ᵐ[volume] (f a)) →
      let raw := fun k a => faceFlatComplexFourier (f a) k
      let g := frameRep (P u).val
      (∀ᵐ k ∂volume, g k = radialMeshFibreProjection k (raw k)) ∧
      ∀ (S : Set Space3), MeasurableSet S → ∀ {ε : ℝ},
        (∀ a, (∫ k in S, ‖raw k a‖^2) ≤ ε^2) →
        ∀ a, (∫ k in S, ‖g k a‖^2) ≤ (C*ε)^2 := by
  obtain ⟨Q, hQ, _, hscreen⟩ := flight_grazing_screen
  obtain ⟨U, hUnorm, hFourier⟩ := flight_grazing_fourier
  let C := Real.sqrt (Fintype.card Component)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hCsq : C ^ 2 = Fintype.card Component :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have hU : ‖U‖ ≤ C := by
    apply U.opNorm_le_bound hC
    intro u
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
    rw [hUnorm, mul_pow, hCsq]
    calc
      _ ≤ ∑ _ : Component, ‖u‖ ^ 2 := Finset.sum_le_sum fun a _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm u a) 2
      _ = _ := by simp [nsmul_eq_mul]
  let P := Q.comp U
  have hP : ‖P‖ ≤ C := (Q.opNorm_comp_le U).trans
    ((mul_le_mul hQ hU (norm_nonneg U) zero_le_one).trans_eq (one_mul C))
  have hPhysical (u : Component → FourierLp) : Amplitude (frameRep (P u).val) :=
    ⟨fun a => (PiLp.proj 2 (fun _ : Component => ℂ) (𝕜 := ℂ) a).comp_memLp (P u).val,
      (P u).property⟩
  refine ⟨P, hP, hPhysical, ?_, ?_⟩
  · intro v w D t ε hε hv
    have hd : HasDerivAt (fun s a => v a s) w t :=
      hasDerivAt_pi.2 fun a => (hv a).1
    refine ⟨(P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd, ?_⟩
    have hErr : ‖Complex.I • w - D‖ ≤ ε :=
      (pi_norm_le_iff_of_nonneg hε).2 fun a => (hv a).2
    have hmap : P (Complex.I • w - D) = Complex.I • P w - P D := by
      rw [map_sub, map_smul]
    rw [← hmap]
    exact (P.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hErr hC))
  · intro u f hf
    let raw : Amp := fun k a => faceFlatComplexFourier (f a) k
    let g := frameRep (P u).val
    have hraw : frameRep (U u) =ᵐ[volume] raw := by
      have hcols : ∀ᵐ k ∂volume, ∀ a, frameRep (U u) k a = raw k a :=
        ae_all_iff.2 fun a => hFourier u a (f a) (hf a)
      exact hcols.mono fun _ hk => funext hk
    have hproj : g =ᵐ[volume] fun k => radialMeshFibreProjection k (raw k) := by
      filter_upwards [(hscreen (U u)).1, hraw] with k hk hkr
      exact hk.trans (congrArg (radialMeshFibreProjection k) hkr)
    refine ⟨hproj, ?_⟩
    intro S hS ε hTail a
    have hGint (b : Component) : Integrable (fun k => ‖g k b‖ ^ 2) volume :=
      ((hPhysical u).1 b).integrable_norm_pow (by decide)
    have hRawint (b : Component) : Integrable (fun k => ‖raw k b‖ ^ 2) volume :=
      ((faceFlatComplexFourier (f b)).memLp 2 volume).integrable_norm_pow (by decide)
    have hTotal : (∫ k in S, ∑ b, ‖g k b‖ ^ 2) ≤ ∫ k in S, ∑ b, ‖raw k b‖ ^ 2 := by
      refine ((hscreen (U u)).2 S hS).trans_eq ?_
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hraw] with k hk
      rw [hk]
    calc
      (∫ k in S, ‖g k a‖ ^ 2) ≤ ∫ k in S, ∑ b, ‖g k b‖ ^ 2 := by
        apply setIntegral_mono_on (hGint a).integrableOn
          (integrable_finsetSum _ fun b _ => hGint b).integrableOn hS
        intro k _
        exact Finset.single_le_sum (fun b _ => sq_nonneg ‖g k b‖) (Finset.mem_univ a)
      _ ≤ ∫ k in S, ∑ b, ‖raw k b‖ ^ 2 := hTotal
      _ = ∑ b, ∫ k in S, ‖raw k b‖ ^ 2 :=
        integral_finsetSum _ fun b _ => (hRawint b).integrableOn
      _ ≤ ∑ _ : Component, ε ^ 2 := Finset.sum_le_sum fun b _ => hTail b
      _ = (C * ε) ^ 2 := by rw [mul_pow, hCsq]; simp [nsmul_eq_mul]

end QG.Scalar.Fields
