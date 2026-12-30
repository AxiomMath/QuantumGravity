import QG.Scalar.Scattering.Products.MarkLineRotation
import QG.Boson.Covariance

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering.FittedEinsteinShearRotation

set_option autoImplicit false
set_option maxHeartbeats 500000

/-- A rest-preserving Lorentz transformation intertwines the physical cut
Weyl operators, including their Wick multiplier. -/
theorem flight_boost_weyl {c : Constants} {H : Hilbert} (A : Shear c)
    (S : Sectors H) (B : WhiteBasis) (R : Lorentz) (hR : R.L (1,0) = (1,0))
    {f : Amp} (hf : Amplitude f) (v : H.E) :
    S.boost R (A.W S B f v) = A.W S B (transformAmp R f) (S.boost R v) := by
  have hAdd (a b : Amp) : transformAmp R (a + b) = transformAmp R a + transformAmp R b := by
    funext k j
    rcases j with ⟨i, j⟩ | ⟨⟩ <;>
      simp only [transformAmp, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hD {a : Amp} (ha : Amplitude a) (w : H.E) :
      S.boost R (S.displacement a w) = S.displacement (transformAmp R a) (S.boost R w) := by
    have he : (S.displacement a).trans (S.boost R) =
        (S.boost R).trans (S.displacement (transformAmp R a)) := by
      apply unitaryOnTotal S.total
      rintro ⟨b, hb⟩
      change S.boost R (S.displacement a (S.expVec b)) =
        S.displacement (transformAmp R a) (S.boost R (S.expVec b))
      rw [S.ordinary ha hb, map_smul, S.helicity R _ (amplitude_add ha hb),
        S.helicity R b hb, S.ordinary (transform_valid R ha) (transform_valid R hb), hAdd]
      simp only [shiftCoeff, transform_pair R ha ha, transform_pair R ha hb]
    exact DFunLike.congr_fun he w
  have hVac : S.boost R S.vac = S.vac := by
    have hZero : transformAmp R 0 = 0 := by
      apply add_left_cancel (a := transformAmp R 0)
      simpa only [add_zero] using (hAdd 0 0).symm
    rw [Sectors.vac, S.helicity R 0 zero_amplitude, hZero]
  let I : realFrameSpace →ₗᵢ[ℝ] realFrameSpace :=
    { toFun := rotationFrame R hR
      map_add' := by
        intro a b
        apply ext_inner_left ℝ
        intro w
        obtain ⟨u, rfl⟩ := rotationFrame_onto R hR w
        simp only [inner_add_right, rotationFrame_inner]
      map_smul' := by
        intro r a
        apply ext_inner_left ℝ
        intro w
        obtain ⟨u, rfl⟩ := rotationFrame_onto R hR w
        calc
          _ = ⟪u, r • a⟫_ℝ := rotationFrame_inner R hR u _
          _ = r * ⟪u, a⟫_ℝ := real_inner_smul_right u a r
          _ = r * ⟪rotationFrame R hR u, rotationFrame R hR a⟫_ℝ :=
            congrArg (r * ·) (rotationFrame_inner R hR u a).symm
          _ = _ := (real_inner_smul_right (rotationFrame R hR u) (rotationFrame R hR a) r).symm
      norm_map' := by
        intro a
        change ‖rotationFrame R hR a‖ = ‖a‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        simpa only [real_inner_self_eq_norm_sq] using rotationFrame_inner R hR a a }
  let O := LinearIsometryEquiv.ofSurjective I (rotationFrame_onto R hR)
  have hO (u : realFrameSpace) : O u = rotationFrame R hR u := rfl
  have hM (u : realFrameSpace) (w : H.E) :
      S.boost R (S.M u w) = S.M (O u) (S.boost R w) := by
    rw [Sectors.M, Sectors.M, hD (config_valid u), hO,
      S.displacement_congr (transform_valid R (config_valid u)) (config_valid _)
        (rotationFrame_configuration R hR u).symm]
  have hInvariant : A.Invariant O := by
    intro d u
    exact Scattering.cut_quadratic_rotation A R hR d u
  rw [A.W_apply, A.W_apply, hD hf, shift_rotation R hR hf, ← hO (shift f)]
  exact congrArg (S.displacement _) ((A.form (shift f)).action_unitary S B B _
    O (S.boost R) hVac hM (A.fourier_invariant hInvariant (shift f)) _ v)

end QG.Scalar.Fields
