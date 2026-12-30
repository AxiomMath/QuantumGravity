import QG.Scalar.Measurements.NullFaces.Flux.SeedFluxOddDerivative
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialBound
import QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

/-! The odd curl reduction preserves the integrated skew on the physical cone. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Scalar.Barriers (modes)
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private stationFlux_radial_modes_bound from QG.Scalar.Measurements.NullFaces.Flux.StationFluxRadialBound
open private faceAffine_image from QG.Scalar.Measurements.NullFaces.Flux.FaceAffine

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param} {positive : Bool}

private theorem stationFluxOdd_data
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false → ∀ {ξ : Four → Four},
      let v := movePoints D.g D.field (A-R) ξ
      polarGauge D.q D.patch ξ v → Bondi D v.1 →
      ∀ {F : Profile}, NullData D modes positive (A-R) F → energyDomain positive D.B F →
      ∀ (j : ModeIndex), j.type = .odd →
        let S := stationFluxMode D v j
        let T (r : ℝ) := Real.sqrt c.hbar * F j (D.affine r)
        (∀ r ∈ Ioo 0 D.rim, DifferentiableAt ℝ S r ∧ DifferentiableAt ℝ T r ∧
            r * deriv T r + T r = r * deriv S r - S r) ∧
        (∃ C : ℝ, ∀ r ∈ Ioc 0 D.rim, ‖S r‖ ≤ C) ∧
        ContinuousOn T (Icc 0 D.rim) ∧ T 0 = 0 ∧ T D.rim = 0 := by
  intro D J R A hR hA ξ v hG hB F hF hE j hj S T
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro r hr
    let f (s : ℝ) := Real.sqrt c.hbar * oddProfile D modes (A-R).1 j s
    have he : T =ᶠ[𝓝 r] f := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact congrArg (Real.sqrt c.hbar * ·) (hF.1 j hj s (Ioo_subset_Ioc_self hs))
    obtain ⟨hS,hf,h⟩ := P.signedGreen_oddFluxDerivative hχ hz hR hA hG hB j hj r hr
    refine ⟨hS,hf.congr_of_eventuallyEq he,?_⟩
    rwa [he.eq_of_nhds, he.deriv_eq]
  · obtain ⟨C,_,h⟩ := (stationFlux_radial_modes_bound P hχ hz hR hA hG hB).2
    refine ⟨Real.sqrt C, fun r hr => ?_⟩
    have hsq : (S r)^2 ≤ C := by simpa only [Finset.sum_singleton] using (h {j} r hr).1
    simpa only [Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using Real.sqrt_le_sqrt hsq
  · refine continuousOn_const.mul ((hE.2.1 j).continuousOn.comp D.affineClock.1 ?_)
    rw [uIcc_of_le (show 0 < D.B from D.regular.2.2.2.2.2.2.1).le, ← faceAffine_image D]
    exact mapsTo_image _ _
  · simp only [T,D.ends.1,(hE.1.1 j).2 0 (fun h => lt_irrefl _ h.1),mul_zero]
  · simp only [T,D.ends.2.1,(hE.1.1 j).2 D.B (fun h => lt_irrefl _ h.2),mul_zero]

private theorem stationFluxOdd_cross {R : ℝ} {S T : ℝ → ℝ}
    (hS : ∃ C : ℝ, ∀ r ∈ Ioc 0 R, ‖S r‖ ≤ C) (hT : ContinuousOn T (Icc 0 R))
    {a : ℝ} (ha : a ∈ Icc 0 R) (hTa : T a = 0) {l : Filter ℝ}
    (hl : l ≤ 𝓝 a) (hi : ∀ᶠ r in l, r ∈ Ioo 0 R) :
    Tendsto (fun r => S r * T r) l (𝓝 0) := by
  obtain ⟨C,hC⟩ := hS
  apply isBoundedUnder_le_mul_tendsto_zero
  · exact ⟨C,eventually_map.mpr (hi.mono fun r hr => hC r (Ioo_subset_Ioc_self hr))⟩
  · rw [← hTa]
    exact (hT a ha).tendsto.mono_left (le_inf hl (le_principal_iff.mpr
      (hi.mono fun _ hr => Ioo_subset_Icc_self hr)))

/-- The two odd boundary products vanish at both ends, with no pointwise
assumption about the raw shear at the tip. -/
theorem SeedDiamondRawInputs.signedGreen_stationFluxOdd_integral
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {Ju Ru Au Jv Rv Av : Source},
      Green c D.g D.field D.slab Ju Ru true → Green c D.g D.field D.slab Ju Au false →
      Green c D.g D.field D.slab Jv Rv true → Green c D.g D.field D.slab Jv Av false →
      ∀ {ξ η : Four → Four},
        let u := movePoints D.g D.field (Au-Ru) ξ
        let v := movePoints D.g D.field (Av-Rv) η
        polarGauge D.q D.patch ξ u → polarGauge D.q D.patch η v →
        Bondi D u.1 → Bondi D v.1 → ∀ {F G : Profile},
        NullData D modes positive (Au-Ru) F → energyDomain positive D.B F →
        NullData D modes positive (Av-Rv) G → energyDomain positive D.B G →
        ∀ (j : ModeIndex), j.type = .odd →
          let S := stationFluxMode D u j
          let U := stationFluxMode D v j
          let T (r : ℝ) := Real.sqrt c.hbar * F j (D.affine r)
          let V (r : ℝ) := Real.sqrt c.hbar * G j (D.affine r)
          let raw (r : ℝ) := S r * deriv U r - deriv S r * U r
          let reduced (r : ℝ) := T r * deriv V r - deriv T r * V r
          IntegrableOn raw (Ioc 0 D.rim) → IntegrableOn reduced (Ioc 0 D.rim) →
            (∫ r in Ioc 0 D.rim, raw r) = ∫ r in Ioc 0 D.rim, reduced r := by
  intro D Ju Ru Au Jv Rv Av hRu hAu hRv hAv ξ η u v hξ hη hu hv F G hF hE hG hE'
    j hj S U T V raw reduced hr hs
  obtain ⟨h₁,hS,hT,hT₀,hTR⟩ := stationFluxOdd_data P hχ hz hRu hAu hξ hu hF hE j hj
  obtain ⟨h₂,hU,hV,hV₀,hVR⟩ := stationFluxOdd_data P hχ hz hRv hAv hη hv hG hE' j hj
  let f (r : ℝ) := S r * V r - U r * T r
  have hd (r : ℝ) (h : r ∈ Ioo 0 D.rim) : HasDerivAt f (raw r - reduced r) r := by
    obtain ⟨s,t,hst⟩ := h₁ r h
    obtain ⟨u',v',huv⟩ := h₂ r h
    apply ((s.hasDerivAt.fun_mul v'.hasDerivAt).sub (u'.hasDerivAt.fun_mul t.hasDerivAt)).congr_deriv
    change deriv S r * V r + S r * deriv V r - (deriv U r * T r + U r * deriv T r) =
      S r * deriv U r - deriv S r * U r - (T r * deriv V r - deriv T r * V r)
    change r * deriv T r + T r = r * deriv S r - S r at hst
    change r * deriv V r + V r = r * deriv U r - U r at huv
    apply mul_left_cancel₀ h.1.ne'
    linear_combination -(V r + U r) * hst + (S r + T r) * huv
  have hlim {a : ℝ} (ha : a ∈ Icc 0 D.rim) (hta : T a = 0) (hva : V a = 0)
      {l : Filter ℝ} (hl : l ≤ 𝓝 a) (hi : ∀ᶠ r in l, r ∈ Ioo 0 D.rim) :
      Tendsto f l (𝓝 0) := by
    simpa only [sub_zero] using (stationFluxOdd_cross hS hV ha hva hl hi).sub
      (stationFluxOdd_cross hU hT ha hta hl hi)
  have hraw := (intervalIntegrable_iff_integrableOn_Ioc_of_le P.rim_pos.le).2 hr
  have hred := (intervalIntegrable_iff_integrableOn_Ioc_of_le P.rim_pos.le).2 hs
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto P.rim_pos hd
    (hraw.sub hred)
    (hlim ⟨le_rfl,P.rim_pos.le⟩ hT₀ hV₀ nhdsWithin_le_nhds (Ioo_mem_nhdsGT P.rim_pos))
    (hlim ⟨P.rim_pos.le,le_rfl⟩ hTR hVR nhdsWithin_le_nhds (Ioo_mem_nhdsLT P.rim_pos))
  rw [intervalIntegral.integral_sub hraw hred,
    intervalIntegral.integral_of_le P.rim_pos.le, intervalIntegral.integral_of_le P.rim_pos.le,
    sub_zero,sub_eq_zero] at hFTC
  exact hFTC

end QG.Scalar.Laboratory
