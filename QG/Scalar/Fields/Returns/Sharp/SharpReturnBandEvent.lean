import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCommutant
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandCount

/-! A band event commutes with the exterior Weyl group. A conjugate band
event under a local kick therefore has its vacuum continuity modulus on
every exterior incident row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {H : Hilbert}

theorem sharpReturn_bandEvent_commutes (S : Sectors H) {V : Set Space3}
    (hV : MeasurableSet V) {E : Set ℝ} (hE : MeasurableSet E)
    {g : Amp} (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) (v : H.E) :
    ((sharpBandCount V hV).spectral S).P E (S.displacement g v) =
      S.displacement g (((sharpBandCount V hV).spectral S).P E v) := by
  let A := (sharpBandCount V hV).spectral S
  let U := S.displacement g
  let P := A.P E
  let m (k : Space3) : ℝ := if k ∈ V then 1 else 0
  have hm : Measurable m := measurable_const.indicator hV
  have hzero : ∀ᵐ k ∂volume, m k ≠ 0 → g k = 0 := hgV.mono fun k hk h => by
    by_cases hkV : k ∈ V
    · exact hk hkV
    · exact (h (by simp [m,hkV])).elim
  have hlaw (w : H.E) : A.law (U w) = A.law w :=
    sharpAdditiveObservable_displacement_law S hm hg hzero w
  have hD (w : H.E) : ⟪w,carry U.symm P w⟫_ℂ = ⟪w,P w⟫_ℂ := by
    rw [carryInner, LinearIsometryEquiv.symm_symm]
    change ⟪U w,A.P E (U w)⟫_ℂ = ⟪w,A.P E w⟫_ℂ
    simp only [← boundedInd A hE, boundedDiag _ (indBB hE), hlaw]
  have hEq : carry U.symm P = P := by
    ext x
    apply (ext_iff_inner_left ℂ).mpr
    intro y
    have hD' (w : H.E) : ⟪carry U.symm P w,w⟫_ℂ = ⟪P w,w⟫_ℂ := by
      rw [← inner_conj_symm (carry U.symm P w), ← inner_conj_symm (P w), hD]
    have he : ⟪carry U.symm P x,y⟫_ℂ = ⟪P x,y⟫_ℂ := by
      change ⟪(carry U.symm P).toLinearMap x,y⟫_ℂ = ⟪P.toLinearMap x,y⟫_ℂ
      rw [inner_map_polarization' (carry U.symm P).toLinearMap x y,
        inner_map_polarization' P.toLinearMap x y]
      simp only [ContinuousLinearMap.coe_coe,hD']
    rw [← inner_conj_symm y, he,inner_conj_symm]
  change P (U v) = U (P v)
  apply U.symm.injective
  rw [U.symm_apply_apply]
  have hh := DFunLike.congr_fun hEq v
  rwa [carryApply, LinearIsometryEquiv.symm_symm] at hh

/-- The conjugate of a band count event under a family of local unitaries
has the same norm difference on every exterior input as on the vacuum. -/
theorem sharpReturn_localBandBra_dist (S : Sectors H) {V : Set Space3} (hV : MeasurableSet V)
    {E : Set ℝ} (hE : MeasurableSet E) (U W : Unitary H H)
    (hU : ∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
      ∀ v, U (S.displacement g v) = S.displacement g (U v))
    (hW : ∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
      ∀ v, W (S.displacement g v) = S.displacement g (W v))
    {v : H.E} (hvN : ‖v‖ = 1) (hv : v ∈ sharpOffBand S V) :
    let P := ((sharpBandCount V hV).spectral S).P E
    dist (U.symm (P (U v))) (W.symm (P (W v))) =
      dist (U.symm (P (U S.vac))) (W.symm (P (W S.vac))) := by
  intro P
  let T := carry U.symm P - carry W.symm P
  have hP : IsSelfAdjoint P := ((sharpBandCount V hV).spectral S).symm E hE
  have hself : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    simp only [T, map_sub, ← carryAdj, hP.adjoint_eq]
  have hcarry (Z : Unitary H H)
      (hZ : ∀ g : Amp, Amplitude g → (∀ᵐ k ∂volume, k ∈ V → g k = 0) →
        ∀ w, Z (S.displacement g w) = S.displacement g (Z w))
      (g : Amp) (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0) (w : H.E) :
      carry Z.symm P (S.displacement g w) = S.displacement g (carry Z.symm P w) := by
    have hs (u : H.E) : Z.symm (S.displacement g u) = S.displacement g (Z.symm u) := by
      apply Z.injective
      rw [Z.apply_symm_apply,hZ g hg hgV,Z.apply_symm_apply]
    simp only [carryApply, LinearIsometryEquiv.symm_symm, hZ g hg hgV,
      sharpReturn_bandEvent_commutes S hV hE hg hgV, hs, P]
  have hc (g : Amp) (hg : Amplitude g) (hgV : ∀ᵐ k ∂volume, k ∈ V → g k = 0)
      (w : H.E) : T (S.displacement g w) = S.displacement g (T w) := by
    simp only [T,sub_apply,hcarry U hU g hg hgV,hcarry W hW g hg hgV,map_sub]
  have he := sharpReturn_offBand_commutant_norm S T hself hc hvN hv
  simpa only [T, sub_apply, carryApply, LinearIsometryEquiv.symm_symm,
    dist_eq_norm] using he

end QG.Scalar.Fields
