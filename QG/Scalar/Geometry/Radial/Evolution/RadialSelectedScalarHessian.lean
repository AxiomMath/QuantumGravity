import QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

/-! The scalar Dirichlet estimate on the actual selected tangent once
the differentiated conformal and lapse Laplacians are priced. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private radial_word_partialD from QG.Scalar.Geometry.Radial.Evolution.RadialFlatJetPrice

set_option backward.isDefEq.respectTransparency false

/-- On the actual selected ray the scalar auxiliary Hessians have
order-six spatial Lebesgue L² bounds given order-six bounds for their
flat Laplacians. Both scalar coordinates use the same compact-date
constant and the same selected auxiliary representative. -/
theorem continuation_selected_scalar_hessian_orderSix_of_source
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K) {B C : ℝ}
    (hB : 0 ≤ B) :
    ∃ G ≥ (0 : ℝ), ∀ t ∈ K, ∀ w : Amp, SmoothEnergy w →
      ∀ v : AuxiliarySlot → ScalarCompletion 6, ‖v‖ ≤ C * xNorm 6 w →
      (∀ q x, HasDerivAt (fun s : ℝ => auxiliarySlot (A.solve t (A.y t+s • w)) q x)
        (auxiliarySlot (nativeAuxiliaryIncrement v) q x) 0) →
      (∀ b : Bool, RadialRateJets (B * xNorm 6 w)
        (grad2 (auxiliarySlot (nativeAuxiliaryIncrement v) (b, none)))) →
      ∀ (b : Bool) (i j : Axis),
        RadialRateJets (G * xNorm 6 w)
          (partialD (partialD (auxiliarySlot (nativeAuxiliaryIncrement v) (b, none)) j) i) := by
  obtain ⟨D, hD, hGrad⟩ := continuation_selected_tangent_gradient_jets A hK
  refine ⟨D+B, add_nonneg hD hB, fun t ht w hw v hv hV hSrc b i j => ?_⟩
  let N := xNorm 6 w
  have hN : 0 ≤ N := xNorm_nonneg _ _
  let f := auxiliarySlot (nativeAuxiliaryIncrement v) (b, none)
  have hf : ∀ n : ℕ, ContDiff ℝ n f :=
    continuation_selected_tangent_smooth A t w hw v hV (b, none)
  have hv₀ (h : N = 0) : v = 0 := by
    rw [show xNorm 6 w = 0 from h, mul_zero] at hv
    exact norm_le_zero_iff.mp hv
  have hlow (l : List Axis) (hl : 0 < l.length) (hl' : l.length ≤ 7) :
      MemLp (spatialDerivative f l) 2 volume ∧
        lpNorm (spatialDerivative f l) 2 volume ≤ D * N :=
    hGrad t ht w hw v hv₀ hV (b, none) l hl hl'
  refine ⟨fun n => partialD_smooth (m := n) (partialD_smooth (m := n+1) (hf (n+2)) j) i,
    fun l hl => ?_⟩
  by_cases h5 : l.length ≤ 5
  · have hlen : (l ++ [i,j]).length ≤ 7 := by simp; omega
    obtain ⟨hm, hb⟩ := hlow (l ++ [i,j]) (by simp) hlen
    have he := hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hN)
    exact ⟨by simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using hm,
      by simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil] using he⟩
  have h6 : l.length = 6 := by omega
  have ht := radial_scalar_top_word_price 6 f hf (fun h => by omega)
    (fun a ha ha' => (hlow a ha ha').1) (fun a ha => ((hSrc b).bound a ha.le).1) i j l h6
  rw [radial_word_partialD (fun n => partialD_smooth (hf (n+1)) j), radial_word_partialD hf]
  change MemLp (spatialDerivative f (i :: j :: l)) 2 volume ∧
    lpNorm (spatialDerivative f (i :: j :: l)) 2 volume ≤ (D+B)*N
  exact ⟨ht.1, ht.2.trans (((hSrc b).bound l hl).2.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) hN))⟩

end QG.Scalar.Geometry.Dirichlet
