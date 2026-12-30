import QG.Scalar.Fields.Reconstruction.WavePointwiseJets

/-! Pointwise form of the uncut Lebesgue L² time evolution. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology LineDeriv SchwartzMap ContDiff

namespace QG.Scalar.Fields
open ScalarModel
namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

/-- The principal and zeroth-order terms in pointwise coordinates, plus
the supplied value of the forcing. -/
def pointRhs (s : WaveSmoothSystem ι) (f : ι → ℝ × Space3 → ℂ)
    (v : List Axis → ι → ℝ × Space3 → ℂ) (i : ι) (p : ℝ × Space3) : ℂ :=
  (∑ k : Axis, ∑ j, (s.principal k i j).point [] p.1 p.2 * v [k] j p) +
    (∑ j, (s.lower i j).point [] p.1 p.2 * v [] j p) + f i p

private theorem ae_finsetSum {σ : Type*} [Fintype σ] (I : Finset σ) (a : σ → WaveFourierL2)
    (b : σ → Space3 → ℂ) (h : ∀ i, ⇑(a i) =ᵐ[volume] b i) :
    ⇑(∑ i ∈ I, a i) =ᵐ[volume] fun x => ∑ i ∈ I, b i x := by
  filter_upwards [Lp.coeFn_fun_finsetSum I a, ae_all_iff.mpr h] with x hx h'
  simpa only [h'] using hx

private theorem pointRhs_ae (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    (f : ι → ℝ × Space3 → ℂ) (v : List Axis → ι → ℝ × Space3 → ℂ)
    (V : List Axis → ℝ → ι → WaveFourierL2) (t : ℝ)
    (hv : ∀ w i, ⇑(V w t i) =ᵐ[volume] fun x => v w i (t,x))
    (hf : ∀ i, ⇑(data.forcing [] t i) =ᵐ[volume] fun x => f i (t,x)) (i : ι) :
    ⇑((waveSpatialCore (s.A [] t) (s.B [] t) (V [] t) (fun k => V [k] t) + data.forcing [] t) i)
      =ᵐ[volume] fun x => s.pointRhs f v i (t,x) := by
  let A (k : Axis) (j : ι) := waveCoefficientMul (s.A [] t k i j) (V [k] t j)
  let B (j : ι) := waveCoefficientMul (s.B [] t i j) (V [] t j)
  let a (k : Axis) (j : ι) (x : Space3) :=
    ((s.principal k i j).point [] t x : ℂ) * v [k] j (t,x)
  let b (j : ι) (x : Space3) := ((s.lower i j).point [] t x : ℂ) * v [] j (t,x)
  have ha (k : Axis) (j : ι) : ⇑(A k j) =ᵐ[volume] a k j := by
    filter_upwards [waveCoefficientMul_ae (s.A [] t k i j) (V [k] t j),
      (s.principal k i j).repr [] t, hv [k] j] with x hx h₁ h₂
    change (s.A [] t k i j) x = _ at h₁
    exact hx.trans (congrArg₂ (· * ·) h₁ h₂)
  have hb (j : ι) : ⇑(B j) =ᵐ[volume] b j := by
    filter_upwards [waveCoefficientMul_ae (s.B [] t i j) (V [] t j),
      (s.lower i j).repr [] t, hv [] j] with x hx h₁ h₂
    change (s.B [] t i j) x = _ at h₁
    exact hx.trans (congrArg₂ (· * ·) h₁ h₂)
  change ⇑((∑ k, ∑ j, A k j) + (∑ j, B j) + data.forcing [] t i)
    =ᵐ[volume] fun x => s.pointRhs f v i (t,x)
  filter_upwards [Lp.coeFn_add ((∑ k, ∑ j, A k j) + ∑ j, B j) (data.forcing [] t i),
    Lp.coeFn_add (∑ k, ∑ j, A k j) (∑ j, B j),
    ae_finsetSum Finset.univ (fun k => ∑ j, A k j) (fun k x => ∑ j, a k j x)
      (fun k => ae_finsetSum Finset.univ (A k) (a k) (ha k)),
    ae_finsetSum Finset.univ B b hb, hf i] with x h₁ h₂ h₃ h₄ h₅
  simpa only [pointRhs, Pi.add_apply, h₂, h₃, h₄, h₅] using h₁

/-- Strong spatial Lebesgue L² evolution gives classical pointwise
solutions of the symmetric system on the same strip. Every spatial
derivative has a jointly C¹ representative on its interior. -/
theorem exists_pointwiseJetEvolution (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    {a b : ℝ} (hab : a ≤ b) (g : ι → Space3 → ℂ) (f : ι → ℝ × Space3 → ℂ)
    (hg : ∀ i, Continuous (g i))
    (hgrepr : ∀ i, ⇑(data.initial [] i) =ᵐ[volume] g i)
    (hfrepr : ∀ t ∈ Icc a b, ∀ i, ⇑(data.forcing [] t i) =ᵐ[volume] fun x => f i (t,x))
    (hf : ∀ t ∈ Icc a b, ∀ i, Continuous fun x => f i (t,x)) :
    ∃ v r : List Axis → ι → ℝ × Space3 → ℂ,
      (∀ i x, v [] i (a,x) = g i x) ∧
      (∀ w i, ContinuousOn (v w i) (Icc a b ×ˢ univ)) ∧
      (∀ w i, ContDiffOn ℝ 1 (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ w i, ContDiff ℝ ∞ (fun x => v w i (t,x))) ∧
      (∀ t ∈ Icc a b, ∀ w i j x,
        fderiv ℝ (fun y => v w i (t,y)) x (axis j) = v (w ++ [j]) i (t,x)) ∧
      (∀ t ∈ Icc a b, ∀ w i, ContDiff ℝ ∞ (fun x => r w i (t,x))) ∧
      (∀ t ∈ Icc a b, ∀ w i j x,
        fderiv ℝ (fun y => r w i (t,y)) x (axis j) = r (w ++ [j]) i (t,x)) ∧
      (∀ t ∈ Ioo a b, ∀ w i x, HasDerivAt (fun τ => v w i (τ,x)) (r w i (t,x)) t) ∧
      (∀ t ∈ Icc a b, ∀ i x, r [] i (t,x) = s.pointRhs f v i (t,x)) ∧
      (∀ d ≤ b, (∀ i x, g i x = 0) → (∀ t ∈ Icc a d, ∀ i x, f i (t,x) = 0) →
        ∀ t ∈ Icc a d, ∀ w i x, v w i (t,x) = 0) := by
  obtain ⟨U,hU⟩ := s.exists_cutEvolution data hab
  obtain ⟨V,R,h₀,hVc,hRc,hVs,hRs,hD,hEq,hVZ⟩ := hU.timeSpatialJets_withZero hab
  let V' (i : ι) (w : List Axis) (t : ℝ) := V w t i
  let R' (i : ι) (w : List Axis) (t : ℝ) := R w t i
  let v (w : List Axis) (i : ι) := wavePointJet (V' i) w
  let r (w : List Axis) (i : ι) := wavePointJet (R' i) w
  have hv (i : ι) (w : List Axis) : ContinuousOn (V' i w) (Icc a b) :=
    (continuous_apply i).comp_continuousOn (hVc w)
  have hr (i : ι) (w : List Axis) : ContinuousOn (R' i w) (Icc a b) :=
    (continuous_apply i).comp_continuousOn (hRc w)
  have hd (i : ι) (t : ℝ) (ht : t ∈ Ioo a b) (w : List Axis) :
      HasDerivAt (V' i w) (R' i w t) t := by
    let P : (ι → WaveFourierL2) →L[ℝ] WaveFourierL2 := ContinuousLinearMap.proj i
    exact P.hasFDerivAt.comp_hasDerivAt t (hD t ht w)
  have hvA (t : ℝ) (ht : t ∈ Icc a b) (w : List Axis) (i : ι) :
      (fun x => v w i (t,x)) =ᵐ[volume] ⇑(V w t i) :=
    waveSmoothRepresentative_ae (fun z => V z t i) (fun z j => hVs t ht z j i) w
  have hvS (t : ℝ) (ht : t ∈ Icc a b) (w : List Axis) (i : ι) :
      ContDiff ℝ ∞ (fun x => v w i (t,x)) :=
    waveSmoothRepresentative_smooth (fun z => V z t i) (fun z j => hVs t ht z j i) w
  refine ⟨v,r,?_,?_,?_,hvS,?_,?_,?_,?_,?_,?_⟩
  · intro i x
    have ha := left_mem_Icc.mpr hab
    have he := hvA a ha [] i
    rw [h₀] at he
    exact congrFun (Measure.eq_of_ae_eq (he.trans (hgrepr i)) (hvS a ha [] i).continuous (hg i)) x
  · exact fun w i => wavePointJet_continuousOn (V' i) (hv i) (fun t ht z j => hVs t ht z j i) w
  · exact fun w i => wavePointJet_contDiffOn_one isOpen_Ioo (V' i) (R' i)
      (fun z => (hv i z).mono Ioo_subset_Icc_self) (fun z => (hr i z).mono Ioo_subset_Icc_self)
      (fun t ht z j => hVs t (Ioo_subset_Icc_self ht) z j i)
      (fun t ht z j => hRs t (Ioo_subset_Icc_self ht) z j i) (hd i) w
  · exact fun t ht w i j x => waveSmoothRepresentative_partial (fun z => V z t i)
      (fun z k => hVs t ht z k i) w j x
  · exact fun t ht w i => waveSmoothRepresentative_smooth (fun z => R z t i)
      (fun z j => hRs t ht z j i) w
  · exact fun t ht w i j x => waveSmoothRepresentative_partial (fun z => R z t i)
      (fun z k => hRs t ht z k i) w j x
  · exact fun t ht w i x => wavePointJet_hasDerivAt isOpen_Ioo (V' i) (R' i)
      (fun r hr z j => hVs r (Ioo_subset_Icc_self hr) z j i)
      (fun r hr z j => hRs r (Ioo_subset_Icc_self hr) z j i) (hd i) w t ht x
  · intro t ht' i x
    have he : (fun x => wavePointJet (R' i) [] (t,x)) =ᵐ[volume] s.pointRhs f v i ∘ (t,·) := by
      apply (waveSmoothRepresentative_ae (fun z => R z t i) (fun z j => hRs t ht' z j i) []).trans
      rw [hEq t ht']
      exact s.pointRhs_ae data f v V t (fun w i => (hvA t ht' w i).symm) (hfrepr t ht') i
    have hcont : Continuous (s.pointRhs f v i ∘ (t,·)) := by
      change Continuous (fun x => (∑ k : Axis, ∑ j, ((s.principal k i j).point [] t x : ℂ) *
        v [k] j (t,x)) + (∑ j, ((s.lower i j).point [] t x : ℂ) * v [] j (t,x)) + f i (t,x))
      refine ((continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun j _ => ?_).add
        (continuous_finsetSum _ fun j _ => ?_)).add (hf t ht' i)
      · exact (Complex.continuous_ofReal.comp ((s.principal k i j).smooth [] t).continuous).mul
          (hvS t ht' [k] j).continuous
      · exact (Complex.continuous_ofReal.comp ((s.lower i j).smooth [] t).continuous).mul
          (hvS t ht' [] j).continuous
    exact congrFun (Measure.eq_of_ae_eq he
      (waveSmoothRepresentative_smooth (fun z => R z t i) (fun z j => hRs t ht' z j i) []).continuous hcont) x

  · intro d hdb hg₀ hf₀ t ht w i x
    have hi : data.initial [] = 0 := by
      funext j
      apply Lp.ext
      have hz : ⇑(data.initial [] j) =ᵐ[volume] (0 : Space3 → ℂ) :=
        (hgrepr j).trans (Eventually.of_forall (hg₀ j))
      exact hz.trans (Lp.coeFn_zero ℂ 2 volume).symm
    have hF (r : ℝ) (hr : r ∈ Icc a d) : data.forcing [] r = 0 := by
      funext j
      apply Lp.ext
      have hz : ⇑(data.forcing [] r j) =ᵐ[volume] (0 : Space3 → ℂ) :=
        (hfrepr r ⟨hr.1, hr.2.trans hdb⟩ j).trans (Eventually.of_forall (hf₀ r hr j))
      exact hz.trans (Lp.coeFn_zero ℂ 2 volume).symm
    have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.trans hdb⟩
    have he := hvA t ht' w i
    rw [hVZ d hdb hi hF w t ht] at he
    exact congrFun (Measure.eq_of_ae_eq (he.trans (Lp.coeFn_zero _ _ _))
      (hvS t ht' w i).continuous continuous_zero) x

/-- Strong spatial Lebesgue L² evolution gives classical pointwise
solutions of the symmetric system on the same strip. Every spatial
derivative has a jointly C¹ representative on its interior. -/
theorem exists_pointwiseEvolution (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    {a b : ℝ} (hab : a ≤ b) (g : ι → Space3 → ℂ) (f : ι → ℝ × Space3 → ℂ)
    (hg : ∀ i, Continuous (g i))
    (hgrepr : ∀ i, ⇑(data.initial [] i) =ᵐ[volume] g i)
    (hfrepr : ∀ t ∈ Icc a b, ∀ i, ⇑(data.forcing [] t i) =ᵐ[volume] fun x => f i (t,x))
    (hf : ∀ t ∈ Icc a b, ∀ i, Continuous fun x => f i (t,x)) :
    ∃ v : List Axis → ι → ℝ × Space3 → ℂ,
      (∀ i x, v [] i (a,x) = g i x) ∧
      (∀ w i, ContinuousOn (v w i) (Icc a b ×ˢ univ)) ∧
      (∀ w i, ContDiffOn ℝ 1 (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ w i, ContDiff ℝ ∞ (fun x => v w i (t,x))) ∧
      (∀ t ∈ Icc a b, ∀ w i j x,
        fderiv ℝ (fun y => v w i (t,y)) x (axis j) = v (w ++ [j]) i (t,x)) ∧
      ∀ t ∈ Ioo a b, ∀ i x, HasDerivAt (fun r => v [] i (r,x)) (s.pointRhs f v i (t,x)) t := by
  obtain ⟨v,r,h₀,hc,hc₁,hs,hx,_,_,ht,he,_⟩ := s.exists_pointwiseJetEvolution data hab g f
    hg hgrepr hfrepr hf
  refine ⟨v,h₀,hc,hc₁,hs,hx,fun t hti i x => ?_⟩
  exact (ht t hti [] i x).congr_deriv (he t (Ioo_subset_Icc_self hti) i x)

end WaveSmoothSystem
end QG.Scalar.Fields
