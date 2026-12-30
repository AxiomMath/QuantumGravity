import QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition

/-! Full-space norms for products of time-continuous physical words. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

open private boundedFieldToLpTop from QG.Scalar.Geometry.MassVariation.MassRayStrongValueComposition

set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

/-- An actual physical family has an Lᵖ representative near a date
that is norm continuous at that date. -/
def ContinuousLpRepresentativeAt (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ℝ → Function3) (t : ℝ) : Prop :=
  ∃ F : ℝ → SpatialLp p, ContinuousAt F t ∧ ∀ᶠ s in 𝓝 t, ⇑(F s) =ᵐ[volume] f s

namespace ContinuousLpRepresentativeAt

variable {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] {t : ℝ}
  {f g : ℝ → Function3}

theorem congr (hf : ContinuousLpRepresentativeAt p f t) (h : f =ᶠ[𝓝 t] g) :
    ContinuousLpRepresentativeAt p g t := by
  obtain ⟨F,hF,hRep⟩ := hf
  exact ⟨F,hF,by filter_upwards [hRep,h] with s hs he; rwa [← he]⟩

theorem add (hf : ContinuousLpRepresentativeAt p f t) (hg : ContinuousLpRepresentativeAt p g t) :
    ContinuousLpRepresentativeAt p (fun s x => f s x + g s x) t := by
  obtain ⟨F,hF,hRepF⟩ := hf
  obtain ⟨G,hG,hRepG⟩ := hg
  refine ⟨fun s => F s + G s,hF.add hG,?_⟩
  filter_upwards [hRepF,hRepG] with s hf hg
  exact (Lp.coeFn_add (F s) (G s)).trans (hf.add hg)

theorem const_smul (hf : ContinuousLpRepresentativeAt p f t) (c : ℝ) :
    ContinuousLpRepresentativeAt p (fun s x => c * f s x) t := by
  obtain ⟨F,hF,hRep⟩ := hf
  refine ⟨fun s => c • F s, hF.const_smul c, hRep.mono fun s hs => ?_⟩
  exact (Lp.coeFn_smul c (F s)).trans (hs.const_smul c)

theorem sum {ι : Type*} [Fintype ι] {f : ι → ℝ → Function3}
    (h : ∀ i, ContinuousLpRepresentativeAt p (f i) t) :
    ContinuousLpRepresentativeAt p (fun s x => ∑ i, f i s x) t := by
  classical
  choose F hF hRep using h
  refine ⟨fun s => ∑ i, F i s, tendsto_finsetSum _ (fun i _ => hF i), ?_⟩
  filter_upwards [eventually_all.mpr hRep] with s hs
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => F i s),ae_all_iff.mpr hs] with x hSum hx
  rw [hSum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hx i

theorem mul [ENNReal.HolderTriple p q r] (hf : ContinuousLpRepresentativeAt p f t)
    (hg : ContinuousLpRepresentativeAt q g t) :
    ContinuousLpRepresentativeAt r (fun s x => f s x * g s x) t := by
  obtain ⟨F,hF,hRepF⟩ := hf
  obtain ⟨G,hG,hRepG⟩ := hg
  let B := ContinuousLinearMap.mul ℝ ℝ
  let L := B.holderL (volume : Measure Space3) p q r
  refine ⟨fun s => L (F s) (G s), (L.continuous.continuousAt.comp hF).clm_apply hG, ?_⟩
  filter_upwards [hRepF,hRepG] with s hf hg
  filter_upwards [B.coeFn_holder (r := r) (F s) (G s),hf,hg] with x hB hx hy
  simp only [L,ContinuousLinearMap.holderL_apply_apply,hB,hx,hy,B,ContinuousLinearMap.mul_apply']

theorem of_bounded {F : ℝ → BoundedField} (hF : ContinuousAt F t)
    (hRep : ∀ᶠ s in 𝓝 t, ⇑(F s) = f s) :
    ContinuousLpRepresentativeAt ∞ f t := by
  refine ⟨boundedFieldToLpTop ∘ F, boundedFieldToLpTop.continuous.continuousAt.comp hF, ?_⟩
  exact hRep.mono fun s hs => ((F s).memLp_top.coeFn_toLp).trans (.of_forall (congrFun hs))

theorem product_word {n : ℕ} {l : List Axis} (hl : l.length ≤ n)
    (hfSmooth : ∀ᶠ s in 𝓝 t, ∀ a : ℕ, ContDiff ℝ a (f s))
    (hgSmooth : ∀ᶠ s in 𝓝 t, ∀ a : ℕ, ContDiff ℝ a (g s))
    (hf : ∀ a : List Axis, a.length ≤ n →
      ContinuousLpRepresentativeAt ∞ (fun s => spatialDerivative (f s) a) t)
    (hg : ∀ a : List Axis, a.length ≤ n →
      ContinuousLpRepresentativeAt 2 (fun s => spatialDerivative (g s) a) t) :
    ContinuousLpRepresentativeAt 2 (fun s => spatialDerivative (f s * g s) l) t := by
  let L := productLists l
  let F (i : Fin L.length) (s : ℝ) (x : Space3) :=
    spatialDerivative (f s) L[i].1 x * spatialDerivative (g s) L[i].2 x
  have hF (i : Fin L.length) : ContinuousLpRepresentativeAt 2 (F i) t := by
    have hLen := (productLists_spec (List.getElem_mem (l := L) i.isLt)).2.2
    change L[i].1.length + L[i].2.length = l.length at hLen
    exact (hf L[i].1 (by omega)).mul (hg L[i].2 (by omega))
  apply (sum hF).congr
  filter_upwards [hfSmooth,hgSmooth] with s hfs hgs
  funext x
  change (∑ i, F i s x) = spatialDerivative (fun y => f s y * g s y) l x
  simp only [spatial_product hfs hgs l,sum_map_eq_finset,F,L]

end ContinuousLpRepresentativeAt

end QG.Scalar.Geometry.Dirichlet
