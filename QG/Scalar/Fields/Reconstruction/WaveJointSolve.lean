import QG.Scalar.Fields.Reconstruction.WavePointwiseSolve
import QG.Scalar.Fields.Reconstruction.WaveJointRegularity

/-! The smooth pointwise solution retains the spatial L² initial and
forcing data and the actual first-order equation. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel
namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

/-- Joint spacetime smoothness for the pointwise evolution of a smooth
symmetric system on the open slab. -/
theorem exists_smoothPointwiseEvolution (s : WaveSmoothSystem ι) (data : WaveSmoothData ι)
    {a b : ℝ} (hab : a ≤ b) (g : ι → Space3 → ℂ) (f : ι → Four → ℂ)
    (hg : ∀ i, Continuous (g i))
    (hgrepr : ∀ i, ⇑(data.initial [] i) =ᵐ[MeasureTheory.volume] g i)
    (hfrepr : ∀ t ∈ Icc a b, ∀ i, ⇑(data.forcing [] t i) =ᵐ[MeasureTheory.volume] fun x => f i (t,x))
    (hf : ∀ t ∈ Icc a b, ∀ i, Continuous fun x => f i (t,x))
    (hfS : ∀ i, ContDiffOn ℝ ∞ (f i) (Ioo a b ×ˢ univ))
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (fun p : Four => ((s.principal k i j).point [] p.1 p.2 : ℂ))
      (Ioo a b ×ˢ univ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p : Four => ((s.lower i j).point [] p.1 p.2 : ℂ))
      (Ioo a b ×ˢ univ)) :
    ∃ v : List Axis → ι → Four → ℂ,
      (∀ i x, v [] i (a,x) = g i x) ∧
      (∀ w i, ContinuousOn (v w i) (Icc a b ×ˢ univ)) ∧
      (∀ w i, ContDiffOn ℝ ∞ (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ w i, ContDiff ℝ ∞ (fun x => v w i (t,x))) ∧
      (∀ t ∈ Icc a b, ∀ w i j x,
        fderiv ℝ (fun y => v w i (t,y)) x (axis j) = v (w ++ [j]) i (t,x)) ∧
      (∀ t ∈ Ioo a b, ∀ i x, HasDerivAt (fun r => v [] i (r,x)) (s.pointRhs f v i (t,x)) t) ∧
      (∀ d ≤ b, (∀ i x, g i x = 0) → (∀ t ∈ Icc a d, ∀ i x, f i (t,x) = 0) →
        ∀ t ∈ Icc a d, ∀ w i x, v w i (t,x) = 0) := by
  obtain ⟨v,r,h₀,hc,_,hs,hx,hrS,hrX,hD,hRhs,hZ⟩ :=
    s.exists_pointwiseJetEvolution data hab g f hg hgrepr hfrepr hf
  refine ⟨v,h₀,hc,?_,hs,hx,(fun t hti i x => ?_),hZ⟩
  · exact wave_spacetime_smooth_from_jets isOpen_Ioo s f v r hA hB hfS
      (fun w i => (hc w i).mono (prod_mono Ioo_subset_Icc_self Subset.rfl))
      (fun t ht w i => (hs t (Ioo_subset_Icc_self ht) w i).differentiable (by simp))
      (fun t ht w i => (hrS t (Ioo_subset_Icc_self ht) w i).differentiable (by simp))
      (fun t ht => hx t (Ioo_subset_Icc_self ht)) (fun t ht => hrX t (Ioo_subset_Icc_self ht))
      hD (fun i p hp => hRhs p.1 (Ioo_subset_Icc_self hp.1) i p.2)
  · exact (hD t hti [] i x).congr_deriv (hRhs t (Ioo_subset_Icc_self hti) i x)

end WaveSmoothSystem
end QG.Scalar.Fields
