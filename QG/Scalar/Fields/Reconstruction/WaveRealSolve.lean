import QG.Scalar.Fields.Reconstruction.WaveSmoothCompact
import QG.Scalar.Fields.Reconstruction.WaveJointSolve

/-! Real smooth pointwise solutions of the bounded symmetric system. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel
namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

/-- Real smooth pointwise solutions of the bounded symmetric solver,
with compact smooth initial data and forcing. -/
theorem exists_realSmoothPointwise (s : WaveSmoothSystem ι) {a b : ℝ} (hab : a ≤ b)
    (g f : ι → Function4)
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (fun p : Four => (s.principal k i j).point [] p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p : Four => (s.lower i j).point [] p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hgK : ∀ i, HasCompactSupport (g i)) (hfK : ∀ i, HasCompactSupport (f i)) :
∃ v : List Axis → ι → Function4,
      (∀ i x, v [] i (a,x) = g i (a,x)) ∧
      (∀ w i, ContinuousOn (v w i) (Icc a b ×ˢ univ)) ∧
      (∀ w i, ContDiffOn ℝ ∞ (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ w i, ContDiff ℝ ∞ (fun x => v w i (t,x))) ∧
      (∀ t ∈ Icc a b, ∀ w i j x, partialD (fun y => v w i (t,y)) j x = v (w ++ [j]) i (t,x)) ∧
      (∀ t ∈ Ioo a b, ∀ i x, HasDerivAt (fun r => v [] i (r,x))
        ((∑ k : Axis, ∑ j, (s.principal k i j).point [] t x * v [k] j (t,x)) +
          (∑ j, (s.lower i j).point [] t x * v [] j (t,x)) + f i (t,x)) t) ∧
      (∀ d ≤ b, (∀ i x, g i (a,x) = 0) → (∀ t ∈ Icc a d, ∀ i x, f i (t,x) = 0) →
        ∀ t ∈ Icc a d, ∀ w i x, v w i (t,x) = 0) := by
  let d := WaveSmoothData.ofCompact a g f hg hf hgK hfK
  have hc (t : ℝ) (i : ι) (f : ι → Function4) (h : ∀ i, ContDiff ℝ ∞ (f i)) :
      Continuous (fun x : Space3 => (f i (t,x) : ℂ)) :=
    Complex.continuous_ofReal.comp ((h i).continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨u,h₀,hcU,hc₁,hs,hx,ht,hZ⟩ := s.exists_smoothPointwiseEvolution d hab
    (fun i x => (g i (a,x) : ℂ)) (fun i p => (f i p : ℂ)) (fun i => hc a i g hg)
    (WaveSmoothData.ofCompact_initial_ae a g f hg hf hgK hfK)
    (fun t _ => WaveSmoothData.ofCompact_forcing_ae a g f hg hf hgK hfK t)
    (fun t _ i => hc t i f hf)
    (fun i => (Complex.ofRealCLM.contDiff.comp (hf i)).contDiffOn)
    (fun k i j => Complex.ofRealCLM.contDiff.contDiffOn.comp (hA k i j) (mapsTo_univ _ _))
    (fun i j => Complex.ofRealCLM.contDiff.contDiffOn.comp (hB i j) (mapsTo_univ _ _))
  let v (w : List Axis) (i : ι) (p : Four) : ℝ := (u w i p).re
  refine ⟨v,fun i x => congrArg Complex.re (h₀ i x), ?_,?_,?_,?_,?_,?_⟩
  · exact fun w i => Complex.continuous_re.comp_continuousOn (hcU w i)
  · exact fun w i => Complex.reCLM.contDiff.contDiffOn.comp (hc₁ w i) (mapsTo_univ _ _)
  · exact fun t ht w i => Complex.reCLM.contDiff.comp (hs t ht w i)
  · intro t ht w i j x
    have h := Complex.reCLM.hasFDerivAt.comp x ((hs t ht w i).differentiable (by simp) x).hasFDerivAt
    change (fderiv ℝ (Complex.reCLM ∘ (fun y => u w i (t,y))) x) (axis j) = _
    rw [h.fderiv]
    exact congrArg Complex.re (hx t ht w i j x)
  · intro t hti i x
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ht t hti i x)
    simpa only [pointRhs,
      Complex.reCLM_apply, Function.comp_def, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.ofReal_re, v] using h

  · intro d hd hg₀ hf₀ t hti w i x
    simpa only [v, Complex.zero_re] using congrArg Complex.re
      (hZ d hd (fun i x => by simp [hg₀ i x]) (fun r hr i x => by simp [hf₀ r hr i x]) t hti w i x)

end WaveSmoothSystem
end QG.Scalar.Fields
