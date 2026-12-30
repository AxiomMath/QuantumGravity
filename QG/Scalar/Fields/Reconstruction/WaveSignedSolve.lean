import QG.Scalar.Fields.Reconstruction.WaveRealSolve

/-! The terminal-data solution of the same real symmetric evolution. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff

namespace QG.Scalar.Fields
open ScalarModel

private def timeReflect : Four ≃ₜ Four :=
  (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl Space3)

private theorem timeReflect_apply (p : Four) : timeReflect p = (-p.1,p.2) := rfl

private theorem timeReflect_smooth : ContDiff ℝ ∞ timeReflect := by
  change ContDiff ℝ ∞ (fun p : Four => (-p.1,p.2))
  exact contDiff_fst.neg.prodMk contDiff_snd

private theorem timeReflect_Icc {a b : ℝ} :
    MapsTo timeReflect (Icc (-b) (-a) ×ˢ (univ : Set Space3)) (Icc a b ×ˢ univ) := by
  intro p hp
  refine ⟨?_, mem_univ _⟩
  change -p.1 ∈ _
  exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩

private theorem timeReflect_Ioo {a b : ℝ} :
    MapsTo timeReflect (Ioo (-b) (-a) ×ˢ (univ : Set Space3)) (Ioo a b ×ˢ univ) := by
  intro p hp
  refine ⟨?_, mem_univ _⟩
  change -p.1 ∈ _
  exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩

private theorem timeReflect_Icc' {a b : ℝ} :
    MapsTo timeReflect (Icc a b ×ˢ (univ : Set Space3)) (Icc (-b) (-a) ×ˢ univ) := by
  intro p hp
  refine ⟨?_, mem_univ _⟩
  change -p.1 ∈ _
  exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩

private theorem timeReflect_Ioo' {a b : ℝ} :
    MapsTo timeReflect (Ioo a b ×ˢ (univ : Set Space3)) (Ioo (-b) (-a) ×ˢ univ) := by
  intro p hp
  refine ⟨?_, mem_univ _⟩
  change -p.1 ∈ _
  exact ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩

/-- Reflect the time and negate the multiplier, exactly as required to
solve the first-order equation from terminal data. -/
def WaveSmoothMultiplier.timeReverse (m : WaveSmoothMultiplier) : WaveSmoothMultiplier where
  point := fun w t x => -m.point w (-t) x
  lp := fun w t => -m.lp w (-t)
  repr := fun w t => by
    filter_upwards [Lp.coeFn_neg (m.lp w (-t)), m.repr w (-t)] with x hx h
    simpa only [h, Pi.neg_apply, Complex.ofReal_neg] using hx
  smooth := fun w t => (m.smooth w (-t)).neg
  spatialDerivative := fun w t j x => by
    unfold partialD
    rw [fderiv_fun_neg, neg_apply, ← partialD, m.spatialDerivative]
  time := fun w => ((m.time w).comp continuous_neg).neg
  bound := fun w => by
    obtain ⟨C,hLp,hpoint⟩ := m.bound w
    exact ⟨C, fun t => by simpa only [norm_neg] using hLp (-t),
      fun t x => by simpa only [norm_neg] using hpoint (-t) x⟩

namespace WaveSmoothSystem

variable {ι : Type*} [Fintype ι]

/-- Reflection of the symmetric system with the signed time equation. -/
def timeReverse (s : WaveSmoothSystem ι) : WaveSmoothSystem ι where
  principal := fun k i j => (s.principal k i j).timeReverse
  lower := fun i j => (s.lower i j).timeReverse
  symmetric := fun t k x => by
    ext i j
    change -(s.principal k j i).point [] (-t) x = -(s.principal k i j).point [] (-t) x
    exact congrArg Neg.neg ((s.symmetric (-t) k x).apply i j)

/-- Compact terminal data and forcing give the exact backward smooth
solution of the same original system. -/
theorem exists_realSmoothPointwise_terminal (s : WaveSmoothSystem ι) {a b : ℝ} (hab : a ≤ b)
    (g f : ι → Function4)
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (fun p : Four => (s.principal k i j).point [] p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p : Four => (s.lower i j).point [] p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hgK : ∀ i, HasCompactSupport (g i)) (hfK : ∀ i, HasCompactSupport (f i)) :
    ∃ v : List Axis → ι → Function4,
      (∀ i x, v [] i (b,x) = g i (b,x)) ∧
      (∀ w i, ContinuousOn (v w i) (Icc a b ×ˢ univ)) ∧
      (∀ w i, ContDiffOn ℝ ∞ (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ w i, ContDiff ℝ ∞ (fun x => v w i (t,x))) ∧
      (∀ t ∈ Icc a b, ∀ w i j x, partialD (fun y => v w i (t,y)) j x = v (w ++ [j]) i (t,x)) ∧
      (∀ t ∈ Ioo a b, ∀ i x, HasDerivAt (fun r => v [] i (r,x))
        ((∑ k : Axis, ∑ j, (s.principal k i j).point [] t x * v [k] j (t,x)) +
          (∑ j, (s.lower i j).point [] t x * v [] j (t,x)) + f i (t,x)) t) ∧
      (∀ d, a ≤ d → (∀ i x, g i (b,x) = 0) → (∀ t ∈ Icc d b, ∀ i x, f i (t,x) = 0) →
        ∀ t ∈ Icc d b, ∀ w i x, v w i (t,x) = 0) := by
  let g' (i : ι) := g i ∘ timeReflect
  let f' (i : ι) := -(f i ∘ timeReflect)
  have H (F : Four → ℝ) (hF : ContDiffOn ℝ ∞ F (Ioo a b ×ˢ univ)) :
      ContDiffOn ℝ ∞ (fun p : Four => -F (-p.1,p.2)) (Ioo (-b) (-a) ×ˢ univ) :=
    (hF.comp timeReflect_smooth.contDiffOn timeReflect_Ioo).neg
  obtain ⟨u,hg',hc,hs,hsx,hx,ht,hZ⟩ := s.timeReverse.exists_realSmoothPointwise (neg_le_neg hab)
    g' f' (fun k i j => H _ (hA k i j)) (fun i j => H _ (hB i j))
    (fun i => (hg i).comp timeReflect_smooth) (fun i => ((hf i).comp timeReflect_smooth).neg)
    (fun i => (hgK i).comp_homeomorph timeReflect)
    (fun i => ((hfK i).comp_homeomorph timeReflect).neg)
  let v (w : List Axis) (i : ι) := u w i ∘ timeReflect
  refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    simpa [v,g',timeReflect_apply] using hg' i x
  · exact fun w i => (hc w i).comp timeReflect.continuous.continuousOn timeReflect_Icc'
  · exact fun w i => (hs w i).comp timeReflect_smooth.contDiffOn timeReflect_Ioo'
  · exact fun t ht w i => hsx (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩ w i
  · exact fun t ht w i j x => hx (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩ w i j x
  · intro t hti i x
    have h := (ht (-t) ⟨neg_lt_neg hti.2, neg_lt_neg hti.1⟩ i x).comp t (hasDerivAt_id t).neg
    simpa only [v, f', timeReflect_apply, timeReverse, WaveSmoothMultiplier.timeReverse,
      Function.comp_def, neg_neg, id_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← neg_add,
      mul_neg_one] using h

  · intro d hd hg₀ hf₀ t hti w i x
    refine hZ (-d) (neg_le_neg hd) ?_ ?_ (-t) ⟨neg_le_neg hti.2, neg_le_neg hti.1⟩ w i x
    · intro i x
      simpa [g', timeReflect_apply] using hg₀ i x
    · intro r hr i x
      have hr' : -r ∈ Icc d b := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simp [f', timeReflect_apply, hf₀ (-r) hr' i x]

/-- Use one direction parameter for the two signed versions of the
same compact-data solve. -/
theorem exists_realSmoothPointwise_signed (s : WaveSmoothSystem ι) {a b : ℝ} (hab : a ≤ b) (forward : Bool)
    (g f : ι → Function4)
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (fun p : Four => (s.principal k i j).point [] p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p : Four => (s.lower i j).point [] p.1 p.2)
      (Ioo a b ×ˢ univ))
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hgK : ∀ i, HasCompactSupport (g i)) (hfK : ∀ i, HasCompactSupport (f i)) :
    ∃ v : List Axis → ι → Function4,
      (∀ i x, v [] i ((if forward then a else b),x) = g i ((if forward then a else b),x)) ∧
      (∀ w i, ContinuousOn (v w i) (Icc a b ×ˢ univ)) ∧
      (∀ w i, ContDiffOn ℝ ∞ (v w i) (Ioo a b ×ˢ univ)) ∧
      (∀ t ∈ Icc a b, ∀ w i, ContDiff ℝ ∞ (fun x => v w i (t,x))) ∧
      (∀ t ∈ Icc a b, ∀ w i j x, partialD (fun y => v w i (t,y)) j x = v (w ++ [j]) i (t,x)) ∧
      (∀ t ∈ Ioo a b, ∀ i x, HasDerivAt (fun r => v [] i (r,x))
        ((∑ k : Axis, ∑ j, (s.principal k i j).point [] t x * v [k] j (t,x)) +
          (∑ j, (s.lower i j).point [] t x * v [] j (t,x)) + f i (t,x)) t) ∧
      (∀ d ∈ Icc a b, (∀ i x, g i ((if forward then a else b),x) = 0) →
        (∀ t ∈ (if forward then Icc a d else Icc d b), ∀ i x, f i (t,x) = 0) →
        ∀ t ∈ (if forward then Icc a d else Icc d b), ∀ w i x, v w i (t,x) = 0) := by
  cases forward with
  | false =>
    obtain ⟨v,hg',hc,hs,hsx,hx,ht,hZ⟩ := s.exists_realSmoothPointwise_terminal hab g f hA hB hg hf hgK hfK
    exact ⟨v,hg',hc,hs,hsx,hx,ht,fun d hd => hZ d hd.1⟩
  | true =>
    obtain ⟨v,hg',hc,hs,hsx,hx,ht,hZ⟩ := s.exists_realSmoothPointwise hab g f hA hB hg hf hgK hfK
    exact ⟨v,hg',hc,hs,hsx,hx,ht,fun d hd => hZ d hd.2⟩

end WaveSmoothSystem
end QG.Scalar.Fields
