import QG.Scalar.Geometry.Radial.Regularity.RadialRatePhysicalProducts

/-! Continuous representatives of a physical ray value and its derivative. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

abbrev HasContinuousBoundedWord (f : ℝ → Function3) (t : ℝ) :=
  ∃ B : ℝ → BoundedField, ContinuousAt B t ∧ ∀ᶠ s in 𝓝 t, ⇑(B s) = f s

namespace HasContinuousBoundedWord

variable {f g : ℝ → Function3} {t : ℝ}

theorem lp (h : HasContinuousBoundedWord f t) : ContinuousLpRepresentativeAt ∞ f t := by
  obtain ⟨B,hB,hEq⟩ := h
  exact .of_bounded hB hEq

theorem congr (hf : HasContinuousBoundedWord f t) (h : f =ᶠ[𝓝 t] g) :
    HasContinuousBoundedWord g t := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨F,hF,he.and h |>.mono fun s hs => hs.1.trans hs.2⟩

protected theorem const (c : ℝ) : HasContinuousBoundedWord (fun _ _ => c) t :=
  ⟨fun _ => BoundedContinuousFunction.const Space3 c,continuousAt_const,
    .of_forall fun _ => rfl⟩

protected theorem add (hf : HasContinuousBoundedWord f t) (hg : HasContinuousBoundedWord g t) :
    HasContinuousBoundedWord (f + g) t := by
  obtain ⟨F,hF,hfe⟩ := hf
  obtain ⟨G,hG,hge⟩ := hg
  refine ⟨F + G,hF.add hG,?_⟩
  filter_upwards [hfe,hge] with s hs ht
  exact funext fun x => by simp [hs,ht]

protected theorem scale (hf : HasContinuousBoundedWord f t) (c : ℝ) :
    HasContinuousBoundedWord (c • f) t := by
  obtain ⟨F,hF,hfe⟩ := hf
  refine ⟨c • F,hF.const_smul c,?_⟩
  filter_upwards [hfe] with s hs
  exact funext fun x => by simp [hs]

protected theorem mul (hf : HasContinuousBoundedWord f t) (hg : HasContinuousBoundedWord g t) :
    HasContinuousBoundedWord (f * g) t := by
  obtain ⟨F,hF,hfe⟩ := hf
  obtain ⟨G,hG,hge⟩ := hg
  refine ⟨F * G,hF.mul hG,?_⟩
  filter_upwards [hfe,hge] with s hs ht
  exact funext fun x => by simp [hs,ht]

protected theorem comp {u : ℝ → ℝ} (hu : ∀ n : ℕ, ContDiff ℝ n u)
    (hf : HasContinuousBoundedWord f t) : HasContinuousBoundedWord (fun s x => u (f s x)) t := by
  obtain ⟨F,hF,hfe⟩ := hf
  exact ⟨fun s => boundedComposition u (hu 0).continuous (F s),
    ((boundedComposition_contDiff (A := Space3) hu 0).continuous.continuousAt).comp hF,
    hfe.mono fun _ hs => funext fun x => by simp [hs]⟩

end HasContinuousBoundedWord

/-- A continuous ray coefficient carries bounded centre and tangent readouts.
A ray with integrable centre and tangent additionally carries both L² readouts. -/
structure ContinuousPhysicalRayAt (t : ℝ) (integrable : Prop) (f : ℝ → ℝ → Function3)
    (d : ℝ → Function3) : Prop where
  derivative : ∀ᶠ s in 𝓝 t, ∀ x, HasDerivAt (fun u => f s u x) (d s x) 0
  base : HasContinuousBoundedWord (fun s => f s 0) t
  tangent : HasContinuousBoundedWord d t
  baseL2 : integrable → ContinuousLpRepresentativeAt 2 (fun s => f s 0) t
  tangentL2 : integrable → ContinuousLpRepresentativeAt 2 d t

/-- Existence of a continuous physical derivative on the family of rays. -/
def ContinuousPhysicalRay (t : ℝ) (integrable : Prop) (f : ℝ → ℝ → Function3) : Prop :=
  ∃ d, ContinuousPhysicalRayAt t integrable f d

namespace ContinuousPhysicalRay

variable {t : ℝ} {p q : Prop} {f g : ℝ → ℝ → Function3}

protected theorem const (c : ℝ) : ContinuousPhysicalRay t False (fun _ _ _ => c) :=
  ⟨fun _ _ => 0, ⟨.of_forall fun _ _ => hasDerivAt_const 0 c,
    .const c,.const 0,False.elim,False.elim⟩⟩

protected theorem zero : ContinuousPhysicalRay t p 0 :=
  ⟨0, ⟨.of_forall fun _ _ => hasDerivAt_const 0 0,.const 0,.const 0,
    fun _ => ⟨0,continuousAt_const,.of_forall fun _ => Lp.coeFn_zero ..⟩,
    fun _ => ⟨0,continuousAt_const,.of_forall fun _ => Lp.coeFn_zero ..⟩⟩⟩

theorem eventuallyEq (hf : ContinuousPhysicalRay t p f)
    (he : ∀ᶠ s in 𝓝 t, ∀ x, (fun u => f s u x) =ᶠ[𝓝 0] fun u => g s u x) :
    ContinuousPhysicalRay t p g := by
  obtain ⟨d,h⟩ := hf
  have h0 : (fun s => f s 0) =ᶠ[𝓝 t] (fun s => g s 0) :=
    he.mono fun _ hs => funext fun x => (hs x).eq_of_nhds
  exact ⟨d, ⟨(h.derivative.and he).mono fun _ hs x =>
    (hs.1 x).congr_of_eventuallyEq (hs.2 x).symm,h.base.congr h0,h.tangent,
    fun hp => (h.baseL2 hp).congr h0,h.tangentL2⟩⟩

protected theorem add (hf : ContinuousPhysicalRay t p f) (hg : ContinuousPhysicalRay t p g) :
    ContinuousPhysicalRay t p (f + g) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  exact ⟨df + dg, ⟨(hf.derivative.and hg.derivative).mono fun _ h x => (h.1 x).add (h.2 x),
    hf.base.add hg.base,hf.tangent.add hg.tangent,
    fun hp => (hf.baseL2 hp).add (hg.baseL2 hp),
    fun hp => (hf.tangentL2 hp).add (hg.tangentL2 hp)⟩⟩

protected theorem scale (hf : ContinuousPhysicalRay t p f) (c : ℝ) :
    ContinuousPhysicalRay t p (c • f) := by
  obtain ⟨d,h⟩ := hf
  exact ⟨c • d,⟨h.derivative.mono fun _ hs x => (hs x).const_mul c,
    h.base.scale c,h.tangent.scale c,
    fun hp => (h.baseL2 hp).const_smul c,fun hp => (h.tangentL2 hp).const_smul c⟩⟩

protected theorem sub (hf : ContinuousPhysicalRay t p f) (hg : ContinuousPhysicalRay t p g) :
    ContinuousPhysicalRay t p (f - g) := by
  simpa only [sub_eq_add_neg,neg_one_smul] using hf.add (hg.scale (-1))

theorem mul (hf : ContinuousPhysicalRay t p f) (hg : ContinuousPhysicalRay t q g)
    {b : Prop} (hb : b → p ∨ q) : ContinuousPhysicalRay t b (f * g) := by
  obtain ⟨df,hf⟩ := hf
  obtain ⟨dg,hg⟩ := hg
  refine ⟨fun s x => df s x * g s 0 x + f s 0 x * dg s x,
    ⟨(hf.derivative.and hg.derivative).mono fun _ hs x => (hs.1 x).mul (hs.2 x),
      hf.base.mul hg.base,(hf.tangent.mul hg.base).add (hf.base.mul hg.tangent),?_,?_⟩⟩
  · intro h
    rcases hb h with hp | hq
    · exact (hf.baseL2 hp).mul hg.base.lp
    · exact hf.base.lp.mul (hg.baseL2 hq)
  · intro h
    rcases hb h with hp | hq
    · exact ((hf.tangentL2 hp).mul hg.base.lp).add ((hf.baseL2 hp).mul hg.tangent.lp)
    · exact (hf.tangent.lp.mul (hg.baseL2 hq)).add (hf.base.lp.mul (hg.tangentL2 hq))

theorem mul_rate (hf : ContinuousPhysicalRay t False f) (hg : ContinuousPhysicalRay t True g) :
    ContinuousPhysicalRay t True (f * g) := hf.mul hg Or.inr

theorem mul_coefficient (hf : ContinuousPhysicalRay t True f) (hg : ContinuousPhysicalRay t False g) :
    ContinuousPhysicalRay t True (f * g) := hf.mul hg Or.inl

theorem fun_sum {ι : Type*} (I : Finset ι) {F : ι → ℝ → ℝ → Function3}
    (h : ∀ i ∈ I, ContinuousPhysicalRay t p (F i)) :
    ContinuousPhysicalRay t p (fun s u x => ∑ i ∈ I, F i s u x) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ContinuousPhysicalRay.zero
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem comp {u : ℝ → ℝ} (hu : ∀ n : ℕ, ContDiff ℝ n u)
    (hf : ContinuousPhysicalRay t p f) : ContinuousPhysicalRay t False (fun s z x => u (f s z x)) := by
  obtain ⟨d,h⟩ := hf
  have hd (n : ℕ) : ContDiff ℝ n (deriv u) := (hu (n + 1)).deriv'
  exact ⟨fun s x => deriv u (f s 0 x) * d s x,⟨h.derivative.mono fun s hs x =>
    ((hu 1).differentiable one_ne_zero (f s 0 x)).hasDerivAt.comp 0 (hs x),
    h.base.comp hu,(h.base.comp hd).mul h.tangent,False.elim,False.elim⟩⟩

end ContinuousPhysicalRay

end QG.Scalar.Geometry.Dirichlet
