import QG.Witness.MeasuredDynamics
import QG.Witness.ShapeGround

/-! All shaped models share their exact Weyl action across the
level choices, including the infinite operator on that site. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel QG.Approximation Cutoffs Recognition

variable {c : Constants} {P : WeightedAxes} {L : Bands} {t : Counts → Demand}
    {m : ℕ → ℕ} (b : TestedSeries c P L t m) (A : Counts) {g s : ℕ}

def shapeKick (P : WeightedAxes) (A : Counts) (hbar : ℝ)
    (p : Box g s × Label × (oscillatorSpace (A.g+A.s)).E) :
    (oscillatorSpace (A.g+A.s)).E :=
  Oscillator.weylCoord hbar ((P.frameAt A.g A.s p.1).project p.2.1.1)
    ((P.frameAt A.g A.s p.1).project p.2.1.2) p.2.2

abbrev modelAt (θ : Box g s) (l : Level) :
    ScalarModel.Oscillator (oscillatorSpace (A.g+A.s)) c.hbar A.g A.s :=
  b.data.regulator.law (A.box θ) l

theorem kickAt (θ : Box g s) (l : Level) (z : Label) (x : (oscillatorSpace (A.g+A.s)).E) :
    (modelAt b A θ l).dyn.S.act (.disp z) x =
      shapeKick P A c.hbar (θ,z,x) := by
  let a := A.box θ
  let w : Wall := ⟨1,by norm_num⟩
  have hd : Even (0 : ℕ) := ⟨0,rfl⟩
  have he := (Oscillator.atDegree_model b.plan b.visits.ref a 0 hd w).displacement z
  have hf := congrArg (fun T : ScalarModel.Oscillator (b.plan.H a) c.hbar a.g a.s =>
    T.dyn.S.act (.disp z)) (Oscillator.siteLaw_even b.plan b.visits.ref b.data.infinite a 0 hd w)
  exact (sameDisplacement b.data.regulator a l z x).trans
    ((sameDisplacement b.data.regulator a (some (0,w)) z x).symm.trans
      (congrArg (fun U : Unitary (b.plan.H a) (b.plan.H a) => U x) (hf.trans he)))

theorem movingSlot (P : WeightedAxes) (A : Counts) :
    Continuous fun p : Box g s × Slice => (P.frameAt A.g A.s p.1).project p.2 :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (A.g+A.s) => ℝ)).comp
    (continuous_pi fun i => continuous_flat.comp
      (((continuousFrame P A i).comp continuous_fst).prodMk continuous_snd))

theorem shapeKickContinuous (P : WeightedAxes) (A : Counts) (hbar : ℝ) :
    Continuous (shapeKick (g := g) (s := s) P A hbar) := by
  have h := movingSlot (g := g) (s := s) P A
  have hp : Continuous fun p : Box g s × Label × Osc (A.g+A.s) =>
      (((P.frameAt A.g A.s p.1).project p.2.1.1,
        (P.frameAt A.g A.s p.1).project p.2.1.2), p.2.2) :=
    ((h.comp (continuous_fst.prodMk continuous_snd.fst.fst)).prodMk
      (h.comp (continuous_fst.prodMk continuous_snd.fst.snd))).prodMk continuous_snd.snd
  have hc := (Oscillator.continuous_weylCoord (n := A.g+A.s) hbar).comp hp
  exact hc

theorem fieldSequence {H : Hilbert} {hbar : ℝ} {D : ℕ → Dynamics H hbar}
    {D₀ : Dynamics H hbar} {z : ℕ → Label} {z₀ : Label}
    (hk : ∀ (a : ℝ) (x : H.E), Tendsto (fun i => (D i).S.act (.disp (a • z i)) x) atTop
      (𝓝 (D₀.S.act (.disp (a • z₀)) x)))
    {f : ℝ → ℂ} (hf : Continuous f) (hb : IsBoundedBorel f)
    {v : ℕ → H.E} {v₀ : H.E} (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun i => ((D i).field (z i)).bounded f (v i)) atTop
      (𝓝 ((D₀.field z₀).bounded f v₀)) := by
  let I : Unitary H H := LinearIsometryEquiv.refl ℂ _
  have hc : CharLimits (fun n => (D n).field (z n)) (D₀.field z₀) (fun _ => I) atTop := by
    intro x a
    change Tendsto (fun n => charFun (((D n).field (z n)).law x) a) atTop
      (𝓝 (charFun ((D₀.field z₀).law x) a))
    simp only [fieldLaw]
    exact tendsto_const_nhds.inner (𝕜 := ℂ) (hk a x)
  obtain ⟨M,hM⟩ := hb.2
  have ht (x) : Tendsto (fun i => ((D i).field (z i)).bounded f x) atTop
      (𝓝 ((D₀.field z₀).bounded f x)) := by
    have h := calculusLimits hc hf hb x
    simp only [carryApply] at h
    exact h
  exact movingInput (fun _ => boundedNorm _ hb ((norm_nonneg _).trans (hM 0)) hM) ht hv

variable {Y : Type} [MeasurableSpace Y] {θ : Y → Box g s} {ℓ : Y → Level}
    {v : Y → (oscillatorSpace (A.g+A.s)).E} {z : Y → Label}

theorem measuredKick (hθ : Measurable θ) (hz : StronglyMeasurable z)
    (hv : StronglyMeasurable v) :
    StronglyMeasurable fun y => (modelAt b A (θ y) (ℓ y)).dyn.S.act (.disp (z y)) (v y) := by
  simp only [kickAt]
  exact (shapeKickContinuous (g := g) (s := s) P A c.hbar).comp_stronglyMeasurable
    (hθ.stronglyMeasurable.prodMk (hz.prodMk hv))

theorem measuredField (hθ : Measurable θ) (z : Label) {f : ℝ → ℂ}
    (hf : Continuous f) (hb : IsBoundedBorel f) (hv : StronglyMeasurable v) :
    StronglyMeasurable fun y => ((modelAt b A (θ y) (ℓ y)).dyn.field z).bounded f (v y) := by
  apply measuredByLimits (hθ.stronglyMeasurable.prodMk hv)
  intro p y hp
  let D (y : Y) := (modelAt b A (θ y) (ℓ y)).dyn
  refine fieldSequence (D := D ∘ p) (D₀ := D y) (z := fun _ => z) (z₀ := z)
    ?_ hf hb hp.snd_nhds
  intro a x
  simp only [Function.comp_apply,D,kickAt]
  have hw := hp.fst_nhds.prodMk_nhds (tendsto_const_nhds (x := (a • z,x)))
  exact ((shapeKickContinuous (g := g) (s := s) P A c.hbar).tendsto _).comp hw

end QG.Witness
