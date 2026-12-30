import QG.Oscillator.ProductAction
import QG.Oscillator.SmoothMatrix
import QG.Oscillator.Replacement
import QG.Cutoffs.Columns

/-! The two positive form realizations as actual runs. Every suffix acts before its prefix
and is continuous in all number graphs. -/

noncomputable section
namespace QG.Oscillator
open ScalarModel Spectral Cutoffs

variable {H : Hilbert} {g s r w h n J k m : ℕ} {hbar c D L a G κ R ε δ b₀ : ℝ}
    {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {B : Resolution g s}
    {T V K : Entries (g+s)} {d : Occupation (g+s) → ℝ}
    {O W : ScalarModel.Oscillator H hbar g s} {A F : Spectrum H} {v : H.E}

private theorem SectionControl.smooth_mark (hs : SectionControl r w h c D L T V d)
    (hA : MatrixLaw (occupationBasis hh U) T A) (hd : WeightControl r a L G d)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hG : 0 ≤ G) (hO : MatrixModel hh B U A κ v O)
    (l : Mark n) {f : Sample n → H.E} (hf : SmoothFamily hh U f) :
    ∃ y : Sample n → H.E, SmoothFamily hh U y ∧
      ∀ z, Graph (action O.dyn z l) (f z) (y z) := by
  simp_rw [← hO.step_iff]
  have hl (i : Fin n) : Continuous (fun z : Sample n => labelAt z i) := by
    unfold labelAt
    fun_prop
  cases l with
  | energy => exact hs.smooth_energy hA hd hD ha hG κ hf
  | heat i => exact ⟨_,hs.smooth_flight hA hd hD ha hG κ hf (continuous_sampleDate hbar i),
      fun _ => rfl⟩
  | disp i => exact ⟨_,hf.disp B (hl i),fun _ => rfl⟩
  | gen i => exact hf.field B (hl i)
  | dir i => exact hf.field B (show Continuous (fun z : Sample n => (z.1 i).2.1) by fun_prop)

/-- All samples and words on any fixed smooth input. -/
theorem SectionControl.runs (hs : SectionControl r w h c D L T V d)
    (hA : MatrixLaw (occupationBasis hh U) T A) (hd : WeightControl r a L G d)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hG : 0 ≤ G) (hO : MatrixModel hh B U A κ v O)
    {x : H.E} (hx : ∀ n, SmoothFamily hh U (fun _ : Sample n => x)) :
    ∃ X : Values H, Runs O.dyn X x ∧ ∀ n l, SmoothFamily hh U (X n l) := by
  let Z (n : ℕ) := {f : Sample n → H.E // SmoothFamily hh U f}
  have step {n : ℕ} (l : Mark n) (f : Z n) :=
    hs.smooth_mark hA hd hD ha hG hO l f.property
  let applyMark {n : ℕ} (l : Mark n) (f : Z n) : Z n :=
    ⟨(step l f).choose,(step l f).choose_spec.1⟩
  let run (n : ℕ) (l : Mixed n) : Z n := l.foldr applyMark ⟨_,hx n⟩
  refine ⟨fun n l => (run n l).val,⟨fun _ _ => rfl,?_,?_⟩,fun n l => (run n l).property⟩
  · exact fun n l t => (step l (run n t)).choose_spec.2
  · exact fun n l _ _ => (run n l).property.continuous.continuousOn

variable {σ : Fin (g+s) → ℂ} {C : GraphConstants r} {f : Occupation (g+s) → ℂ}
    {P M : PhasePoly (g+s)}

theorem MatrixFit.runs (hm : MatrixFit hh U σ J r h a R δ C d b₀ κ K f P M F A)
    (ha : 0 ≤ a)
    (hO : MatrixModel hh B U A κ (bandVector (occupationBasis hh U) r f) O)
    (hW : MatrixModel hh B U F κ (bandVector (occupationBasis hh U) r f) W) :
    ∃ X Y, Runs O.dyn X ∧ Runs W.dyn Y ∧
      (∀ n l, SmoothFamily hh U (X n l)) ∧ (∀ n l, SmoothFamily hh U (Y n l)) := by
  have hv (n) := bandVector_smooth hh U (X := Sample n) r f
  obtain ⟨X,hX,hX'⟩ := hm.sections.runs hm.law hm.weight C.bounded.le ha C.growth.le hO hv
  obtain ⟨Y,hY,hY'⟩ := hm.referenceSections.runs hm.referenceLaw
    (hm.weight.base hm.baseSteps) C.bounded.le ha C.growth.le hW hv
  rw [← hO.vacuum] at hX
  rw [← hW.vacuum] at hY
  exact ⟨X,Y,hX,hY,hX',hY'⟩

variable {X Y : Values H}

/-- The estimate on the vacuum applies to any choices of the runs, including the direction
and repeated slots in the differentiation. -/
theorem ProductComparison.mixed
    (hc : ProductComparison hh U (addSpectrum A (-κ)) (addSpectrum F (-κ)) v k m a R ε)
    (hO : MatrixModel hh B U A κ v O) (hW : MatrixModel hh B U F κ v W)
    (hX : Runs O.dyn X) (hY : Runs W.dyn Y)
    (z : Sample n) (hz : ∀ i, (sampleLetter hbar z i).bounded B R)
    (l : Mixed n) (hl : l.length ≤ k) :
    ‖X n l z - Y n l z‖ < ε ∧
      ∃ t, Graph (numberOp hh U m) (X n l z - Y n l z) t ∧ ‖t‖ < ε := by
  have hx := hX.evaluates l z
  have hy := hY.evaluates l z
  rw [hO.vacuum] at hx
  rw [hW.vacuum] at hy
  obtain ⟨u,w,hu,hw,herr⟩ := hc.ground B (l.map (sampleLetter hbar z))
    (by rwa [List.length_map]) (fun i hi => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact hz j)
  rw [productGraph_unique hu ((hO.product_iff z l _ _).mpr hx),
    productGraph_unique hw ((hW.product_iff z l _ _).mpr hy)] at herr
  exact herr

/-- Actual right-to-left domains on the entire regularized Hilbert space. -/
theorem ProductComparison.mixed_regularized
    (hc : ProductComparison hh U (addSpectrum A (-κ)) (addSpectrum F (-κ)) v k m a R ε)
    (hO : MatrixModel hh B U A κ v O) (hW : MatrixModel hh B U F κ v W)
    (z : Sample n) (hz : ∀ i, (sampleLetter hbar z i).bounded B R)
    (l : Mixed n) (hl : l.length ≤ k) :
    ∃ S : Op H, ‖S‖ < ε ∧ ∀ x, ∃ y t,
      Targets.Evaluates (l.map (action O.dyn z)) (regularizer hh U a x) y ∧
      Targets.Evaluates (l.map (action W.dyn z)) (regularizer hh U a x) t ∧
      S x = y - t ∧ (number hh U).graphBound m (S x) (ε * ‖x‖) := by
  simp_rw [← hO.product_iff, ← hW.product_iff]
  refine hc.regularized B _ (by rwa [List.length_map]) ?_
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  exact hz j

end QG.Oscillator
