import QG.Cutoffs.ShapeScale

/-! Identification of a suffix graph with both the resolution and
the labels moving. Freeze the frame only after projecting the label. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs.PaddedData
open ScalarModel Construction Oscillator Spectral Recognition QG.Geometry QG.Approximation

variable {c : Constants} {F : WeightedAxes} {C : Chart c} {b : Series}
    {hp : ∀ a, PlaneBounds C (liftLinear (F.basis a))}
    {q : Degrees} {r : References (F.plan C b hp)}
    (D : PaddedData (F.plan C b hp) q r)
    (A : Counts) (j : ℕ)

variable {ι : Type} {f : Filter ι} {θ : ι → Shapes j} {θ₀ : Shapes j}

theorem projectContinuous {Z : Type} [TopologicalSpace Z] {g s : ℕ} {B : Z → Resolution g s}
    (hc : ∀ i, Continuous (fun t => (B t).frame i)) {x : Z → Slice} (hx : Continuous x) :
    Continuous fun t => (B t).project (x t) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (g+s) => ℝ)).comp (continuous_pi fun i => ?_)
  change Continuous fun t => flat ((B t).frame i) (x t)
  simp_rw [flat_eq_inner]
  exact (inL2.continuous.comp (hc i)).inner (𝕜 := ℝ) (inL2.continuous.comp hx)

theorem frameLimit {z : ι → Label} {z₀ : Label}
    (hθ : Tendsto θ f (𝓝 θ₀)) (hz : Tendsto z f (𝓝 z₀)) (B : Resolution A.g A.s) :
    Tendsto (fun i => inFrame B (F.basis (shapeSite A (θ i))) (z i)) f
      (𝓝 (inFrame B (F.basis (shapeSite A θ₀)) z₀)) := by
  have hc (i) : Continuous fun t : Shapes j × Label => (F.basis (shapeSite A t.1)).frame i :=
    (continuousFrame F A j i).comp continuous_fst
  have ht := (projectContinuous hc continuous_snd.fst).prodMk
    (projectContinuous hc continuous_snd.snd)
  have h : Continuous (fun t : Shapes j × Label =>
      inFrame B (F.basis (shapeSite A t.1)) t.2) :=
    (liftLinear B).continuous_of_finiteDimensional.comp ht
  have ht' := (h.tendsto (θ₀,z₀)).comp (hθ.prodMk_nhds hz)
  exact ht'

set_option maxHeartbeats 360000 in
theorem movingStep [f.NeBot] {n : ℕ} (u : Mark n) {m : ι → ℕ × Wall}
    (hm : Tendsto m f (shapeTail A j b)) (hθ : Tendsto θ f (𝓝 θ₀))
    {K : Set (Sample n)} (hK : IsCompact K) {z : ι → K} {z₀ : K} (hz : Tendsto z f (𝓝 z₀))
    {x y : ι → (axesSpace A).E} {v w : (axesSpace A).E} {M : ℝ}
    (hx : Tendsto x f (𝓝 v)) (hy : Tendsto y f (𝓝 w))
    (hM : ∀ᶠ i in f, (number c.quantum (axesMap A)).graphBound 1 (x i) M)
    (hg : ∀ᶠ i in f, Graph (action (D.law A j (θ i) (some (m i))).dyn (z i) u) (x i) (y i)) :
    Graph (action (D.law A j θ₀ none).dyn z₀ u) v w := by
  let L := D.law A j θ₀ none
  let S := fun i => D.law A j (θ i) (some (m i))
  let B : Resolution A.g A.s := F.basis (shapeSite A θ₀)
  have h := D.raw A j
  have pair := hm.prodMk hθ
  have joint := (h.joint θ₀).resolvents (B := L) (h.graph θ₀)
  have hr (t : (axesSpace A).E) : Tendsto (fun i => resolvent (S i) t) f (𝓝 (resolvent L t)) := by
    have hs := (joint t).comp pair
    exact hs
  have hb : Tendsto (fun i => (S i).bottom) f (𝓝 L.bottom) := by
    have hs := (h.moving.2 θ₀).comp pair
    exact hs
  have ht : Tendsto (fun i => (z i).val) f (𝓝 z₀.val) :=
    (continuous_subtype_val.tendsto z₀).comp hz
  have hl (i : Fin n) : Tendsto (fun t => labelAt (z t) i) f (𝓝 (labelAt z₀ i)) := by
    have hc : Continuous fun t : Sample n => labelAt t i := by unfold labelAt; fun_prop
    have hs := (hc.tendsto z₀.val).comp ht
    exact hs
  have hf (φ : Shapes j) (l : Level) (v : Label) :
      ((D.law A j φ l).dyn.field v).operator =
        (fields c.quantum (F.basis (shapeSite A φ)) (axesMap A) v).operator :=
    siteField D.direct.regulator (shapeSite A φ) l v
  have hfield {g : ι → Label} {g₀ : Label} (hu : Tendsto g f (𝓝 g₀))
      (he : ∀ᶠ i in f, Graph ((S i).dyn.field (g i)).operator (x i) (y i)) :
      Graph (L.dyn.field g₀).operator v w := by
    simp only [S,L,hf] at he ⊢
    have hu' := frameLimit (F := F) A j hθ hu B
    have he' : ∀ᶠ i in f, Graph (fields c.quantum B (axesMap A)
        (inFrame B (F.basis (shapeSite A (θ i))) (g i))).operator (x i) (y i) := by
      filter_upwards [he] with i hi
      erw [frameField c.quantum (axesMap A) B]
      exact hi
    have ha := movingField c.quantum B (axesMap A) hu' hx hy hM he'
    erw [frameField c.quantum (axesMap A) B] at ha
    exact ha
  cases u with
  | energy => exact shiftedGraphLimit hr hb hg hx hy
  | heat i =>
    apply (everywhereGraph _).mpr
    have hs := boundedContinuousMoving (subtractedStrong L hr hb) hK
      (f := fun p => flightFactor (p.1 i).2.2 c.hbar (p.2 i))
      (by unfold Function.uncurry flightFactor; fun_prop) zero_le_one
      (fun p _ => flightBound (p.1 i).2.2 c.hbar (p.2 i)) hz hx
    exact tendsto_nhds_unique (hs.congr' (hg.mono fun _ hi => (everywhereGraph _).mp hi)) hy
  | disp i =>
    have hd (φ : Shapes j) (l : Level) (z : Label) :
        (D.law A j φ l).dyn.S.act (.disp z) =
          disp c.quantum B (axesMap A) (inFrame B (F.basis (shapeSite A φ)) z) := by
      trans disp c.quantum (F.basis (shapeSite A φ)) (axesMap A) z
      · exact siteDisp D.direct.regulator (shapeSite A φ) l z
      have he := frameDisp c.quantum (axesMap A) B (F.basis (shapeSite A φ)) z 1
      simp only [one_smul] at he
      exact he.symm
    simp only [action,everywhereGraph,hd] at hg ⊢
    have hs := ((continuous_disp c.quantum B (axesMap A)).tendsto _).comp
      ((frameLimit (F := F) A j hθ (hl i) B).prodMk_nhds hx)
    exact tendsto_nhds_unique (hs.congr' hg) hy
  | gen i => exact hfield (hl i) hg
  | dir i =>
    have hc : Continuous fun z : Sample n => (z.1 i).2.1 := by fun_prop
    exact hfield ((hc.tendsto _).comp ht) hg

end QG.Cutoffs.PaddedData
