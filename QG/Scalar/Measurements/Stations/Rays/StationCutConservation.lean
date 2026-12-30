import QG.Scalar.Measurements.Stations.Rays.StationCutList

/-! Conservation of the form and rim values on the closure of matched cut data. -/

namespace QG.Scalar.Measurements.Stations

open Set QG.ScalarModel.Null

set_option autoImplicit false

private theorem matchedFormClosure {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → E → ℝ} {g : F → F → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    {G : Set (E × F)} (h : ∀ z ∈ G, ∀ w ∈ G, g z.2 w.2 = f z.1 w.1) :
    ∀ z ∈ closure G, ∀ w ∈ closure G, g z.2 w.2 = f z.1 w.1 :=
  eqOn_closure₂ (f := fun z w : E × F => g z.2 w.2) (g := fun z w : E × F => f z.1 w.1) h
    (hg.comp (continuous_fst.snd.prodMk continuous_snd.snd))
    (hf.comp (continuous_fst.fst.prodMk continuous_snd.fst))

variable {b d : ℝ} {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    {G : Set (StationCutList d S P × StationCutList b S P)}

theorem stationCut_form_closure
    (h : ∀ z ∈ G, ∀ w ∈ G, z.2.form w.2 = z.1.form w.1) :
    ∀ z ∈ closure G, ∀ w ∈ closure G, z.2.form w.2 = z.1.form w.1 := by
  exact matchedFormClosure (StationCutList.continuous_form d S P)
    (StationCutList.continuous_form b S P) h

theorem stationCut_rim_closure
    (h : ∀ z ∈ G, ∀ i : StationCutSlot S P,
        stationCutRim b (z.2 i) = stationCutRim d (z.1 i)) :
    ∀ z ∈ closure G, ∀ i : StationCutSlot S P,
        stationCutRim b (z.2 i) = stationCutRim d (z.1 i) := by
  intro z hz i
  refine closure_minimal (fun w hw => h w hw i) ?_ hz
  exact isClosed_eq
    ((stationCutRim b).continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : StationCutSlot S P => StationCutMode b) i).comp continuous_snd))
    ((stationCutRim d).continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : StationCutSlot S P => StationCutMode d) i).comp continuous_fst))

end QG.Scalar.Measurements.Stations
