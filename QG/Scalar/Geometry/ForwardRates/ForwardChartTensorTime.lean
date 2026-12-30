import QG.Scalar.Geometry.ForwardRates.ForwardFourNativeADM
import QG.Scalar.Geometry.ForwardRates.ForwardTensorWordTime

/-! Tested time slopes of the commuted tensor rows on the accepted chart. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem forward_tensor_component_weakSlope
    {U : ℝ → TensorL2} {D : TensorL2} {t : ℝ}
    (h : RadialForwardWeakSlope U D t) (i j : Axis) :
    RadialForwardWeakSlope (fun s => U s (i,j)) (D (i,j)) t := by
  let P : TensorL2 →L[ℝ] QG.Approximation.RealL2 :=
    PiLp.proj 2 (fun _ : Axis × Axis => QG.Approximation.RealL2) (i,j)
  obtain ⟨C,hC,hSlope⟩ := h.bounded
  refine ⟨fun W => h.tested (W ∘L P), C,hC,?_⟩
  filter_upwards [hSlope] with s hs
  have hProj : slope (fun r => U r (i,j)) t s = slope U t s (i,j) := by
    change slope (fun r => P (U r)) t s = P (slope U t s)
    simp only [slope_def_module, map_smul, map_sub]
  rw [hProj]
  exact (PiLp.norm_apply_le _ _).trans hs

/-- Nearby uniform native tensor bounds supply the weak slope on the actual
slab. At the fixed date the projected rate is the completed chart row. -/
theorem radial_forward_slab_tensor_word_slope_of_chart
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {y f : ℝ → Amp} {d : ℝ} {solve : Solver} (hSlab : slab I y d f solve)
    {C : ℝ} (hBound : ∀ᶠ s in 𝓝 t, PhaseFourNativeTensorBound C (f s) (solve s (f s)))
    {V : RadialEnergySlot 3 → QG.Approximation.RealL2}
    (hRead : PhaseFourNativeADMRows V (f t) (solve t (f t)))
    (l : Σ m : Fin 4, Fin m.val → Axis) (i j : Axis) (b : Option Axis) :
    RadialForwardWeakSlope (fun s => radialRawProfileCLM ((l,tt i j),b) (coordinates 3 (f s)))
      (V ((l,tt i j),b)) t := by
  have hLocal : {s | s ∈ I ∧ PhaseFourNativeTensorBound C (f s) (solve s (f s))} ∈ 𝓝 t := by
    filter_upwards [hI.mem_nhds ht, hBound] with s hs hRate
    exact ⟨hs,hRate⟩
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hLocal
  let K := Icc (t-ε/2) (t+ε/2)
  have hNear : K ⊆ ball t ε := by
    intro s hs
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hK : K ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hKI : K ⊆ I := fun _ hs => (hBall (hNear hs)).1
  have hB (s : ℝ) (hs : s ∈ K) : PhaseFourNativeTensorBound C (f s) (solve s (f s)) :=
    (hBall (hNear hs)).2
  have hC : 0 ≤ C := lpNorm_nonneg.trans ((hB t (mem_of_mem_nhds hK) l i j).1.2)
  have hLen : (List.ofFn l.2).length ≤ 3 := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt
  let U (b : Option Axis) (s : ℝ) : TensorL2 := WithLp.toLp 2 fun p =>
    radialRawProfileCLM ((l,tt p.1 p.2),b) (coordinates 3 (f s))
  have hU (b : Option Axis) (s : ℝ) (hs : s ∈ K) (p q : Axis) :
      ⇑(U b s (p,q)) =ᵐ[volume] rawRadialProfile (f s) ((l,tt p q),b) :=
    radial_raw_profile_clm_ae (hSlab.2 s (hKI hs)).1.1 ((l,tt p q),b)
  cases b with
  | none =>
    have h := radial_forward_slab_tensor_momentum_word_slope hI isCompact_Icc
      (convex_Icc _ _) hKI hK hSlab (List.ofFn l.2) hLen hC
      (fun s hs p q => (hB s hs l p q).1) (U none) (hU none)
    obtain ⟨_,hV⟩ := (hRead l).2.1
    rw [hV i j]
    exact forward_tensor_component_weakSlope h i j
  | some k =>
    have h := radial_forward_slab_tensor_metric_word_slope hI isCompact_Icc
      (convex_Icc _ _) hKI hK hSlab k (List.ofFn l.2) hLen hC
      (fun s hs p q => (hB s hs l p q).2 k) (U (some k)) (hU (some k))
    obtain ⟨_,hV⟩ := (hRead l).2.2 k
    rw [hV i j]
    exact forward_tensor_component_weakSlope h i j

end QG.Scalar.Geometry.Dirichlet
