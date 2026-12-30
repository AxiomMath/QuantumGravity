import QG.Approximation.GramKernels.GaussianOrbit

/-! Density in a fixed graph by symplectic Fourier inversion at the origin. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open scoped FourierTransform
open Submodule

variable {h : ℝ} {H : Hilbert} {D : Dynamics H h} {x y : H.E}
    {p : ℕ} {V : ActivePlane}

variable {n : ℕ} {ε : ℝ}

theorem inner_fourier {f : PhaseSpace n → H.E} (hf : Integrable f) (hc : Continuous f)
    (y : H.E) (w : PhaseSpace n) :
    𝓕 (fun a => ⟪y,f a⟫_ℂ) w = ⟪y,𝓕 f w⟫_ℂ := by
  rw [Real.fourier_eq',Real.fourier_eq']
  erw [← integral_inner (𝕜 := ℂ) (modulation_int (H := H) hf hc w) y]
  simp only [modulation,inner_smul_right,smul_eq_mul]

theorem fourier_span {f : PhaseSpace n → H.E} (hf : Integrable f) (hc : Continuous f) :
    f 0 ∈ (span ℂ (range (𝓕 f))).topologicalClosure := by
  rw [← orthogonal_orthogonal_eq_closure,mem_orthogonal]
  intro y hy
  let g := fun a => ⟪y,f a⟫_ℂ
  have he : 𝓕 g = 0 := by
    funext w
    rw [show 𝓕 g w = _ from inner_fourier (H := H) hf hc y w]
    exact (mem_orthogonal' _ _).mp hy _ (subset_span (mem_range_self _))
  have hi : Integrable (𝓕 g) := by rw [he]; exact integrable_zero ..
  have ht : Continuous g := continuous_const.inner hc
  have h₀ := (hf.const_inner (𝕜 := ℂ) y).fourierInv_fourier_eq hi (ht.continuousAt (x := 0))
  change 𝓕⁻ (𝓕 g) 0 = _ at h₀
  rw [he,Real.fourierInv_eq] at h₀
  simpa using h₀.symm

theorem approximate_span {X : Type} (F : X → H.E)
    (hx : x ∈ (span ℂ (range F)).topologicalClosure) (he : 0 < ε) :
    ∃ r : ℕ, ∃ (a : Fin r → X) (b : Fin r → ℂ), dist (∑ i, b i • F (a i)) x < ε := by
  classical
  obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx ε he
  obtain ⟨c,s,hs,_,hy⟩ := mem_span_iff_exists_finset_subset.mp hy
  choose u hu using fun i : s => hs i.property
  let e := (Fintype.equivFin s).symm
  refine ⟨_,fun i => u (e i),fun i => c (e i),?_⟩
  simp_rw [hu]
  rw [e.sum_comp (fun i : s => c i • i.val),Finset.sum_coe_sort s (fun i => c i • i),hy,dist_comm]
  exact hd

end QG.Approximation
