import QG.Approximation.GramKernels.FourierSpan

/-! Arbitrarily accurate approximation of each regular vector in any given power by a finite sum of translates of active Gaussian averages. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open scoped FourierTransform

variable {h : ℝ} {H : Hilbert} {D : Dynamics H h} {x y : H.E}
    {p : ℕ} {V : ActivePlane}

theorem regular_sum {ι : Type} [Fintype ι] {E : Spectrum H} {y : ι → H.E}
    (hy : ∀ i, y i ∈ regularSet E) (c : ι → ℂ) :
    (∑ i, c i • y i) ∈ regularSet E :=
  fun p => ⟨_,QG.Spectral.graphSum _ c fun i => reg_graph (hy i) p⟩

theorem ActivePlane.approx (V : ActivePlane) (hs : D.S.sigma = sigma)
    (hc : ∀ x, Continuous fun z => pushLabel D z x)
    (h₀ : ∀ x, pushLabel D 0 x = x)
    (ha : SmoothActions D D.energy) (hg : ExpGrowth D)
    (hx : x ∈ regularSet D.energy) (p : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, ∃ (a : Fin r → PhaseSpace V.dim) (b : Fin r → ℂ) (u : Fin r → H.E),
      (∀ i, u i ∈ regularSet D.energy) ∧
      grade D.energy p ((∑ i, b i • V.jump D (a i) (V.average D (u i))) - x) ≤ ε := by
  have ht := fourier_span (H := H) (V.lifted_int D ha hg hx p) (V.lifted_cont D ha hx p)
  obtain ⟨r,a,b,hb⟩ := approximate_span (H := H) _ ht he
  have h₁ : V.lifted D p x 0 = applied (D.energy.power p) x := by
    simp [lifted,weightG,jump,h₀]
  refine ⟨r,fun i => frequency h (a i),b,fun i => V.jump D (-frequency h (a i)) x,
    fun i => V.jump_regular D (smooth_preserved ha) hx _,?_⟩
  have hb' := QG.Spectral.graphSum Finset.univ b fun i => V.orbit_graph D hs hc ha hg hx p (a i)
  rw [dist_eq_norm,h₁] at hb
  exact grade_le ⟨_,graphSub hb' (reg_graph hx p),hb.le⟩

end QG.Approximation
