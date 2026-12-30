import QG.Registration.Limit
import QG.ScalarModel.WordArray

/-! Choose a single unitary on a totally bounded family from the pairwise Gram tests. The tolerance is fixed before the source space and works at rank drops. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Registration

variable {H F : Hilbert} {ι : Type} {v : ι → H.E} {u : ι → F.E} {δ ε : ℝ}

def GramClose (δ : ℝ) (u : ι → F.E) (v : ι → H.E) : Prop :=
  ∀ i j, dist ⟪u i,u j⟫_ℂ ⟪v i,v j⟫_ℂ ≤ δ

theorem GramClose.square (h : GramClose δ u v) (i j : ι) :
    dist (u i) (u j) ^ 2 ≤ dist (v i) (v j) ^ 2 + 4 * δ := by
  have he (a b) := (Complex.abs_re_le_norm _).trans ((dist_eq_norm_sub ..).symm.trans_le (h a b))
  simp only [Complex.sub_re,abs_le] at he
  have hi := (he i i).2
  have hj := (he j j).2
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    Complex.ofReal_re] at hi hj
  rw [dist_eq_norm_sub,dist_eq_norm_sub,norm_sub_sq (𝕜 := ℂ),norm_sub_sq (𝕜 := ℂ),
    RCLike.re_to_complex,RCLike.re_to_complex]
  linarith [(he i j).1]

theorem finite_registration (hH : ¬FiniteDimensional ℂ H.E) {n : ℕ} (v : Fin n → H.E)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ {F : Hilbert}, ¬FiniteDimensional ℂ F.E → ∀ u : Fin n → F.E, GramClose δ u v →
      ∃ U : Unitary F H, ∀ i, dist (U (u i)) (v i) < ε := by
  by_contra! h
  choose E hE u hu hbad using fun j : ℕ => h (1 / (j+1)) (by positivity)
  have ht (i l) : Tendsto (fun j => ⟪u j i,u j l⟫_ℂ) atTop (𝓝 ⟪v i,v l⟫_ℂ) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun j => hu j i l) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨j,U,hU⟩ := (finiteRegistration (fun j => (E j).E) atTop inferInstance inferInstance
    inferInstance inferInstance inferInstance hE hH n u v ht ε hε).exists
  obtain ⟨i,hi⟩ := hbad j U
  exact (not_lt_of_ge hi) (by rw [dist_eq_norm_sub]; exact hU i)

theorem register_net (hH : ¬FiniteDimensional ℂ H.E) (hv : TotallyBounded (range v))
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ {F : Hilbert}, ¬FiniteDimensional ℂ F.E → ∀ u : ι → F.E, GramClose δ u v →
      ∃ U : Unitary F H, ∀ i, dist (U (u i)) (v i) < ε := by
  let η := ε/5
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨s,hs,hf,hn⟩ := Metric.finite_approx_of_totallyBounded hv η hη
  let := hf.fintype
  let e := Fintype.equivFin s
  choose a ha using fun y : s => hs y.property
  obtain ⟨ρ,hρ,hr⟩ := finite_registration hH (v ∘ a ∘ e.symm) hη
  refine ⟨min ρ (η^2),lt_min hρ (by positivity),?_⟩
  intro F hF u hu
  obtain ⟨U,hU⟩ := hr hF (u ∘ a ∘ e.symm)
    (fun i j => (hu _ _).trans (min_le_left ..))
  refine ⟨U,fun i => ?_⟩
  obtain ⟨y,hy,hi⟩ := mem_iUnion₂.mp (hn (mem_range_self i))
  let j := a ⟨y,hy⟩
  have hj : dist (U (u j)) (v j) < η := by simpa [j] using hU (e ⟨y,hy⟩)
  have hd : dist (v i) (v j) < η := by unfold j; rw [ha]; exact hi
  have hb : dist (u i) (u j) < 3 * η := by
    nlinarith [hu.square i j, min_le_right ρ (η^2), dist_nonneg (x := v i) (y := v j)]
  apply (dist_triangle4 _ (U (u j)) (v j) _).trans_lt
  rw [U.isometry.dist_eq, dist_comm (v j)]
  unfold η at hb hd hj
  linarith

end QG.Approximation
