import QG.Oscillator.FieldCore
import QG.Oscillator.NumberScale
import QG.Oscillator.DisplacedDomain
import QG.Oscillator.WordBounds

/-! The field maps the next number domain into the current one. -/

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace QG.Oscillator

open ScalarModel Spectral

variable {n g s : ℕ} {H : Hilbert} {hbar : ℝ}

private theorem fieldPoly_bound (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q p : Coord n) (r : CorePoly n),
      ‖core hh U (weight hh U (powerWeight k) (fieldPoly hbar q p r))‖ ≤
        C * (‖q‖ + ‖p‖) * ‖core hh U (weight hh U (powerWeight (k+1)) r)‖ := by
  let L : ℝ := 2 * scale hbar * 2^(2*k)
  let C : ℝ := ((n : ℝ) + 1) * (L / hbar)
  have hL : 0 < L := by dsimp [L]; have := scale_pos hh; positivity
  refine ⟨C, by dsimp only [C]; positivity, fun q p r => ?_⟩
  let y := ‖core hh U (weight hh U (powerWeight (k+1)) r)‖
  have hcan (v : Variable n) :
      ‖core hh U (weight hh U (powerWeight k) (polyOp hbar v r))‖ ≤ L * y := by
    have h := polyOp_bound hh U (2*k) v r
    rw [halfWeight_even] at h
    have hm := halfWeight_mono_norm hh U (show 2*k+1 ≤ 2*(k+1) by omega) r
    rw [halfWeight_even] at hm
    exact h.trans (mul_le_mul_of_nonneg_left hm hL.le)
  have hcoeff (x : Coord n) (i : Fin n) : ‖((x i / hbar : ℝ) : ℂ)‖ ≤ ‖x‖ / hbar := by
    rw [Complex.norm_real, norm_div, Real.norm_of_nonneg hh.le]
    exact div_le_div_of_nonneg_right (PiLp.norm_apply_le x i) hh.le
  let M := (‖p‖ / hbar) * (L * y) + (‖q‖ / hbar) * (L * y)
  simp only [fieldPoly, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sum, map_sub, map_smul]
  refine (norm_sum_le_of_le Finset.univ (n := fun _ => M) ?_).trans ?_
  · intro i _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    exact add_le_add
      (mul_le_mul (hcoeff p i) (hcan (.inl i)) (norm_nonneg _) (by positivity))
      (mul_le_mul (hcoeff q i) (hcan (.inr i)) (norm_nonneg _) (by positivity))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (n : ℝ) * M ≤ C * (‖q‖ + ‖p‖) * y
    have hM : 0 ≤ M := by dsimp [M, y]; positivity
    calc
      _ ≤ ((n : ℝ) + 1) * M := mul_le_mul_of_nonneg_right (by linarith) hM
      _ = _ := by dsimp [M, C]; ring

private theorem core_norm_le_weight (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (k : ℕ) (r : CorePoly n) :
    ‖core hh U r‖ ≤ ‖core hh U (weight hh U (powerWeight k) r)‖ := by
  have h := halfWeight_mono_norm hh U (Nat.zero_le (2*k)) r
  have hz : halfWeight (n := n) 0 = fun _ => 1 := by funext m; simp [halfWeight]
  rw [halfWeight_even, hz, weight_one, Module.End.one_apply] at h
  exact h

private theorem linear_image_cauchy {P : Type*} [AddCommGroup P] [Module ℂ P]
    (a b : P →ₗ[ℂ] H.E) (C : ℝ) (hb : ∀ r, ‖b r‖ ≤ C * ‖a r‖)
    (r : ℕ → P) (ha : CauchySeq fun j => a (r j)) :
    CauchySeq fun j => b (r j) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at ha ⊢
  refine squeeze_zero (g := fun j => C * dist (a (r j.1)) (a (r j.2)))
    (fun _ => dist_nonneg) (fun j => ?_) ?_
  · simpa only [map_sub, dist_eq_norm] using hb (r j.1 - r j.2)
  · simpa only [mul_zero] using ha.const_mul C

variable (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

private theorem field_seq (k : ℕ) (z : Label) (r : ℕ → CorePoly (g+s)) {v y : H.E}
    (hv : Tendsto (fun j => core hh U (r j)) atTop (𝓝 v))
    (hy : Tendsto (fun j => core hh U (weight hh U (powerWeight (k+1)) (r j))) atTop (𝓝 y))
    {C : ℝ} (hb : ∀ u : CorePoly (g+s),
      ‖core hh U (weight hh U (powerWeight k)
        (fieldPoly hbar (B.project z.1) (B.project z.2) u))‖ ≤
        C * ‖core hh U (weight hh U (powerWeight (k+1)) u)‖) :
    ∃ w t, Graph (fields hh B U z).operator v w ∧ Graph (numberOp hh U k) w t ∧
      Tendsto (fun j => core hh U (fieldPoly hbar (B.project z.1) (B.project z.2) (r j)))
        atTop (𝓝 w) ∧ ‖t‖ ≤ C * ‖y‖ := by
  let F := fieldPoly hbar (B.project z.1) (B.project z.2)
  let a := (core hh U).comp (weight hh U (powerWeight (k+1)))
  let b := (core hh U).comp F
  let d := (core hh U).comp ((weight hh U (powerWeight k)).comp F)
  have hb₀ (u : CorePoly (g+s)) : ‖b u‖ ≤ C * ‖a u‖ :=
    (core_norm_le_weight hh U k (F u)).trans (hb u)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (linear_image_cauchy a b C hb₀ r hy.cauchySeq)
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete
    (linear_image_cauchy a d C hb r hy.cauchySeq)
  have hclosed : (fields hh B U z).operator.IsClosed :=
    multClosed _ Recognition.freqMeas
  refine ⟨w, t, Recognition.graphMem.mpr ?_, Recognition.graphMem.mpr ?_, hw, ?_⟩
  · exact IsClosed.mem_of_tendsto hclosed (hv.prodMk_nhds hw)
      (.of_forall fun j => Recognition.graphMem.mp (field_core hh B U z (r j)))
  · exact IsClosed.mem_of_tendsto (numberOp_closed hh U k) (hw.prodMk_nhds ht)
      (.of_forall fun j => Recognition.graphMem.mp (numberOp_poly hh U k (F (r j))))
  · exact le_of_tendsto_of_tendsto' ht.norm (hy.norm.const_mul C) fun j => hb (r j)

private theorem number_approx (k : ℕ) {v y : H.E} (h : Graph (numberOp hh U k) v y) :
    ∃ r : ℕ → CorePoly (g+s), Tendsto (fun j => core hh U (r j)) atTop (𝓝 v) ∧
      Tendsto (fun j => core hh U (weight hh U (powerWeight k) (r j))) atTop (𝓝 y) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp ((numberOp_core hh U k v y).mp h)
  choose r hr using fun j => Set.mem_range.mp (hu j)
  have hlim' := hlim.congr fun j => (hr j).symm
  exact ⟨r, (continuous_fst.tendsto _).comp hlim', (continuous_snd.tendsto _).comp hlim'⟩

/-- Each field consumes at most one integer number weight on the maximal domains. -/
theorem field_number_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Label) v y, Graph (numberOp hh U (k+1)) v y →
      ∃ w t, Graph (fields hh B U z).operator v w ∧ Graph (numberOp hh U k) w t ∧
        ‖t‖ ≤ C * (‖B.project z.1‖ + ‖B.project z.2‖) * ‖y‖ := by
  obtain ⟨C, hC, hbound⟩ := fieldPoly_bound hh U k
  refine ⟨C, hC, fun z v y h => ?_⟩
  obtain ⟨r, hv, hy⟩ := number_approx hh U (k+1) h
  obtain ⟨w, t, hw, ht, _, hnorm⟩ := field_seq hh B U k z r hv hy
    (hbound (B.project z.1) (B.project z.2))
  exact ⟨w, t, hw, ht, hnorm⟩

private theorem fieldPoly_label_sub (B : Resolution g s) (z z' : Label) :
    fieldPoly hbar (B.project (z-z').1) (B.project (z-z').2) =
      fieldPoly hbar (B.project z.1) (B.project z.2) -
        fieldPoly hbar (B.project z'.1) (B.project z'.2) := by
  have hp (u v : Slice) : B.project (u - v) = B.project u - B.project v := by
    rw [sub_eq_add_neg, project_add, project_neg, sub_eq_add_neg]
  simp only [fieldPoly, Prod.fst_sub, Prod.snd_sub, hp, PiLp.sub_apply, sub_div,
    Complex.ofReal_sub, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply LinearMap.ext
  intro r
  simp only [LinearMap.sub_apply, LinearMap.smul_apply]
  module

/-- The Stone fields subtract according to their labels on the first number domain. -/
theorem field_sub (z z' : Label) {v w w' : H.E}
    (hv : v ∈ (numberOp hh U 1).domain) (h : Graph (fields hh B U z).operator v w)
    (h' : Graph (fields hh B U z').operator v w') :
    Graph (fields hh B U (z-z')).operator v (w-w') := by
  obtain ⟨y, hy⟩ := graphExists.mp hv
  obtain ⟨r, hr, hry⟩ := number_approx hh U 1 hy
  obtain ⟨C, _, hC⟩ := fieldPoly_bound hh U 0
  have hlim (a : Label) : ∃ b, Graph (fields hh B U a).operator v b ∧
      Tendsto (fun j => core hh U (fieldPoly hbar (B.project a.1) (B.project a.2) (r j)))
        atTop (𝓝 b) := by
    obtain ⟨b, _, hb, _, hb', _⟩ := field_seq hh B U 0 a r hr hry
      (hC (B.project a.1) (B.project a.2))
    exact ⟨b, hb, hb'⟩
  obtain ⟨b, hb, lb⟩ := hlim z
  obtain ⟨b', hb', lb'⟩ := hlim z'
  obtain ⟨d, hd, ld⟩ := hlim (z-z')
  have lsub : Tendsto
      (fun j => core hh U (fieldPoly hbar (B.project (z-z').1) (B.project (z-z').2) (r j)))
      atTop (𝓝 (b-b')) := (lb.sub lb').congr fun j => by
    rw [fieldPoly_label_sub, LinearMap.sub_apply, map_sub]
  have he : d = b - b' := tendsto_nhds_unique ld lsub
  rwa [he, graphUnique hb h, graphUnique hb' h'] at hd

end QG.Oscillator
