import QG.Scalar.Scattering.DatedPackets.FieldTangent

/-! Pointwise convergence of the generator product rule implies uniform
convergence along any compact portion of a tuple of continuous paths. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private fieldProductList from QG.Scalar.Scattering.Products.FieldProduct
open private fieldTangentList from QG.Scalar.Scattering.DatedPackets.FieldTangent

variable {H : Hilbert} {c : Constants} {x : Realized c} {n : ℕ}

private theorem fieldProductList_ignore (S : Sectors H) (r : ℕ) (u : Fin n → H.E)
    (i : Fin n) (w : H.E) (L : List (Fin n)) (hi : i ∉ L) :
    fieldProductList S r (Function.update u i w) L = fieldProductList S r u L := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    simp only [List.mem_cons, not_or] at hi
    rw [fieldProductList, fieldProductList, ih hi.2, Function.update_of_ne (Ne.symm hi.1)]

private theorem fieldTangentList_insertions (S : Sectors H) (r : ℕ)
    (u w : Fin n → H.E) (L : List (Fin n)) (h : L.Nodup) :
    fieldTangentList S r u w L =
      ∑ i ∈ L.toFinset, fieldProductList S r (Function.update u i (w i)) L := by
  induction L with
  | nil => simp [fieldTangentList]
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp h
    rw [fieldTangentList, ih hL, List.toFinset_cons, Finset.sum_insert (by simpa),
      fieldProductList, Function.update_self, fieldProductList_ignore S r u i _ L hi,
      add_comm, fieldMultiply_apply, map_sum, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := by rintro rfl; exact hi (List.mem_toFinset.mp hj)
    rw [fieldProductList, Function.update_of_ne hij]
    rfl

variable (S : Sectors x.H) (r : ℕ)

/-- There is one term for each possible position of the derivative. -/
theorem fieldTangent_insertions (u w : Fin n → x.H.E) (t : ℝ) :
    fieldTangent (x := x) S r u w t =
      ∑ i, fieldGroup (x := x) S r (Function.update u i (w i)) t := by
  rw [fieldTangent, fieldTangentList_insertions _ _ _ _ _ (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fieldGroup fieldProduct
  congr 1
  ext j
  by_cases hj : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hj]

/-- The norm defect for the strong product rule on a fixed window. -/
def fieldDefect (A : Op x.H) (v : Fin n → x.H.E) (t : ℝ) : x.H.E :=
  fieldTangent (x := x) S r v (fun i => Complex.I • A (v i)) t -
    Complex.I • A (fieldGroup (x := x) S r v t)

/-- The window contains the individual vectors and the entire product.
One extra count per factor is available for the generator. -/
def FieldDerivation (S : Sectors x.H) (n : ℕ) (D : ℝ) (A : Op x.H) : Prop :=
  ∀ (r : ℕ) (v : Fin n → x.H.E), (∀ i, v i ∈ orderedLow S r) →
    (∀ i, x.F.energy.P (Iic D) (v i) = v i) →
    Tendsto (fieldDefect (x := x) S (r+1) A v) (cocompact ℝ) (𝓝 0)

private theorem fieldGroup_continuous_path (w : ℝ → Fin n → x.H.E)
    (hw : ∀ i, Continuous (fun a => w a i)) (s : ℝ) :
    Tendsto (fun p : ℝ × ℝ => fieldGroup (x := x) S r (w p.2) p.1 -
      fieldGroup (x := x) S r (w s) p.1) (cocompact ℝ ×ˢ 𝓝 s) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_order.2
  refine ⟨fun a ha => .of_forall fun _ => ha.trans_le (norm_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := fieldGroup_uniform (x := x) S r (w s) (half_pos hε)
  have hv : ∀ᶠ a in 𝓝 s, ∀ i, ‖w a i - w s i‖ ≤ δ := by
    apply eventually_all.mpr
    intro i
    simpa only [dist_eq_norm] using ((hw i).continuousAt.eventually
      (Metric.closedBall_mem_nhds (w s i) hδ))
  filter_upwards [tendsto_snd.eventually hv] with p hp
  exact (h _ hp p.1).trans_lt (half_lt_self hε)

private theorem fieldDefect_near (A : Op x.H) (w : ℝ → Fin n → x.H.E)
    (hw : ∀ i, Continuous (fun a => w a i)) (s : ℝ) :
    Tendsto (fun p : ℝ × ℝ => fieldDefect (x := x) S r A (w p.2) p.1 -
      fieldDefect (x := x) S r A (w s) p.1) (cocompact ℝ ×ˢ 𝓝 s) (𝓝 0) := by
  let v (i : Fin n) (a : ℝ) := Function.update (w a) i (Complex.I • A (w a i))
  have hv (i j : Fin n) : Continuous (fun a => v i a j) := by
    by_cases h : j = i
    · subst j
      simp only [v, Function.update_self]
      exact continuous_const.smul (A.continuous.comp (hw i))
    · simp only [v, Function.update_of_ne h]
      exact hw j
  have h₁ := tendsto_finsetSum Finset.univ fun i _ =>
    fieldGroup_continuous_path (x := x) S r (v i) (hv i) s
  have h₂ := (A.continuous.tendsto 0).comp (fieldGroup_continuous_path (x := x) S r w hw s)
  have h := h₁.sub (h₂.const_smul Complex.I)
  rw [Finset.sum_const_zero, map_zero, smul_zero, sub_zero] at h
  refine h.congr fun p => ?_
  simp only [v, fieldDefect, fieldTangent_insertions, Function.comp_apply, map_sub,
    smul_sub, Finset.sum_sub_distrib]
  abel

/-- Compact path time and unbounded physical date have independent roles. -/
theorem fieldDefect_uniform {A : Op x.H} {D : ℝ}
    (hA : FieldDerivation (x := x) S n D A) (w : ℝ → Fin n → x.H.E)
    (hw : ∀ i, Continuous (fun a => w a i))
    (hl : ∀ s i, w s i ∈ orderedLow S r)
    (he : ∀ s i, x.F.energy.P (Iic D) (w s i) = w s i)
    (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in cocompact ℝ, ∀ s : ℝ, |s| ≤ d →
      ‖fieldDefect (x := x) S (r+1) A (w s) t‖ ≤ ε := by
  let G (p : ℝ × ℝ) := fieldDefect (x := x) S (r+1) A (w p.2) p.1
  have h : {p | ‖G p‖ ≤ ε} ∈ cocompact ℝ ×ˢ 𝓝ˢ (Icc (-d) d) := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun s _ => ?_
    have hp := hA r (w s) (hl s) (he s)
    have ht := (fieldDefect_near (x := x) S (r+1) A w hw s).add (hp.comp tendsto_fst)
    simp only [Function.comp_def, sub_add_cancel, add_zero] at ht
    exact ht.norm.eventually (ge_mem_nhds (by simpa using hε))
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_prod_iff.mp h
  filter_upwards [hT] with t ht s hs
  exact hTU (show (t,s) ∈ T ×ˢ U from ⟨ht, subset_of_mem_nhdsSet hU (abs_le.mp hs)⟩)

end QG.Scalar.Scattering
