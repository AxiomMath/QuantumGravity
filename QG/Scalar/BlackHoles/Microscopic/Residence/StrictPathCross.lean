import QG.Scalar.BlackHoles.Microscopic.Residence.StrictPathMoments

/-! Interference between strict paths driven by the same mixer tuple. -/

noncomputable section

open MeasureTheory
open scoped Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Microscopic.StrictMixerPath

variable {Level : Type*} [Preorder Level]
variable {Edge : Level → Level → Type*} {dimension : Level → ℕ}
variable (A : ∀ s t, Edge s t → Matrix (Fin (dimension t)) (Fin (dimension s)) ℂ)

/-- The sources of a strict path, each used once. -/
def sources {start finish : Level} (path : StrictMixerPath Edge start finish) : Finset Level :=
  match path with
  | .nil => ∅
  | .snoc (s := s) prior _ _ => insert s (sources prior)

theorem endpoint_lt_of_mem_sources {start finish r : Level} (path : StrictMixerPath Edge start finish)
    (hr : r ∈ sources path) : finish < r := by
  induction path with
  | nil => simp [sources] at hr
  | @snoc s t prior h edge ih =>
    rw [sources, Finset.mem_insert] at hr
    rcases hr with rfl | hr
    · exact h
    · exact h.trans (ih hr)

private def sourceFlip (r : Level) : MixerTuple dimension :=
  Function.update 1 r ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩

omit [Preorder Level] in
private theorem sourceFlip_mul_apply_ne (r j : Level) (hj : j ≠ r) (u : MixerTuple dimension) :
    (sourceFlip (dimension := dimension) r * u) j = u j := by
  change Function.update (1 : MixerTuple dimension) r _ j * u j = _
  rw [Function.update_of_ne hj]
  exact one_mul _

omit [Preorder Level] in
private theorem sourceFlip_mul_val (r : Level) (u : MixerTuple dimension) :
    ((sourceFlip (dimension := dimension) r * u) r).val = -(u r).val := by
  change ((Function.update (1 : MixerTuple dimension) r _) r * u r).val = _
  rw [Function.update_self, Matrix.UnitaryGroup.mul_val]
  change -(1 : Matrix (Fin (dimension r)) (Fin (dimension r)) ℂ) * (u r).val = _
  rw [Matrix.neg_mul, Matrix.one_mul]

private theorem amplitude_flip {start finish : Level} (path : StrictMixerPath Edge start finish)
    (r : Level) (u : MixerTuple dimension) :
    amplitude A path (sourceFlip r * u) =
      if r ∈ sources path then -amplitude A path u else amplitude A path u := by
  induction path with
  | nil => simp [sources, amplitude]
  | @snoc s t prior h edge ih =>
    by_cases hsr : s = r
    · subst r
      have hnot : s ∉ sources prior := fun hs => (lt_irrefl s) (endpoint_lt_of_mem_sources prior hs)
      simp only [amplitude, sourceFlip_mul_val, ih, hnot, ite_false, sources,
        Finset.mem_insert_self, ite_true, Matrix.mul_neg, Matrix.neg_mul]
    · simp only [amplitude, sourceFlip_mul_apply_ne _ _ hsr, sources, Finset.mem_insert,
        Ne.symm hsr, false_or, ih]
      split <;> simp only [Matrix.mul_neg]

/-- If exactly one path uses a given source, multiplying that source mixer
by `-1` kills the cross term on normalized product Haar measure. -/
theorem integral_cross_eq_zero_of_mem_sources [Fintype Level] {start finish : Level}
    (p q : StrictMixerPath Edge start finish) (r : Level)
    (hp : r ∈ sources p) (hq : r ∉ sources q)
    (ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ) :
    (∫ u, Matrix.trace (amplitude A p u * ρ * (amplitude A q u)ᴴ) ∂mixerTupleHaar dimension) = 0 := by
  apply mixerTupleHaar_integral_cross_eq_zero _ (sourceFlip r)
  intro u
  simp only [amplitude_flip, hp, hq, ite_true, ite_false, Matrix.neg_mul, Matrix.trace_neg]

private theorem trace_last_edge_pair {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (V W : Matrix k m ℂ) (U : Matrix m m ℂ) (K L : Matrix m n ℂ) (ρ : Matrix n n ℂ) :
    Matrix.trace (V * U * K * ρ * (W * U * L)ᴴ) =
      Matrix.trace (Uᴴ * (Wᴴ * V) * U * (K * ρ * Lᴴ)) := by
  simp only [Matrix.conjTranspose_mul]
  rw [show V * U * K * ρ * (Lᴴ * (Uᴴ * Wᴴ)) =
    V * (U * K * ρ * Lᴴ * Uᴴ * Wᴴ) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  rw [show U * K * ρ * Lᴴ * Uᴴ * Wᴴ * V =
    (U * (K * ρ * Lᴴ)) * (Uᴴ * (Wᴴ * V)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Integrate the last common source before the two prefixes. This holds
even when the two prefixes have passed through different sources. -/
theorem integral_trace_snoc_pair [Fintype Level] {start s t : Level}
    (p q : StrictMixerPath Edge start s) (h : t < s) (e f : Edge s t)
    (ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ) :
    (∫ u, Matrix.trace (amplitude A (.snoc p h e) u * ρ * (amplitude A (.snoc q h f) u)ᴴ)
      ∂mixerTupleHaar dimension) =
        (Matrix.trace ((A s t f)ᴴ * A s t e) / (dimension s : ℂ)) *
          ∫ u, Matrix.trace (amplitude A p u * ρ * (amplitude A q u)ᴴ) ∂mixerTupleHaar dimension := by
  let g (u : MixerTuple dimension) :=
    Matrix.trace (amplitude A (.snoc p h e) u * ρ * (amplitude A (.snoc q h f) u)ᴴ)
  have hc : Continuous g :=
    (((continuous_amplitude A (.snoc p h e)).matrix_mul continuous_const).matrix_mul
      (continuous_amplitude A (.snoc q h f)).matrix_conjTranspose).matrix_trace
  change (∫ u, g u ∂mixerTupleHaar dimension) = _
  rw [mixerTupleHaar_integral_update hc s, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [g, amplitude, Function.update_self, amplitude_update_of_le A p le_rfl,
    amplitude_update_of_le A q le_rfl, trace_last_edge_pair]
  exact mixerHaarTrace_mean ((A s t f)ᴴ * A s t e) (amplitude A p z * ρ * (amplitude A q z)ᴴ)

/-- Distinct strict paths with the same entry and exit have zero mean
interference. The word hypothesis is the Hilbert–Schmidt orthogonality
of different contact columns with the same source and target. -/
theorem integral_cross_eq_zero [Fintype Level] {start finish : Level}
    (horth : ∀ s t (e f : Edge s t), e ≠ f → Matrix.trace ((A s t f)ᴴ * A s t e) = 0)
    (p q : StrictMixerPath Edge start finish) (hne : p ≠ q)
    (ρ : Matrix (Fin (dimension start)) (Fin (dimension start)) ℂ) :
    (∫ u, Matrix.trace (amplitude A p u * ρ * (amplitude A q u)ᴴ) ∂mixerTupleHaar dimension) = 0 := by
  by_cases hs : sources p = sources q
  · induction p with
    | nil =>
      cases q with
      | nil => exact (hne rfl).elim
      | @snoc s t prior h edge =>
        have hmem : s ∈ sources (.snoc prior h edge) := Finset.mem_insert_self _ _
        rw [← hs] at hmem
        exact (Finset.notMem_empty s hmem).elim
    | @snoc s t p h e ih =>
      cases q with
      | nil =>
        have hmem : s ∈ sources (.snoc p h e) := Finset.mem_insert_self _ _
        rw [hs] at hmem
        exact (Finset.notMem_empty s hmem).elim
      | @snoc s' _ q h' f =>
        have hss : s = s' := by
          by_contra hdiff
          have hp' : s' ∈ sources (.snoc p h e) := hs ▸ Finset.mem_insert_self _ _
          have hq' : s ∈ sources (.snoc q h' f) := hs ▸ Finset.mem_insert_self _ _
          have hp : s' ∈ sources p := Finset.mem_of_mem_insert_of_ne hp' (Ne.symm hdiff)
          have hq : s ∈ sources q := Finset.mem_of_mem_insert_of_ne hq' hdiff
          exact (lt_asymm (endpoint_lt_of_mem_sources p hp)) (endpoint_lt_of_mem_sources q hq)
        subst s'
        rw [integral_trace_snoc_pair A p q h e f ρ]
        by_cases hef : e = f
        · subst f
          have hprior : sources p = sources q := by
            ext r
            by_cases hr : r = s
            · subst r
              exact iff_of_false (fun hr => lt_irrefl s (endpoint_lt_of_mem_sources p hr))
                (fun hr => lt_irrefl s (endpoint_lt_of_mem_sources q hr))
            · simpa only [sources, Finset.mem_insert, hr, false_or] using (Finset.ext_iff.mp hs r)
          have hneq : p ≠ q := fun hpq => hne (hpq ▸ rfl)
          rw [ih q hneq hprior, mul_zero]
        · rw [horth s t e f hef, zero_div, zero_mul]
  · by_cases hp : sources p ⊆ sources q
    · obtain ⟨r, hq, hr⟩ := Finset.not_subset.mp (fun hq => hs (Finset.Subset.antisymm hp hq))
      apply mixerTupleHaar_integral_cross_eq_zero _ (sourceFlip r)
      intro u
      simp only [amplitude_flip, hr, hq, ite_false, ite_true, Matrix.conjTranspose_neg, Matrix.mul_neg,
        Matrix.trace_neg]
    · obtain ⟨r, hr, hq⟩ := Finset.not_subset.mp hp
      exact integral_cross_eq_zero_of_mem_sources A p q r hr hq ρ

end QG.Scalar.Microscopic.StrictMixerPath
