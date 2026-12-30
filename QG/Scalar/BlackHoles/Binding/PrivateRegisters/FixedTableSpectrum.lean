import QG.Spectral.Calculus

/-! Compression to a reducing projection, with zero assigned to its orthogonal
complement. The maximal compressed graph is identified on the entire space. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral
open scoped Classical Topology InnerProductSpace ENNReal

namespace QG.Scalar.Binding.FixedTableSpectrum

variable {H : Hilbert} (A : Spectrum H) (R : Op H)
  (hR : IsSelfAdjoint R) (hRR : R * R = R)
  (hcomm : ∀ U : Set ℝ, MeasurableSet U → Commute R (A.P U))

private def event (U : Set ℝ) : Op H :=
  A.P U * R + if 0 ∈ U then 1 - R else 0

private theorem event_empty : event A R ∅ = 0 := by
  have h : A.bounded (0 : ℝ → ℂ) = 0 := norm_eq_zero.mp
    (le_antisymm (boundedNorm A (bbConst 0) le_rfl (fun _ => by simp)) (norm_nonneg _))
  rw [event, ← boundedInd A MeasurableSet.empty, indEmpty, h]
  simp

private def events : Events H ℝ where
  P := event A R
  unit := by simp [event, A.unit]
  symm U hU := by
    rw [isSelfAdjoint_iff]
    have hU' := (A.symm U hU).star_eq
    by_cases h : 0 ∈ U
    · simp only [event, h, ite_true, star_add, star_mul, star_sub, star_one, hU',
        hR.star_eq, (hcomm U hU).eq]
    · simp only [event, h, ite_false, add_zero, star_mul, hU', hR.star_eq,
        (hcomm U hU).eq]
  inter U V hU hV := by
    have hcore : A.P U * R * (A.P V * R) = A.P (U ∩ V) * R := by
      rw [mul_assoc, ← mul_assoc R, (hcomm V hV).eq, mul_assoc (A.P V), hRR,
        ← mul_assoc (A.P U), ← A.inter U V hU hV]
    have h₁ : A.P U * R * (1 - R) = 0 := by
      rw [mul_assoc, mul_sub, mul_one, hRR, sub_self, mul_zero]
    have h₂ : (1 - R) * (A.P V * R) = 0 := by
      rw [sub_mul, one_mul, ← mul_assoc R, (hcomm V hV).eq,
        mul_assoc (A.P V), hRR, sub_self]
    have h₃ : (1 - R) * (1 - R) = 1 - R := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hRR, sub_self, sub_zero]
    by_cases hu : 0 ∈ U <;> by_cases hv : 0 ∈ V <;>
      simp [event, Set.mem_inter_iff, hu, hv, add_mul, mul_add, hcore, h₁, h₂, h₃]

private theorem add_events (D : ℕ → Set ℝ) (hD : ∀ n, MeasurableSet (D n))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (v : H.E) :
    HasSum (fun j => event A R (D j) v) (event A R (⋃ j, D j) v) := by
  have hzero : HasSum (fun j => if 0 ∈ D j then (1 - R : Op H) v else 0)
      (if 0 ∈ ⋃ j, D j then (1 - R : Op H) v else 0) := by
    by_cases hu : 0 ∈ ⋃ j, D j
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
      rw [ite_eq_left hu]
      convert (hasSum_single j (f := fun k =>
        if 0 ∈ D k then (1 - R : Op H) v else 0) ?_) using 1
      · exact (ite_eq_left hj).symm
      · intro k hk
        exact ite_eq_right (fun h => Set.disjoint_left.mp (hd hk) h hj)
    · rw [ite_eq_right hu]
      have h (j : ℕ) : ¬ 0 ∈ D j := fun hj => hu (Set.mem_iUnion.mpr ⟨j, hj⟩)
      simp only [h, ite_false]
      exact hasSum_zero
  have hEval (U : Set ℝ) : event A R U v =
      A.P U (R v) + if 0 ∈ U then (1 - R : Op H) v else 0 := by
    unfold event
    by_cases h : 0 ∈ U <;> simp [h, mul_apply_eq_comp]
  simpa only [hEval] using (A.add D hD hd (R v)).add hzero

include hR hRR hcomm in
private theorem law_exists (v : H.E) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ U, MeasurableSet U → μ.real U = ‖event A R U v‖ ^ 2 :=
  scalarLaw (events A R hR hRR hcomm) (event_empty A R) (add_events A R) v

private def resolution : PVM H ℝ where
  toEvents := events A R hR hRR hcomm
  add := add_events A R
  law v := (law_exists A R hR hRR hcomm v).choose
  finite v := (law_exists A R hR hRR hcomm v).choose_spec.1
  mass v := (law_exists A R hR hRR hcomm v).choose_spec.2

/-- The original table on the reducing subspace and the zero spectral
atom on its complement. -/
def spectrum : Spectrum H := (resolution A R hR hRR hcomm).spectral

theorem spectrum_cut (U : Set ℝ) :
    (spectrum A R hR hRR hcomm).P U = A.P U * R + if 0 ∈ U then 1 - R else 0 :=
  rfl

theorem spectrum_law (v : H.E) :
    (spectrum A R hR hRR hcomm).law v =
      A.law (R v) + ‖(1 - R : Op H) v‖₊ ^ 2 • Measure.dirac 0 := by
  let B := spectrum A R hR hRR hcomm
  let := B.finite v
  let := A.finite (R v)
  refine finiteMeasureExt fun U hU => ?_
  change (B.law v).real U = _
  rw [B.mass _ _ hU, spectrum_cut, measureReal_add_apply, A.mass _ _ hU, measureReal_nnreal_smul_apply, measureReal_def,
    Measure.dirac_apply' _ hU]
  have horth : ⟪A.P U (R v), (1 - R : Op H) v⟫_ℂ = 0 := by
    have hcore : R (A.P U (R v)) = A.P U (R v) := by
      change (R * (A.P U * R)) v = (A.P U * R) v
      rw [← mul_assoc, (hcomm U hU).eq, mul_assoc, hRR]
    have ha : R.adjoint = R := hR.star_eq
    change ⟪A.P U (R v), v - R v⟫_ℂ = 0
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, ha, hcore, sub_self]
  by_cases hu : 0 ∈ U
  · simp only [hu, ite_true, Set.indicator_of_mem hu, Pi.one_apply, ENNReal.toReal_one, mul_one,
      NNReal.coe_pow, coe_nnnorm, add_apply, mul_apply_eq_comp]
    simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  · simp [hu, mul_apply_eq_comp]

include hRR hcomm in
/-- A bounded spectral multiplier sends the range of a reducing projection
into the same range. -/
theorem bounded_fixes_range {f : ℝ → ℂ} (hf : IsBoundedBorel f) (u : H.E) :
    R (A.bounded f (R u)) = A.bounded f (R u) := by
  let S : Submodule ℂ H.E := (R - 1).toLinearMap.ker
  have hS := (R - 1).isClosed_ker
  have hP (U : Set ℝ) (hU : MeasurableSet U) :
      A.P U (R u) ∈ S := by
    change (R * (A.P U * R)) u - (A.P U * R) u = 0
    rw [← mul_assoc, (hcomm U hU).eq, mul_assoc, hRR, sub_self]
  have h := (fromSpectral A).repr (R u)
  apply sub_eq_zero.mp
  change A.bounded f (R u) ∈ S
  rw [boundedEval A hf]
  change h.vec f ∈ S
  -- Every cyclic indicator vector lies in the closed fixed space.
  let K : Submodule ℂ (Lp ℂ 2 (A.law (R u))) := S.comap h.iso.toLinearMap
  have hK : IsClosed (K : Set (Lp ℂ 2 (A.law (R u)))) :=
    hS.preimage h.iso.continuous
  let := A.finite (R u)
  have htotal := indTotal (A.law (R u))
  rw [totalSpan] at htotal
  have hle : (Submodule.span ℂ (Set.range fun s : Event ℝ =>
      sqRep (A.law (R u)) (ind s.val))).topologicalClosure ≤ K := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨s, rfl⟩
      change (fromSpectral A).eval (ind s.val) (R u) ∈ S
      rw [(fromSpectral A).indicator s.property]
      exact hP _ s.property
    · exact hK
  exact hle (htotal (sqRep (A.law (R u)) f))

include hRR hcomm in
/-- A projection commuting with every measurable spectral cut also commutes
with every bounded Borel multiplier. -/
theorem bounded_commutes {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute R (A.bounded f) := by
  let S : Op H := 1 - R
  have hS : S * S = S := by
    dsimp [S]
    rw [sub_mul, one_mul, mul_sub, mul_one, hRR, sub_self, sub_zero]
  have hScomm (U : Set ℝ) (hU : MeasurableSet U) : Commute S (A.P U) := by
    show (1 - R) * A.P U = A.P U * (1 - R)
    rw [sub_mul, mul_sub, one_mul, mul_one, (hcomm U hU).eq]
  show R * A.bounded f = A.bounded f * R
  apply ContinuousLinearMap.ext
  intro u
  have he : R u + S u = u := by
    change R u + (u - R u) = u
    abel
  have hz : R (A.bounded f (S u)) = 0 := by
    have h := bounded_fixes_range A S hS hScomm hf u
    change A.bounded f (S u) - R (A.bounded f (S u)) = A.bounded f (S u) at h
    exact sub_eq_self.mp h
  change R (A.bounded f u) = A.bounded f (R u)
  conv_lhs => rw [← he, map_add, map_add, bounded_fixes_range A R hRR hcomm hf, hz, add_zero]

include hRR hcomm in
/-- Reducing projections commute with the maximal table graph on its domain. -/
theorem graph_project {v w : H.E} (h : Graph A.operator v w) :
    Graph A.operator (R v) (R w) := by
  apply (graphCuts A freqMeas _ _).mpr
  have hl := ((R.continuous.tendsto w).comp ((graphCuts A freqMeas _ _).mp h))
  apply hl.congr
  intro n
  exact congrArg (fun T : Op H => T v) (bounded_commutes A R hRR hcomm (cutBB freqMeas n)).eq

private theorem bounded_cut (n : ℕ) (v : H.E) :
    (spectrum A R hR hRR hcomm).bounded (cut freq n) v = A.bounded (cut freq n) (R v) := by
  let B := spectrum A R hR hRR hcomm
  let f := cut freq n
  have hf : IsBoundedBorel f := cutBB freqMeas n
  have h0 : f 0 = 0 := by simp [f, cut, freq]
  have hdiag (u : H.E) : ⟪u, B.bounded f u⟫_ℂ = ⟪u, A.bounded f (R u)⟫_ℂ := by
    have hzero : ∫ e, f e ∂(‖(1 - R : Op H) u‖₊ ^ 2 • Measure.dirac 0) = 0 := by
      rw [integral_smul_nnreal_measure, integral_dirac, h0, smul_zero]
    have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ := by
      obtain ⟨C, hc, hC⟩ := bbBound hf
      exact Integrable.of_bound hf.1.aestronglyMeasurable C (ae_of_all _ hC)
    have hA : R (A.bounded f (R u)) = A.bounded f (R u) := by
      exact bounded_fixes_range A R hRR hcomm hf u
    have hInner : ⟪R u, A.bounded f (R u)⟫_ℂ = ⟪u, A.bounded f (R u)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, show R.adjoint = R from hR.star_eq, hA]
    let := A.finite (R u)
    change ⟪u, B.bounded f u⟫_ℂ = _
    rw [boundedDiag B hf, spectrum_law, integral_add_measure (hi _) (hi _),
      hzero, add_zero, ← hInner, boundedDiag A hf]
  have he : B.bounded f = A.bounded f * R := operatorDiag hdiag
  exact congrArg (fun T : Op H => T v) he

/-- The compressed maximal graph is the original table graph on the projected
input, including when the full vector lies outside the table domain. -/
theorem spectrum_graph (v w : H.E) :
    Graph (spectrum A R hR hRR hcomm).operator v w ↔ Graph A.operator (R v) w := by
  change Graph ((spectrum A R hR hRR hcomm).mult freq) v w ↔ Graph (A.mult freq) (R v) w
  rw [graphCuts _ freqMeas, graphCuts _ freqMeas]
  simp only [bounded_cut]

end QG.Scalar.Binding.FixedTableSpectrum
