import QG.Approximation.Symbols.Frames
import QG.Approximation.Symbols.Separable

/-! Independent real TT and scalar lists. A compactly supported TT
polarization gives disjoint witnesses even in the Schwartz topology. -/

noncomputable section
open Set Submodule Filter Topology
open scoped ContDiff
namespace QG.Approximation
open ScalarModel

def differentiate (i : Axis) : Test →L[ℝ] Test :=
  LineDeriv.lineDerivOpCLM ℝ Test (axis i)

theorem differentiate_apply (i : Axis) (f : Test) (x : Space3) :
    differentiate i f x = partialD f i x := rfl

theorem differentiate_comm (i j : Axis) (f : Test) :
    differentiate i (differentiate j f) = differentiate j (differentiate i f) := by
  ext x
  have h : Differentiable ℝ (fderiv ℝ f) :=
    (f.smooth'.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have he (a b : Axis) : differentiate a (differentiate b f) x =
      fderiv ℝ (fderiv ℝ f) x (axis a) (axis b) := by
    change fderiv ℝ (fun y => fderiv ℝ f y (axis b)) x (axis a) = _
    rw [fderiv_clm_apply (h x) (differentiableAt_const _)]
    simp
  rw [he, he]
  exact (f.smooth'.contDiffAt.isSymmSndFDerivAt
    (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)).eq _ _

/-- Symmetrized product of the transverse differential vectors
(D₁,-D₀,0) and (D₀D₂,D₁D₂,-D₀²-D₁²). -/
def polarization (f : Test) : TensorTest :=
  let d := differentiate
  let a := d 0 (d 1 (d 2 f))
  let b := d 1 (d 1 (d 2 f)) - d 0 (d 0 (d 2 f))
  let p := d 0 (d 0 f) + d 1 (d 1 f)
  ![![a+a, b, -d 1 p], ![b, -(a+a), d 0 p], ![-d 1 p, d 0 p, 0]]

theorem divergence_free (f : Test) (j : Axis) :
    ∑ i, differentiate i (polarization f i j) = 0 := by
  fin_cases j <;>
    simp [Fin.sum_univ_succ, polarization, differentiate_comm 2 1, differentiate_comm 2 0,
      differentiate_comm 1 0] <;> abel

def polarized (f : Test) : TT :=
  ⟨polarization f, subset_span (by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x
      simp [Fin.sum_univ_succ, polarization]
    · intro j x
      simp_rw [← differentiate_apply]
      simpa [Fin.sum_univ_succ] using
        congrArg (fun u : Test => u x) (divergence_free f j))⟩

def probeCenter (n : ℕ) : Space3 := (2 * (n : ℝ)) • axis 2

def localized (c : Space3) : Test :=
  let bump : ContDiffBump c := ⟨1/2, 1, by norm_num, by norm_num⟩
  let e : Space3 → ℝ := fun x => Real.exp (x 0)
  (bump.hasCompactSupport.mul_right (f' := e)).toSchwartzMap
    (bump.contDiff.mul (by unfold e; fun_prop))

theorem localized_near (m n : ℕ) :
    ⇑(localized (probeCenter m)) =ᶠ[𝓝 (probeCenter n)]
      fun x => (if m = n then (1 : ℝ) else 0) * Real.exp (x 0) := by
  let bump : ContDiffBump (probeCenter m) := ⟨1/2, 1, by norm_num, by norm_num⟩
  by_cases h : m = n
  · subst n
    filter_upwards [bump.eventuallyEq_one] with x hx
    change bump x * Real.exp (x 0) = _
    rw [ite_eq_left rfl]
    exact congrArg (fun r : ℝ => r * Real.exp (x 0)) hx
  · have hd : 1 < dist (probeCenter n) (probeCenter m) := by
      rw [dist_eq_norm, probeCenter, probeCenter, ← sub_smul, norm_smul]
      have ha : ‖axis 2‖ = 1 := by simp [axis]
      rw [ha, mul_one, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne h with he|he
      · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast he
        linarith [le_abs_self (2 * (n : ℝ) - 2 * m)]
      · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast he
        linarith [neg_le_abs (2 * (n : ℝ) - 2 * m)]
    filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hd)] with x hx
    change bump x * Real.exp (x 0) = _
    change 1 < dist x (probeCenter m) at hx
    rw [bump.zero_of_le_dist (le_of_lt hx), ite_eq_right h]

theorem derivative_near {x : Space3} {f : Test} {r : ℝ}
    (h : ⇑f =ᶠ[𝓝 x] fun y => r * Real.exp (y 0)) (i : Axis) :
    ⇑(differentiate i f) =ᶠ[𝓝 x] fun y => (r * axis i 0) * Real.exp (y 0) := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  let p : Space3 →L[ℝ] ℝ := EuclideanSpace.proj 0
  change fderiv ℝ f y (axis i) = _
  rw [hy]
  change fderiv ℝ (fun z => r * Real.exp (p z)) y (axis i) = _
  rw [((p.hasFDerivAt.exp).const_mul r).fderiv]
  simp only [smul_apply, smul_eq_mul]
  change r * (Real.exp (y 0) * axis i 0) = _
  ring

def tensorProbe (m : ℕ) : TT := polarized (localized (probeCenter m))
def scalarProbe (m : ℕ) : Test := (tensorProbe m).val 1 2

theorem probe_value (m n : ℕ) :
    scalarProbe m (probeCenter n) = if m = n then 1 else 0 := by
  have h := localized_near m n
  have h0 := (derivative_near (derivative_near (derivative_near h 0) 0) 0).eq_of_nhds
  have h1 := (derivative_near (derivative_near (derivative_near h 1) 1) 0).eq_of_nhds
  change differentiate 0 (differentiate 0 (differentiate 0 (localized (probeCenter m))) +
    differentiate 1 (differentiate 1 (localized (probeCenter m)))) (probeCenter n) = _
  rw [map_add, add_apply, h0, h1]
  simp [probeCenter, axis]

theorem scalarProbe_independent : LinearIndependent ℝ scalarProbe := by
  apply linearIndependent_iff'.mpr
  intro s g h i hi
  let ev : Test →ₗ[ℝ] ℝ :=
    { toFun := fun f => f (probeCenter i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he := congrArg ev h
  rw [map_sum, map_zero] at he
  have apply_probe (n : ℕ) : ev (scalarProbe n) = if n = i then 1 else 0 := probe_value _ _
  simpa [map_smul, apply_probe, hi] using he

theorem tensorProbe_independent : LinearIndependent ℝ tensorProbe := by
  let entry : TT →ₗ[ℝ] Test :=
    { toFun := fun f => f.val 1 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp entry scalarProbe_independent

theorem denseIndependent {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [TopologicalSpace.SeparableSpace V] (f : ℕ → V) (hf : LinearIndependent ℝ f) :
    ∃ v : ℕ → V, LinearIndependent ℝ v ∧ Dense (span ℝ (range v) : Set V) := by
  obtain ⟨d, hd, hfull⟩ := TopologicalSpace.exists_countable_dense V
  obtain ⟨b, hb, he, hi⟩ := exists_linearIndependent ℝ (d ∪ range f)
  let : Countable b := ((hd.union (countable_range _)).mono hb).to_subtype
  have : Infinite b := by
    refine ⟨fun h => ?_⟩
    have hf' : range f ⊆ ↑(span ℝ b) := by
      rw [he]
      exact subset_union_right.trans subset_span
    have : Finite ℕ := LinearIndependent.finite_of_le_span_finite f hf b hf'
    exact (Infinite.not_finite (α := ℕ)) this
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := b)
  refine ⟨Subtype.val ∘ e, hi.comp _ e.injective, ?_⟩
  rw [e.surjective.range_comp, Subtype.range_coe, he]
  exact hfull.mono (subset_union_left.trans subset_span)

theorem dense_axes : ∃ m : Modes, SplitOrtho m := by
  let : SecondCountableTopology Test := schwartz_secondCountable
  let : SecondCountableTopology TensorTest := by unfold TensorTest; infer_instance
  let : SecondCountableTopology TT :=
    (IsInducing.subtypeVal (t := (transverseTraceless : Set TensorTest))).secondCountableTopology
  obtain ⟨g, hg, dg⟩ := denseIndependent tensorProbe tensorProbe_independent
  obtain ⟨s, hs, ds⟩ := denseIndependent scalarProbe scalarProbe_independent
  obtain ⟨m, hm, _⟩ := normalizeModes ⟨g, s, hg, hs, dg, ds⟩
  exact ⟨m, hm⟩

end QG.Approximation
