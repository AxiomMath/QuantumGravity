import QG.Scalar.Geometry.MassVariation.MassRayStrongLiftGerm
import QG.Scalar.Geometry.Flow.JointCalculus

/-! Joint evaluation in the unweighted Dirichlet spaces of the strong
continuation inverse. -/

noncomputable section
open Filter Set Metric
open scoped Topology ContDiff BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.Calibration

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 240000

private def scalarProjection {s t : ℕ} (φ : Orders t → Orders s) :
    ScalarCompletion s →L[ℝ] Jets t :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun a => PiLp.proj 2 (fun _ : Orders s => TensorL2)
      (𝕜 := ℝ) (φ a)) ∘L (scalarSpace s).subtypeL

private theorem scalarProjection_test_mem {s t : ℕ} (φ : Orders t → Orders s)
    (D : Test → Test) (hD : ∀ f a, scalarProjection φ (includeScalar s f) a =
      scalarJets t (D f) a) (u : ScalarCompletion s) : scalarProjection φ u ∈ scalarSpace t := by
  refine (dense_scalar s).induction_on u
    ((Submodule.isClosed_topologicalClosure _).preimage (scalarProjection φ).continuous) ?_
  intro f
  have he : scalarProjection φ (includeScalar s f) = scalarJets t (D f) := PiLp.ext (hD f)
  rw [he]
  exact Submodule.le_topologicalClosure _ ⟨D f, rfl⟩

private def restrictOrder {s t : ℕ} (h : t ≤ s) (a : Orders t) : Orders s :=
  ⟨⟨a.1.val, by have := a.1.isLt; omega⟩, a.2⟩

private theorem restrictOrder_test {s t : ℕ} (h : t ≤ s) :
    ∀ f a, scalarProjection (restrictOrder h) (includeScalar s f) a = scalarJets t f a :=
  fun _ _ => rfl

def dirichletForget {s t : ℕ} (h : t ≤ s) : ScalarCompletion s →L[ℝ] ScalarCompletion t :=
  (scalarProjection (restrictOrder h)).codRestrict _
    (scalarProjection_test_mem (restrictOrder h) id (restrictOrder_test h))

@[simp] theorem dirichletForget_test {s t : ℕ} (h : t ≤ s) (f : Test) :
    dirichletForget h (includeScalar s f) = includeScalar t f := by
  apply Subtype.ext
  rfl

private def appendOrder (s : ℕ) (i : Axis) (a : Orders s) : Orders (s+1) :=
  ⟨⟨a.1.val+1, by have := a.1.isLt; omega⟩, Fin.snoc a.2 i⟩

private theorem appendOrder_test (s : ℕ) (i : Axis) :
    ∀ f a, scalarProjection (appendOrder s i) (includeScalar (s+1) f) a =
      scalarJets s (testD i f) a := by
  intro f a
  change scalarGradient (testDerivatives (List.ofFn (Fin.snoc a.2 i)) f) =
    scalarGradient (testDerivatives (List.ofFn a.2) (testD i f))
  rw [List.ofFn_succ' (Fin.snoc a.2 i)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, testDerivatives_append]
  rfl

def dirichletDeriv (s : ℕ) (i : Axis) : ScalarCompletion (s+1) →L[ℝ] ScalarCompletion s :=
  (scalarProjection (appendOrder s i)).codRestrict _
    (scalarProjection_test_mem (appendOrder s i) (testD i) (appendOrder_test s i))

@[simp] theorem dirichletDeriv_test (s : ℕ) (i : Axis) (f : Test) :
    dirichletDeriv s i (includeScalar (s+1) f) = includeScalar s (testD i f) := by
  apply Subtype.ext
  exact PiLp.ext (appendOrder_test s i f)

def dirichletValue (s : ℕ) : ScalarCompletion (s+2) →L[ℝ] BoundedField :=
  scalarDerivativeBCF [] (by simp) ∘L dirichletForget (by omega)

@[simp] theorem dirichletValue_test (s : ℕ) (f : Test) :
    ⇑(dirichletValue s (includeScalar (s+2) f)) = ⇑f := by
  simp [dirichletValue, scalarDerivativeBCF_test, spatialDerivative]

theorem dirichletValue_partialD (s : ℕ) (i : Axis) (u : ScalarCompletion ((s+1)+2)) :
    partialD (dirichletValue (s+1) u) i = ⇑(dirichletValue s (dirichletDeriv (s+2) i u)) := by
  change partialD (scalarDerivativeBCF [] (by simp) (dirichletForget _ u)) i = _
  rw [scalarDerivativeBCF_partialD]
  suffices scalarDerivativeBCF [i] (by simp) (dirichletForget (by omega) u) =
      dirichletValue s (dirichletDeriv (s+2) i u) by rw [this]
  refine (dense_scalar ((s+1)+2)).induction_on u
    (isClosed_eq ((scalarDerivativeBCF [i] (by simp)).continuous.comp
      (dirichletForget (by omega)).continuous)
      ((dirichletValue s).continuous.comp (dirichletDeriv (s+2) i).continuous)) ?_
  intro f
  ext x
  simp only [dirichletForget_test, scalarDerivativeBCF_test, dirichletDeriv_test,
    dirichletValue_test, spatialDerivative, List.foldr_cons, List.foldr_nil, testD_apply]

private theorem dirichletValue_contDiffOn_space_time (n : ℕ) {I : Set ℝ} (hI : IsOpen I)
    {s : ℕ} (hs : n ≤ s) {f : ℝ → ScalarCompletion (s+2)} (hf : ContDiffOn ℝ n f I) :
    ContDiffOn ℝ n (fun p : Space3 × ℝ => dirichletValue s (f p.2) p.1)
      ((univ : Set Space3) ×ˢ I) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (((dirichletValue s).continuous.comp_continuousOn hf.continuousOn).comp
      continuous_snd.continuousOn (fun _ hp => hp.2)).eval continuous_fst.continuousOn
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      have hs' : n ≤ s := Nat.le_of_succ_le_succ hs
      have hcast : ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 := Nat.cast_succ n
      have hf' : ContDiffOn ℝ n f I := hf.of_le (by exact_mod_cast Nat.le_succ n)
      have hD : ContDiffOn ℝ n (deriv f) I := hf.deriv_of_isOpen hI (by rw [hcast])
      apply contDiffOn_prod_of_directions (n := n) (isOpen_univ.prod hI)
      · intro w
        let g (p : Space3 × ℝ) :=
          ∑ i : Axis, dirichletValue s (dirichletDeriv (s+2) i (f p.2)) p.1 * w i
        refine ⟨g, ContDiffOn.sum fun i _ => ?_, fun p _ => ?_⟩
        · exact (ih hs' ((dirichletDeriv (s+2) i).contDiff.comp_contDiffOn hf')).mul contDiffOn_const
        · have hF : DifferentiableAt ℝ (⇑(dirichletValue (s+1) (f p.2))) p.1 :=
            (scalarDerivativeBCF_contDiff (dirichletForget (by omega) (f p.2))).differentiable
              one_ne_zero p.1
          have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p.1
          have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
          have he : fderiv ℝ (⇑(dirichletValue (s+1) (f p.2))) p.1 w = g p := by
            rw [fderiv_partialD]
            simp only [g, sum_apply, smul_apply, dirichletValue_partialD, smul_eq_mul]
            rfl
          simpa only [one_smul, Function.comp_def, he] using h
      · refine ⟨fun p => dirichletValue (s+1) (deriv f p.2) p.1,
          ih (hs'.trans (Nat.le_succ s)) hD, fun p hp => ?_⟩
        have ht := ((hf.contDiffAt (hI.mem_nhds hp.2)).differentiableAt
          (by exact_mod_cast Nat.succ_ne_zero n)).hasDerivAt
        let ev := BoundedContinuousFunction.evalCLM ℝ p.1 ∘L dirichletValue (s+1)
        exact ev.hasFDerivAt.comp_hasDerivAt p.2 ht

theorem dirichletValue_contDiffOn_time_space (n : ℕ) {I : Set ℝ} (hI : IsOpen I)
    {s : ℕ} (hs : n ≤ s) {f : ℝ → ScalarCompletion (s+2)} (hf : ContDiffOn ℝ n f I) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => dirichletValue s (f p.1) p.2)
      (I ×ˢ (univ : Set Space3)) := by
  let swap (p : ℝ × Space3) : Space3 × ℝ := (p.2, p.1)
  have hswap : ContDiff ℝ n swap := contDiff_snd.prodMk contDiff_fst
  have hm : MapsTo swap (I ×ˢ (univ : Set Space3)) ((univ : Set Space3) ×ˢ I) :=
    fun _ hp => ⟨hp.2, hp.1⟩
  change ContDiffOn ℝ n ((fun p : Space3 × ℝ => dirichletValue s (f p.2) p.1) ∘ swap) _
  exact (dirichletValue_contDiffOn_space_time (f := f) n hI hs hf).comp hswap.contDiffOn hm

/-- Strong ray differentiation commutes with taking any actual auxiliary
slot's physical representative. -/
theorem parameterJetAux_eq_dirichlet_derivative {s k : ℕ} {t : ℝ}
    {f : ℝ → Aux} {u : ℝ → ScalarCompletion (s+2)} (hu : ContDiffAt ℝ k u t)
    (q : AuxiliarySlot) (x : Space3)
    (he : ∀ᶠ h in 𝓝 t, auxiliarySlot (f h) q x = dirichletValue s (u h) x) :
    auxiliarySlot (parameterJetAux f k t) q x = dirichletValue s (iteratedDeriv k u t) x := by
  let D := BoundedContinuousFunction.evalCLM ℝ x ∘L dirichletValue s
  have hE : (fun h => auxiliarySlot (f h) q x) =ᶠ[𝓝 t] D ∘ u := he
  change auxiliarySlot (parameterJetAux f k t) q x = D (iteratedDeriv k u t)
  rw [parameterJetAux_apply, hE.iteratedDeriv_eq k,
    iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    D.iteratedFDeriv_comp_left hu le_rfl]
  rfl

/-- A physical ray germ realized by a (C^n) curve in the unweighted
gradient completion has jointly (C^n) auxiliary values on a signed interval. -/
theorem joint_auxiliary_ray_of_dirichlet_germ {n s : ℕ} (hs : n ≤ s)
    {f : ℝ → Aux} {Z : ℝ → AuxiliarySlot → ScalarCompletion (s+2)} (hZ : ContDiffAt ℝ n Z 0)
    (he : ∀ᶠ t in 𝓝 0, ∀ (q : AuxiliarySlot) (x : Space3),
      auxiliarySlot (f t) q x = dirichletValue s (Z t q) x) :
    ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot, ContDiffOn ℝ n
      (fun p : ℝ × Space3 => auxiliarySlot (f p.1) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨U, hU, hZU⟩ := hZ.contDiffOn (le_refl (n : ℕ∞ω)) (by simp)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU he)
  refine ⟨ρ, hρ, fun q => ?_⟩
  let e : (AuxiliarySlot → ScalarCompletion (s+2)) →L[ℝ] ScalarCompletion (s+2) := ContinuousLinearMap.proj q
  have hq : ContDiffOn ℝ n (fun t => Z t q) (Metric.ball 0 ρ) := by
    change ContDiffOn ℝ n (e ∘ Z) _
    exact (e.contDiff.comp_contDiffOn hZU).mono (fun t ht => (hsub ht).1)
  exact (dirichletValue_contDiffOn_time_space n Metric.isOpen_ball hs hq).congr
    (fun p hp => (hsub hp.1).2 q p.2)

/-- Order-six unweighted gradient representatives on the selected
normalized ray germs suffice for every actual finite covariance Hessian. -/
theorem continuation_finite_covariance_hessians_of_dirichlet_lift_germs
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hstrong : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      let v := normalizedCovariance ((D a n).dir i)
      ∃ Z : ℝ → AuxiliarySlot → ScalarCompletion 6, ContDiffAt ℝ 4 Z 0 ∧
        ∀ᶠ t in 𝓝 0, ∀ (q : AuxiliarySlot) (x : Space3),
          auxiliarySlot (A.solve a (packet (A.y a) v t)) q x =
            dirichletValue 4 (Z t q) x) :
    ∃ d > (0 : ℝ), ∃ C : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d C (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  apply continuation_finite_covariance_hessians_of_joint_lift A hK D
  intro a ha n i
  obtain ⟨Z, hZ, he⟩ := hstrong a ha n i
  exact joint_auxiliary_ray_of_dirichlet_germ (le_refl 4) hZ he


end QG.Scalar.Geometry.Dirichlet
