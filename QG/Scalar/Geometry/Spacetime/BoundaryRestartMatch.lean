import QG.Scalar.Geometry.Spacetime.BoundaryRestartData

/-! A smooth graph in the comparison closure supplies a matching pair of
complete coordinate restart data on the open spatial parameter set. -/

noncomputable section
open Set
open scoped ContDiff

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

/-- Translation by the graph height places the restart section at date zero. -/
def flattenRestartGraph (f : Space3 → ℝ) (p : Four) : Four :=
  (p.1 + f p.2,p.2)

theorem flattenRestartGraph_contDiffOn {f : Space3 → ℝ} {S : Set Space3}
    {n : ℕ∞ω} (hf : ContDiffOn ℝ n f S) :
    ContDiffOn ℝ n (flattenRestartGraph f) (univ ×ˢ S) :=
  (contDiff_fst.contDiffOn.add (hf.comp contDiff_snd.contDiffOn (fun _ hp => hp.2))).prodMk
    contDiff_snd.contDiffOn

/-- The graph translation carries the future vertical parameter direction
to the original vertical direction. -/
theorem flattenRestartGraph_fderiv_vertical {f : Space3 → ℝ} {t : ℝ} {r : Space3}
    (hR : DifferentiableAt ℝ (flattenRestartGraph f) (t,r)) :
    fderiv ℝ (flattenRestartGraph f) (t,r) (1,0) = (1,0) := by
  have hLine : HasDerivAt (fun s : ℝ => (s,r)) ((1,0) : Four) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  have hCompose := hR.hasFDerivAt.comp_hasDerivAt t hLine
  have hShift : HasDerivAt (fun s : ℝ => flattenRestartGraph f (s,r)) ((1,0) : Four) t :=
    ((hasDerivAt_id t).add_const (f r)).prodMk (hasDerivAt_const t r)
  exact hCompose.deriv.symm.trans hShift.deriv

/-- The graph translation and its inverse define a chart on the open
spatial cylinder. The source coordinates put the graph at date zero. -/
def restartGraphChart {S : Set Space3} (hS : IsOpen S) {f : Space3 → ℝ}
    (hf : ContinuousOn f S) : OpenPartialHomeomorph Four Four where
  toFun := flattenRestartGraph f
  invFun := flattenRestartGraph (-f)
  source := univ ×ˢ S
  target := univ ×ˢ S
  map_source' := fun _ hp => ⟨mem_univ _,hp.2⟩
  map_target' := fun _ hp => ⟨mem_univ _,hp.2⟩
  left_inv' := fun p _ => by simp [flattenRestartGraph]
  right_inv' := fun p _ => by simp [flattenRestartGraph]
  continuousOn_toFun :=
    (continuous_fst.continuousOn.add (hf.comp continuous_snd.continuousOn
      (fun _ hp => hp.2))).prodMk continuous_snd.continuousOn
  continuousOn_invFun :=
    (continuous_fst.continuousOn.add (hf.neg.comp continuous_snd.continuousOn
      (fun _ hp => hp.2))).prodMk continuous_snd.continuousOn
  open_source := isOpen_univ.prod hS
  open_target := isOpen_univ.prod hS

/-- The flattening chart is as regular as its graph in both directions. -/
theorem restartGraphChart_contDiffOn {S : Set Space3} (hS : IsOpen S) {f : Space3 → ℝ}
    {n : ℕ∞ω} (hf : ContDiffOn ℝ n f S) :
    let R := restartGraphChart hS hf.continuousOn
    ContDiffOn ℝ n R R.source ∧ ContDiffOn ℝ n R.symm R.target :=
  ⟨flattenRestartGraph_contDiffOn hf,flattenRestartGraph_contDiffOn hf.neg⟩

/-- The two flattened charts use identical spatial parameters on the section. -/
def commonSliceCoordinates (S : Set Space3) : SliceIdentification S S where
  toFun := id
  invFun := id
  maps := fun _ h => h
  invMaps := fun _ h => h
  leftInv := fun _ _ => rfl
  rightInv := fun _ _ => rfl
  smooth := fun _ => ⟨contDiff_id.contDiffOn,contDiff_id.contDiffOn⟩

/-- The complete coordinate Cauchy data match on a smooth graph in the
comparison closure. When the graph is spacelike, these data give the
physical restart fields. The flattening neighborhood is restricted to
both wait charts. -/
theorem Identification.boundary_graph_restart_matches {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B) {U : Set Four}
    (hU : IsOpen U) {H : Four → Four} (hH : ContDiffOn ℝ 2 H U)
    (hEq : EqOn H F.toFun (U ∩ F.source))
    (hAT : U ⊆ A.times ×ˢ univ) (hBT : MapsTo H U (B.times ×ˢ univ))
    {S : Set Space3} (hS : IsOpen S) {f : Space3 → ℝ} (hf : ContDiffOn ℝ 2 f S)
    (hSlice : ∀ r ∈ S, (f r,r) ∈ U ∩ closure F.source) :
    let R := flattenRestartGraph f
    (commonSliceCoordinates S).matches
      (boundarySliceData (pullMetric R A.metric) (A.scalar ∘ R) 0)
      (boundarySliceData (pullMetric (H ∘ R) B.metric) (B.scalar ∘ H ∘ R) 0) := by
  intro R r hr
  let V := (univ ×ˢ S) ∩ R ⁻¹' U
  have hR := flattenRestartGraph_contDiffOn hf
  have hV : IsOpen V := hR.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hS) hU
  have hq : R (0,r) ∈ U ∩ closure F.source := by
    simpa only [R,flattenRestartGraph,zero_add] using hSlice r hr
  have hp : (0,r) ∈ V := ⟨⟨mem_univ _,hr⟩,hq.1⟩
  have hData := Identification.boundary_slice_data_of_flattening F hA hB hU hV hH
    (hR.mono inter_subset_left) hEq hAT hBT (fun _ h => h.2) hp hq.2
  change _ = _ ∧ _ = _ ∧ ∀ u v, _ = _ ∧ _ = _
  obtain ⟨hm,hk,hφ,hn⟩ := hData
  refine ⟨hφ,hn,fun u v => ?_⟩
  simp only [commonSliceCoordinates,id_eq,fderiv_id,ContinuousLinearMap.id_apply]
  exact ⟨congrArg (fun M => tensorPair M u v) hm,congrArg (fun M => tensorPair M u v) hk⟩

end QG.Scalar.Geometry
