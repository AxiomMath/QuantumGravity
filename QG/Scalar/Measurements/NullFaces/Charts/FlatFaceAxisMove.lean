import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisPolynomial
import QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet

/-! Vacuum Cartesian observer normalization for the original metric. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel
open QG.ScalarModel.Null (lie Completion Seed movePoints)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private vacuumTensor from QG.Scalar.Measurements.Area.VacuumArea
open private faceCartesianAssemble faceCartesianAssemble_components from QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet
open private dadd from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1000000

private def faceVacuumSign (i : Index) : ℝ := if i = 0 then -1 else 1

private theorem faceVacuumSign_sq (i : Index) : faceVacuumSign i * faceVacuumSign i = 1 := by
  unfold faceVacuumSign
  split <;> norm_num

private theorem faceVacuumTensor_entries (i j : Index) :
    vacuumTensor i j = if i = j then faceVacuumSign j else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [vacuumTensor,assemble,faceVacuumSign,Matrix.one_apply]
  exact Fin.succ_ne_zero _ |>.symm

def flatFaceAxisValues (h : Metric4) (t : ℝ) : Tensor := h (t,0)
def flatFaceAxisSlopes (h : Metric4) (k : Axis) (t : ℝ) : Tensor :=
  Matrix.of fun i j => d4 (fun p => h p i j) k.succ (t,0)

private theorem flatFaceAxisValues_smooth {I : Set ℝ} {h : Metric4}
    {m : ℕ} (hh : ∀ i j, ContDiffOn ℝ m (fun p => h p i j) (Prod.fst ⁻¹' I)) (i j : Index) :
    ContDiffOn ℝ m (fun t => flatFaceAxisValues h t i j) I :=
  (hh i j).comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => hp)

private theorem flatFaceAxisSlopes_smooth {I : Set ℝ} (hI : IsOpen I) {h : Metric4}
    {m : ℕ} (hh : ∀ i j, ContDiffOn ℝ (m+1 : ℕ) (fun p => h p i j) (Prod.fst ⁻¹' I))
    (k : Axis) (i j : Index) :
    ContDiffOn ℝ m (fun t => flatFaceAxisSlopes h k t i j) I := by
  have hd := ((hh i j).fderiv_of_isOpen (hI.preimage continuous_fst)
    (m := m) (by norm_cast)).clm_apply (contDiffOn_const (c := unit4 k.succ))
  exact hd.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hp => hp)

private theorem flatFaceAxisSlopes_symm {I : Set ℝ} (hI : IsOpen I) {h : Metric4}
    (hs : ∀ p : Four, p.1 ∈ I → (h p).IsSymm) {t : ℝ} (ht : t ∈ I) (k : Axis) :
    (flatFaceAxisSlopes h k t).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  have he : (fun p => h p i j) =ᶠ[𝓝 (t,(0 : Space3))] fun p => h p j i := by
    filter_upwards [(hI.preimage continuous_fst).mem_nhds ht] with p hp
    exact (hs p hp).apply j i
  change d4 (fun p => h p j i) k.succ (t,0) = d4 (fun p => h p i j) k.succ (t,0)
  simp only [d4,he.fderiv_eq]

/-- Raise the covector polynomial using the constant flat metric. -/
def flatFaceVacuumAxisMove (h : Metric4) : Four → Four :=
  faceCartesianAssemble fun i p => faceVacuumSign i *
    flatFaceAxisCovector (flatFaceAxisValues h) (flatFaceAxisSlopes h) i p

theorem flatFaceVacuumAxisMove_smooth {I : Set ℝ} (hI : IsOpen I)
    (hc : OrdConnected I) (h0 : 0 ∈ I) {h : Metric4}
    (hh : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun p => h p i j) (Prod.fst ⁻¹' I))
    (hs : ∀ p : Four, p.1 ∈ I → (h p).IsSymm) (m : ℕ) :
    ContDiffOn ℝ m (flatFaceVacuumAxisMove h) (Prod.fst ⁻¹' I) := by
  unfold flatFaceVacuumAxisMove faceCartesianAssemble
  refine ContDiffOn.sum fun i _ => ?_
  have hC := (flatFaceAxisPolynomial_spatialJet (m := m) hI hc h0
    (flatFaceAxisValues_smooth (hh (m+2))) (flatFaceAxisSlopes_smooth hI (hh (m+3)))
    (fun t ht => hs (t,0) ht) (fun _ ht => flatFaceAxisSlopes_symm hI hs ht) i).1
  exact (contDiffOn_const.mul (hC.of_le (by norm_cast; omega))).smul contDiffOn_const

private theorem flatFaceVacuumAxisMove_lie {I : Set ℝ} (hI : IsOpen I)
    (hc : OrdConnected I) (h0 : 0 ∈ I) {h : Metric4}
    (hh : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun p => h p i j) (Prod.fst ⁻¹' I))
    (hs : ∀ p : Four, p.1 ∈ I → (h p).IsSymm) {p : Four} (hp : p.1 ∈ I) (i j : Index) :
    let X := flatFaceVacuumAxisMove h
    let A := flatFaceAxisCovector (flatFaceAxisValues h) (flatFaceAxisSlopes h)
    lie (fun _ => vacuumTensor) X p i j = d4 (A j) i p + d4 (A i) j p := by
  intro X A
  have hA (k : Index) : ContDiffOn ℝ 2 (A k) (Prod.fst ⁻¹' I) :=
    (flatFaceAxisPolynomial_spatialJet (m := 1) hI hc h0
      (flatFaceAxisValues_smooth (hh 3)) (flatFaceAxisSlopes_smooth hI (hh 4))
      (fun t ht => hs (t,0) ht) (fun _ ht => flatFaceAxisSlopes_symm hI hs ht) k).1
  have hd (a k : Index) : d4 (fun q => at4 (X q) k) a p = faceVacuumSign k * d4 (A k) a p := by
    change d4 (fun q => at4 (faceCartesianAssemble _ q) k) a p = _
    rw [faceCartesianAssemble_components,
      QG.Scalar.Geometry.Gauge.d4_mul (differentiableAt_const _)
        (((hA k).contDiffAt ((hI.preimage continuous_fst).mem_nhds hp)).differentiableAt (by norm_num))]
    simp [d4]
  have hz (k : Index) : d4 (fun _ : Four => vacuumTensor i j) k p = 0 := by simp [d4]
  simp only [lie,Matrix.of_apply,hz,mul_zero,hd,Finset.sum_add_distrib]
  simp only [faceVacuumTensor_entries,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  simp only [← mul_assoc,faceVacuumSign_sq,one_mul,Finset.sum_const_zero,zero_add]

/-- The literal Cartesian Lie move annihilates the metric and its three
first spatial derivatives along the whole original flat axis. -/
theorem flatFaceVacuumAxisMove_normalizes {I : Set ℝ} (hI : IsOpen I)
    (hc : OrdConnected I) (h0 : 0 ∈ I) {h : Metric4}
    (hh : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun p => h p i j) (Prod.fst ⁻¹' I))
    (hs : ∀ p : Four, p.1 ∈ I → (h p).IsSymm) (t : ℝ) (ht : t ∈ I) :
    let h₀ := h + lie (fun _ => vacuumTensor) (flatFaceVacuumAxisMove h)
    h₀ (t,0) = 0 ∧ ∀ (k : Axis) (i j : Index), d4 (fun p => h₀ p i j) k.succ (t,0) = 0 := by
  intro h₀
  let H := flatFaceAxisValues h
  let S := flatFaceAxisSlopes h
  let A := flatFaceAxisCovector H S
  have hH (m : ℕ) := flatFaceAxisValues_smooth (hh m)
  have hS (m : ℕ) := flatFaceAxisSlopes_smooth hI (hh (m+1))
  have hsH (t : ℝ) (ht : t ∈ I) : (H t).IsSymm := hs (t,0) ht
  have hsS (t : ℝ) (ht : t ∈ I) (k : Axis) : (S k t).IsSymm := flatFaceAxisSlopes_symm hI hs ht k
  have hJet (i : Index) := flatFaceAxisPolynomial_axisJet hI hc h0 (hH 3) (hS 3) hsH hsS i ht
  have hCancel (i j k : Axis) :=
    flatFaceAxisCoefficients_cancel hI hc h0 ht (hH 1) (hS 1) hsH (hsS t ht) i j k
  have hLoc (i j : Index) :
      (fun p => h₀ p i j) =ᶠ[𝓝 (t,(0 : Space3))]
        fun p => h p i j + d4 (A j) i p + d4 (A i) j p := by
    filter_upwards [(hI.preimage continuous_fst).mem_nhds ht] with p hp
    change h p i j + lie (fun _ => vacuumTensor) (flatFaceVacuumAxisMove h) p i j = _
    rw [flatFaceVacuumAxisMove_lie hI hc h0 hh hs hp]
    ring
  refine ⟨?_,?_⟩
  · ext i j
    rw [Matrix.zero_apply]
    rw [(hLoc i j).eq_of_nhds]
    change H t i j + d4 (A j) i (t,0) + d4 (A i) j (t,0) = 0
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [(hJet 0).1]
      linarith [(hCancel 0 0 0).1]
    · rename_i j
      rw [(hJet j.succ).1, ((hJet 0).2 j).1]
      exact (hCancel j 0 0).2.1
    · rename_i i
      rw [hsH t ht |>.apply 0 i.succ, ((hJet 0).2 i).1, (hJet i.succ).1]
      linarith [(hCancel i 0 0).2.1]
    · rename_i i j
      rw [((hJet j.succ).2 i).1, ((hJet i.succ).2 j).1]
      linarith [(hCancel i j 0).2.2.1]
  · intro k i j
    have hMem : (t,(0 : Space3)) ∈ Prod.fst ⁻¹' I := ht
    have hDiff (a b : Index) : DifferentiableAt ℝ (d4 (A a) b) (t,0) := by
      have hA := (flatFaceAxisPolynomial_spatialJet (m := 1) hI hc h0
        (hH 3) (hS 3) hsH hsS a).1
      exact (QG.Scalar.Geometry.ADM.d4_smooth_at
        (hA.contDiffAt ((hI.preimage continuous_fst).mem_nhds hMem)) b).differentiableAt one_ne_zero
    have hh' := ((hh 1 i j).contDiffAt ((hI.preimage continuous_fst).mem_nhds hMem)).differentiableAt
      one_ne_zero
    unfold d4
    rw [(hLoc i j).fderiv_eq]
    change d4 (fun p => h p i j + d4 (A j) i p + d4 (A i) j p) k.succ (t,0) = 0
    have hdSum : DifferentiableAt ℝ (fun p => h p i j + d4 (A j) i p) (t,0) :=
      hh'.add (hDiff j i)
    rw [dadd hdSum (hDiff i j),dadd hh' (hDiff j i)]
    change S k t i j + d4 (d4 (A j) i) k.succ (t,0) + d4 (d4 (A i) j) k.succ (t,0) = 0
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [((hJet 0).2 k).2.1]
      linarith [(hCancel 0 0 k).2.2.2.1]
    · rename_i j
      rw [((hJet j.succ).2 k).2.1, ((hJet 0).2 k).2.2 j]
      exact (hCancel j 0 k).2.2.2.2.1
    · rename_i i
      rw [hsS t ht k |>.apply 0 i.succ, ((hJet 0).2 k).2.2 i, ((hJet i.succ).2 k).2.1]
      linarith [(hCancel i 0 k).2.2.2.2.1]
    · rename_i i j
      rw [((hJet j.succ).2 k).2.2 i, ((hJet i.succ).2 k).2.2 j]
      linarith [(hCancel i j k).2.2.2.2.2.1]


/-- The actual twice-normalized Cartesian metric has a smooth common
coefficient on the signed ray domain. The coefficient is chosen before
any harmonic projections. -/
theorem flatFaceVacuumAxisMove_rayFactor {I : Set ℝ} (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0 ∈ I) {h : Metric4}
    (hh : ∀ (m : ℕ) i j, ContDiffOn ℝ m (fun p => h p i j) (Prod.fst ⁻¹' I))
    (hs : ∀ p : Four, p.1 ∈ I → (h p).IsSymm) :
    let h₀ := h + lie (fun _ => vacuumTensor) (flatFaceVacuumAxisMove h)
    ∃ K : FlatFaceRayPoint → Tensor,
      (∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion I)) ∧
      ∀ p ∈ flatFaceRayRegion I, h₀ (p.1.1-p.1.2,p.1.2 • p.2) = p.1.2^2 • K p := by
  intro h₀
  let O := (Prod.fst : Four → ℝ) ⁻¹' I
  have hO : IsOpen O := hI.preimage continuous_fst
  let V (q : FlatFaceRayPoint) : Four := (q.1.1-q.1.2,q.1.2 • q.2)
  let F := h₀ ∘ V
  let E : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hEntry (m : ℕ) (i j : Index) :
      ContDiffOn ℝ m (fun p => h₀ p i j) O := by
    let A := flatFaceAxisCovector (flatFaceAxisValues h) (flatFaceAxisSlopes h)
    have hA (k : Index) : ContDiffOn ℝ (m+1 : ℕ) (A k) O :=
      (flatFaceAxisPolynomial_spatialJet (m := m) hI hc.ordConnected h0
        (flatFaceAxisValues_smooth (hh (m+2))) (flatFaceAxisSlopes_smooth hI (hh (m+3)))
        (fun t ht => hs (t,0) ht) (fun _ ht => flatFaceAxisSlopes_symm hI hs ht) k).1
    have hd (a k : Index) : ContDiffOn ℝ m (d4 (A k) a) O :=
      ((hA k).fderiv_of_isOpen hO (by norm_cast)).clm_apply contDiffOn_const
    apply (((hh m i j).add (hd i j)).add (hd j i)).congr
    intro p hp
    change h p i j + lie (fun _ => vacuumTensor) (flatFaceVacuumAxisMove h) p i j =
      h p i j + d4 (A j) i p + d4 (A i) j p
    rw [flatFaceVacuumAxisMove_lie hI hc.ordConnected h0 hh hs hp]
    ring
  have hMetric (m : ℕ) : ContDiffOn ℝ m h₀ O :=
    E.comp_contDiffOn_iff.mp (contDiffOn_pi.mpr fun i =>
      contDiffOn_pi.mpr fun j => hEntry m i j)
  have hV (m : ℕ) : ContDiff ℝ m V :=
    (contDiff_fst.fst.sub contDiff_fst.snd).prodMk (contDiff_fst.snd.smul contDiff_snd)
  have hF (m : ℕ) : ContDiffOn ℝ m F (flatFaceRayRegion I) :=
    (hMetric m).comp (hV m).contDiffOn (fun _ hp => hp.2)
  have hAt (t : ℝ) (ht : t ∈ I) :
      h₀ (t,0) = 0 ∧
        ∀ (k : Axis) (i j : Index), d4 (fun p => h₀ p i j) k.succ (t,0) = 0 :=
    flatFaceVacuumAxisMove_normalizes hI hc.ordConnected h0 hh hs t ht
  have hf₀ (t : ℝ) (ht : t ∈ I) (n : Space3) : F ((t,0),n) = 0 := by
    simpa [F,V] using (hAt t ht).1
  have hf₁ (t : ℝ) (ht : t ∈ I) (n : Space3) : flatFaceRadialD F ((t,0),n) = 0 := by
    have ht0 : (t,(0 : Space3)) ∈ O := ht
    have hDiffer := ((hMetric 1).contDiffAt (hO.mem_nhds ht0)).differentiableAt one_ne_zero
    let L : Four →L[ℝ] Tensor := fderiv ℝ h₀ (t,0)
    have hL : HasFDerivAt h₀ L (t,0) := hDiffer.hasFDerivAt
    have hd (k : Index) : L (unit4 k) = 0 := by
      ext i j
      let f (p : Four) := h₀ p i j
      let e : Tensor →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp E.toContinuousLinearMap)
      have he : d4 f k (t,0) = (L (unit4 k)) i j := by
        have hef : HasFDerivAt f (e.comp L) (t,0) := e.hasFDerivAt.comp (t,0) hL
        exact congrArg (fun L' : Four →L[ℝ] ℝ => L' (unit4 k)) hef.fderiv
      rw [Matrix.zero_apply,← he]
      cases k using Fin.cases with
      | zero =>
        rw [QG.Scalar.Geometry.ADM.d4_time
          (((hEntry 1 i j).contDiffAt (hO.mem_nhds ht0)).differentiableAt one_ne_zero)]
        have hEq : (fun s => f (s,0)) =ᶠ[𝓝 t] fun _ => 0 := by
          filter_upwards [hI.mem_nhds ht] with s hs
          exact congrArg (fun T : Tensor => T i j) (hAt s hs).1
        exact hEq.deriv_eq.trans (deriv_const t 0)
      | succ l => exact (hAt t ht).2 l i j
    have hDir : L (-1,n) = 0 :=
      (QG.Scalar.Geometry.Gauge.linear_expansion L (-1,n)).trans
        (Finset.sum_eq_zero fun k _ => (congrArg (at4 (-1,n) k • ·) (hd k)).trans (smul_zero _))
    have hPath : HasDerivAt (fun s : ℝ => (t-s,s • n)) (-1,n) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id' 0)).prodMk
        ((hasDerivAt_id' (0 : ℝ)).smul_const n)
      simpa using h
    have hPath₀ : (t - (0 : ℝ), (0 : ℝ) • n) = (t,0) := by rw [sub_zero,zero_smul]
    have hD : HasDerivAt (fun s => F ((t,s),n)) 0 0 :=
      hDir ▸ hL.comp_hasDerivAt_of_eq 0 hPath hPath₀.symm
    have hP : ((t,(0 : ℝ)),n) ∈ flatFaceRayRegion I := ⟨ht,by simpa using ht⟩
    exact (flatFaceRadialD_hasDerivAt
      (((hF 1).contDiffAt ((flatFaceRayRegion_isOpen hI).mem_nhds hP)).differentiableAt one_ne_zero)).unique hD
  refine ⟨flatFaceRayQuadraticCore F,fun m => flatFaceRayQuadraticCore_smooth hI hc (hF (m+2)),?_⟩
  exact flatFaceRayQuadraticCore_factor hI hc (hF 2) hf₀ hf₁

/-- The axis normalization and its signed quadratic coefficient apply to
the actual two original Green branches on the registered zero slab. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_axisFactor
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      let X₀ := flatFaceVacuumAxisMove (A-R).1
      let h₀ := movePoints D.g D.field (A-R) X₀
      (∀ m : ℕ, ContDiffOn ℝ m X₀ (Prod.fst ⁻¹' D.slab)) ∧
      ∃ K : FlatFaceRayPoint → Tensor,
        (∀ m : ℕ, ContDiffOn ℝ m K (flatFaceRayRegion D.slab)) ∧
        ∀ p ∈ flatFaceRayRegion D.slab, h₀.1 (p.1.1-p.1.2,p.1.2 • p.2) = p.1.2^2 • K p := by
  intro D J R A hR hA X₀ h₀
  have hG := P.vacuum_face hχ hz
  have ho : IsOpen D.slab := D.regular.1
  have hc : Convex ℝ D.slab := hG.slab.symm ▸ convex_Ioo _ _
  have h0 : 0 ∈ D.slab := D.regular.2.1 ⟨D.regular.2.2.1.le,D.regular.2.2.2.1.le⟩
  have hh (m : ℕ) (i j : Index) :
      ContDiffOn ℝ m (fun p => (A-R).1 p i j) (Prod.fst ⁻¹' D.slab) := by
    let e : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
    have hM := ((hA.1 m).1.sub (hR.1 m).1)
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (e.contDiff.comp_contDiffOn hM) i) j
  have hs (p : Four) (hp : p.1 ∈ D.slab) : ((A-R).1 p).IsSymm :=
    (hA.2 p hp).1.sub (hR.2 p hp).1
  refine ⟨flatFaceVacuumAxisMove_smooth ho hc.ordConnected h0 hh hs,?_⟩
  have he : h₀.1 = (A-R).1 + lie (fun _ => vacuumTensor) X₀ := by
    change (A-R).1 + lie D.g X₀ = _
    exact congrArg (fun g => (A-R).1 + lie g X₀) hG.metric
  rw [he]
  exact flatFaceVacuumAxisMove_rayFactor ho hc h0 hh hs

end QG.Scalar.Laboratory
