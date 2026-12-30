import QG.Scalar.Measurements.NullFaces.Charts.FaceAngularCartesianJet
import QG.Scalar.Measurements.NullFaces.Charts.FaceADMRawFlux

/-! The normalized transverse chart in areal Cartesian coordinates. -/

noncomputable section

open Filter Matrix Set Metric
open scoped ContDiff Topology Interval InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge
  (coordinate coordinate_apply d4_coord jacobian matrixOf matrixOf_comp matrixOf_id)
open private faceD4_const_mul from QG.Scalar.Measurements.NullFaces.Charts.FaceCoordinateNoether

namespace QG.Scalar.Laboratory

set_option autoImplicit false

private def sliceD (f : ℝ × Four → ℝ) (i : Index) (p : ℝ × Four) : ℝ :=
  fderiv ℝ f p (0,unit4 i)

private theorem sliceD_smooth {n : ℕ} {S : Set (ℝ × Four)} (hS : IsOpen S)
    {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ (n + 1 : ℕ) f S) (i : Index) :
    ContDiffOn ℝ n (sliceD f i) S :=
  (hf.fderiv_of_isOpen hS (by norm_cast)).clm_apply contDiffOn_const

private theorem sliceD_eq {f : ℝ × Four → ℝ} {t : ℝ} {p : Four}
    (hf : DifferentiableAt ℝ f (t,p)) (i : Index) :
    d4 (fun q => f (t,q)) i p = sliceD f i (t,p) := by
  let F : Four →L[ℝ] ℝ × Four := ContinuousLinearMap.inr ℝ ℝ Four
  have hL : HasFDerivAt (fun q : Four => (t,q)) F p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  exact congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 i))
    (hf.hasFDerivAt.comp p hL).fderiv

private theorem sliceD_second_eq {S : Set (ℝ × Four)} (hS : IsOpen S)
    {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ 2 f S) {t : ℝ} {p : Four}
    (hp : (t,p) ∈ S) (i j : Index) :
    d4 (d4 (fun q => f (t,q)) i) j p = sliceD (sliceD f i) j (t,p) := by
  have hN : ∀ᶠ q in 𝓝 p, (t,q) ∈ S :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hS.mem_nhds hp)
  have he : d4 (fun q => f (t,q)) i =ᶠ[𝓝 p] fun q => sliceD f i (t,q) :=
    hN.mono fun q hq => sliceD_eq ((hf.contDiffAt (hS.mem_nhds hq)).differentiableAt
      two_ne_zero) i
  have hDiff := ((sliceD_smooth hS (n := 1) (by exact hf) i).contDiffAt
    (hS.mem_nhds hp)).differentiableAt one_ne_zero
  exact (congrArg (fun D : Four →L[ℝ] ℝ => D (unit4 j)) (he.fderiv_eq (𝕜 := ℝ))).trans
    (sliceD_eq hDiff j)

private theorem compact_common_abs {E ι : Type*} [TopologicalSpace E] [Fintype ι]
    {K : Set E} (hK : IsCompact K) {f : ι → E → ℝ} (hf : ∀ i, ContinuousOn (f i) K) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ i, |f i p| ≤ C := by
  classical
  obtain ⟨C,hC⟩ := hK.bddAbove_image (continuousOn_finsetSum Finset.univ (f := fun i p => |f i p|)
    fun i _ => (hf i).abs)
  refine ⟨max 0 C, le_max_left _ _, fun p hp i => ?_⟩
  exact (Finset.single_le_sum (f := fun i => |f i p|) (fun i _ => abs_nonneg (f i p))
    (Finset.mem_univ i)).trans ((hC (mem_image_of_mem _ hp)).trans (le_max_right _ _))

private theorem compact_slice_coordinate_jets {ι : Type*} [Fintype ι] {K S : Set (ℝ × Four)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S)
    {f : ι → ℝ × Four → ℝ} (hf : ∀ i, ContDiffOn ℝ 2 (f i) S) :
    ∃ C ≥ 0, ∀ t p, (t,p) ∈ K → ∀ a,
      FaceCartesianScalarJet (fun q => f a (t,q)) p C C C := by
  obtain ⟨C₀,h₀,hV⟩ := compact_common_abs hK fun i => (hf i).continuousOn.mono hKS
  have hs (i : ι × Index) : ContDiffOn ℝ 1 (sliceD (f i.1) i.2) S :=
    sliceD_smooth hS (n := 1) (by exact hf i.1) i.2
  obtain ⟨C₁,h₁,hD⟩ := compact_common_abs hK fun i => (hs i).continuousOn.mono hKS
  have hw (i : (ι × Index) × Index) :
      ContDiffOn ℝ 0 (sliceD (sliceD (f i.1.1) i.1.2) i.2) S :=
    sliceD_smooth hS (n := 0) (by exact hs i.1) i.2
  obtain ⟨C₂,h₂,hW⟩ := compact_common_abs hK fun i => (hw i).continuousOn.mono hKS
  refine ⟨C₀+C₁+C₂, add_nonneg (add_nonneg h₀ h₁) h₂, fun t p hp a => ?_⟩
  have hx := hS.mem_nhds (hKS hp)
  have hF := (hf a).contDiffAt hx
  refine ⟨(hV _ hp a).trans (by linarith), fun i => ?_, fun i j => ?_,
    hF.comp p (contDiffAt_const.prodMk contDiffAt_id)⟩
  · rw [sliceD_eq (hF.differentiableAt two_ne_zero)]
    exact (hD _ hp (a,i)).trans (by linarith)
  · rw [sliceD_second_eq hS (hf a) (hKS hp)]
    exact (hW _ hp ((a,i),j)).trans (by linarith)

private theorem signedScale_d4 {f : Function4} {p : Four} {r : ℝ}
    (hf : DifferentiableAt ℝ f (r • p)) (i : Index) :
    d4 (fun q => f (r • q)) i p = r * d4 f i (r • p) := by
  let F : Four →L[ℝ] Four := r • ContinuousLinearMap.id ℝ Four
  have h := (hf.hasFDerivAt.comp p F.hasFDerivAt).fderiv
  change fderiv ℝ (fun q => f (r • q)) p = (fderiv ℝ f (r • p)).comp F at h
  change fderiv ℝ (fun q => f (r • q)) p (unit4 i) = _
  rw [h, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (r • p) (r • unit4 i) = _
  rw [map_smul]
  rfl

private theorem signedScale_d4_const {f : Function4} {p : Four} {w r : ℝ}
    (hf : DifferentiableAt ℝ f (r • p)) (i : Index) :
    d4 (fun q => w * f (r • q)) i p = (w*r) * d4 f i (r • p) := by
  have hL : DifferentiableAt ℝ (fun q : Four => r • q) p :=
    (ContinuousLinearMap.differentiableAt (r • ContinuousLinearMap.id ℝ Four) (x := p))
  have hfg : DifferentiableAt ℝ (fun q => f (r • q)) p := hf.comp p hL
  rw [faceD4_const_mul hfg w i]
  rw [signedScale_d4 hf]
  ring

private theorem signedScale_d4_second {f : Function4} {p : Four} {w r : ℝ}
    (hf : ContDiffAt ℝ 2 f (r • p)) (i j : Index) :
    d4 (d4 (fun q => w * f (r • q)) i) j p = (w*r^2) * d4 (d4 f i) j (r • p) := by
  have hcont : Continuous (fun q : Four => r • q) := continuous_const_smul r
  have hnear := hcont.continuousAt.tendsto.eventually
    (hf.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞))
  have he : d4 (fun q => w * f (r • q)) i =ᶠ[𝓝 p] fun q => (w*r) * d4 f i (r • q) :=
    hnear.mono fun q hq => signedScale_d4_const (hq.differentiableAt two_ne_zero) i
  calc
    _ = d4 (fun q => (w*r) * d4 f i (r • q)) j p :=
      congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 j)) (he.fderiv_eq (𝕜 := ℝ))
    _ = _ := (signedScale_d4_const (differentiableAt_d4 hf i) j).trans (by ring)

/-- The signed normal coordinate map of a face in its own areal Cartesian
variables. The transverse column on the face is (A, B ω), with areal
radius and direction unchanged at normal coordinate zero. -/
def faceSignedNormalChart (A B : ℝ → ℝ) (p : Four) : Four :=
  (p.1 * A ‖p.2‖, (1 + p.1 * B ‖p.2‖ / ‖p.2‖) • p.2)

/-- The actual component transformation from areal Cartesian components
to the signed normal coordinate basis. -/
def faceSignedNormalFrame (A B : ℝ → ℝ) (p : Four) : Tensor :=
  (jacobian (faceSignedNormalChart A B) p)⁻¹

private def faceSignedNormalized (A B : ℝ → ℝ) (z : ℝ × Four) : Four :=
  (z.2.1 * A (z.1 * ‖z.2.2‖), (1 + z.2.1 * B (z.1 * ‖z.2.2‖) / ‖z.2.2‖) • z.2.2)

private theorem norm_smul_pos_space {r : ℝ} (hr : 0 < r) (y : Space3) :
    ‖r • y‖ = r * ‖y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]

private theorem faceSignedNormalized_eq {r : ℝ} (hr : 0 < r) (A B : ℝ → ℝ) (p : Four) :
    faceSignedNormalized A B (r,p) = r⁻¹ • faceSignedNormalChart A B (r • p) := by
  change (p.1 * A (r * ‖p.2‖), (1 + p.1 * B (r * ‖p.2‖) / ‖p.2‖) • p.2) =
    (r⁻¹ * ((r*p.1) * A ‖r • p.2‖), r⁻¹ • ((1 + (r*p.1) * B ‖r • p.2‖ / ‖r • p.2‖) • (r • p.2)))
  rw [norm_smul_pos_space hr]
  have h (s t : ℝ) : (r * p.1) * s / (r*t) = p.1*s/t := by
    rw [mul_assoc, mul_div_mul_left _ _ hr.ne']
  rw [h]
  apply Prod.ext
  · change p.1 * A (r * ‖p.2‖) = r⁻¹ * (r*p.1*A (r * ‖p.2‖))
    field_simp [hr.ne']
  · simp only [smul_smul]
    congr 1
    field_simp [hr.ne']

private theorem faceSignedNormalChart_smooth {A B : ℝ → ℝ} {p : Four}
    (hp : p.2 ≠ 0) {n : ℕ∞ω} (hA : ContDiffAt ℝ n A ‖p.2‖)
    (hB : ContDiffAt ℝ n B ‖p.2‖) : ContDiffAt ℝ n (faceSignedNormalChart A B) p := by
  have hR : ContDiffAt ℝ n (fun q : Four => ‖q.2‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiffAt_snd
  exact (contDiffAt_fst.mul (hA.comp p hR)).prodMk
    ((contDiffAt_const.add ((contDiffAt_fst.mul (hB.comp p hR)).div hR
      (norm_ne_zero_iff.mpr hp))).smul contDiffAt_snd)

private def normalColumnMap (a b : ℝ) (x : Space3) : Four →L[ℝ] Four :=
  (a • ContinuousLinearMap.fst ℝ ℝ Space3).prod
    (ContinuousLinearMap.snd ℝ ℝ Space3 +
      (ContinuousLinearMap.fst ℝ ℝ Space3).smulRight (b • x))

private theorem normalColumnMap_apply (a b : ℝ) (x : Space3) (v : Four) :
    normalColumnMap a b x v = (a*v.1, v.2 + (v.1*b) • x) := by
  simp [normalColumnMap, smul_smul]

private theorem normalProduct_fderiv {a b : Four → ℝ} {x : Space3}
    (ha : DifferentiableAt ℝ a (0,x)) (hb : DifferentiableAt ℝ b (0,x)) :
    fderiv ℝ (fun q : Four => (q.1*a q, (1+q.1*b q) • q.2)) (0,x) =
      normalColumnMap (a (0,x)) (b (0,x)) x := by
  have ht := hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ),x))
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ),x))
  have h := (ht.mul ha.hasFDerivAt).prodMk
    ((ht.mul hb.hasFDerivAt).const_add 1 |>.smul hs)
  change HasFDerivAt (fun q : Four => (q.1*a q, (1+q.1*b q) • q.2)) _ _ at h
  rw [h.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  simp [normalColumnMap, smul_smul, mul_comm]

/-- The exact ambient first jet on the normalized face, including the
signed normal column. -/
theorem faceSignedNormalChart_fderiv {A B : ℝ → ℝ} {x : Space3} (hx : x ≠ 0)
    (hA : DifferentiableAt ℝ A ‖x‖) (hB : DifferentiableAt ℝ B ‖x‖) (v : Four) :
    fderiv ℝ (faceSignedNormalChart A B) (0,x) v =
      (A ‖x‖ * v.1, v.2 + (v.1 * B ‖x‖ / ‖x‖) • x) := by
  have hR : DifferentiableAt ℝ (fun p : Four => ‖p.2‖) (0,x) :=
    ((contDiffAt_norm ℝ hx (n := 1)).differentiableAt one_ne_zero).comp (0,x) differentiableAt_snd
  have ha : DifferentiableAt ℝ (fun p : Four => A ‖p.2‖) (0,x) := hA.comp (0,x) hR
  have hb : DifferentiableAt ℝ (fun p : Four => B ‖p.2‖) (0,x) := hB.comp (0,x) hR
  have hd : DifferentiableAt ℝ (fun p : Four => B ‖p.2‖ / ‖p.2‖) (0,x) :=
    by
      rw [show (fun p : Four => B ‖p.2‖ / ‖p.2‖) =
        (fun p : Four => B ‖p.2‖) * (fun p : Four => ‖p.2‖)⁻¹ from
          funext fun _ => div_eq_mul_inv _ _]
      exact hb.mul (hR.inv (norm_ne_zero_iff.mpr hx))
  have h := normalProduct_fderiv ha hd
  have he : faceSignedNormalChart A B = fun q =>
      (q.1 * A ‖q.2‖, (1 + q.1 * (B ‖q.2‖ / ‖q.2‖)) • q.2) := by
    funext q
    simp only [faceSignedNormalChart, mul_div_assoc]
  rw [he, h, normalColumnMap_apply, mul_div_assoc]

private theorem faceSignedNormalized_smooth {A B : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hA : ContDiffOn ℝ 3 A I) (hB : ContDiffOn ℝ 3 B I) :
    ContDiffOn ℝ 3 (faceSignedNormalized A B)
      {z : ℝ × Four | z.2.2 ≠ 0 ∧ z.1 * ‖z.2.2‖ ∈ I} := by
  intro z hz
  have hR : ContDiffAt ℝ 3 (fun z : ℝ × Four => ‖z.2.2‖) z :=
    (contDiffAt_norm ℝ hz.1).comp z contDiffAt_snd.snd
  have hArg := contDiffAt_fst.mul hR
  have ha := (hA.contDiffAt (hI.mem_nhds hz.2)).comp z hArg
  have hb := (hB.contDiffAt (hI.mem_nhds hz.2)).comp z hArg
  exact ((contDiffAt_snd.fst.mul ha).prodMk
    ((contDiffAt_const.add ((contDiffAt_snd.fst.mul hb).div hR
      (norm_ne_zero_iff.mpr hz.1))).smul contDiffAt_snd.snd)).contDiffWithinAt

private def normalizedJacobian (A B : ℝ → ℝ) (z : ℝ × Four) : Tensor :=
  Matrix.of fun a i => sliceD (fun z => coordinate a (faceSignedNormalized A B z)) i z

private theorem normalizedJacobian_eq {A B : ℝ → ℝ} {z : ℝ × Four}
    (h : DifferentiableAt ℝ (faceSignedNormalized A B) z) :
    normalizedJacobian A B z = jacobian (fun p => faceSignedNormalized A B (z.1,p)) z.2 := by
  let F := fun p => faceSignedNormalized A B (z.1,p)
  have hLine : DifferentiableAt ℝ (fun p : Four => (z.1,p)) z.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have h' : DifferentiableAt ℝ (faceSignedNormalized A B) ((z.1,z.2) : ℝ × Four) := h
  have hF : DifferentiableAt ℝ F z.2 := h'.comp z.2 hLine
  ext a i
  change sliceD (fun z => coordinate a (faceSignedNormalized A B z)) i z = _
  rw [← d4_coord hF]
  exact (sliceD_eq ((coordinate a).differentiableAt.comp z h) i).symm

private theorem normalizedJacobian_base {A B : ℝ → ℝ} {r : ℝ} {x : Space3}
    (hx : ‖x‖ = 1) (hA : DifferentiableAt ℝ A r) (hB : DifferentiableAt ℝ B r) :
    jacobian (fun p => faceSignedNormalized A B (r,p)) (0,x) =
      matrixOf (normalColumnMap (A r) (B r) x) := by
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hR : DifferentiableAt ℝ (fun p : Four => ‖p.2‖) (0,x) :=
    ((contDiffAt_norm ℝ hn (n := 1)).differentiableAt one_ne_zero).comp (0,x) differentiableAt_snd
  have hArg := hR.const_mul r
  have ha : DifferentiableAt ℝ (fun q : Four => A (r * ‖q.2‖)) (0,x) :=
    (show DifferentiableAt ℝ A (r * ‖x‖) by rwa [hx, mul_one]).comp (0,x) hArg
  have hb : DifferentiableAt ℝ (fun q : Four => B (r * ‖q.2‖)) (0,x) :=
    (show DifferentiableAt ℝ B (r * ‖x‖) by rwa [hx, mul_one]).comp (0,x) hArg
  unfold jacobian
  have he : (fun p => faceSignedNormalized A B (r,p)) = fun q : Four =>
      (q.1 * A (r*‖q.2‖), (1+q.1*(B (r*‖q.2‖)/‖q.2‖)) • q.2) := by
    funext q
    simp only [faceSignedNormalized, mul_div_assoc]
  have hd : DifferentiableAt ℝ (fun p : Four => B (r*‖p.2‖) / ‖p.2‖) (0,x) :=
    by
      rw [show (fun p : Four => B (r*‖p.2‖) / ‖p.2‖) =
        (fun p : Four => B (r*‖p.2‖)) * (fun p : Four => ‖p.2‖)⁻¹ from
          funext fun _ => div_eq_mul_inv _ _]
      exact hb.mul (hR.inv (norm_ne_zero_iff.mpr hn))
  rw [he, normalProduct_fderiv ha hd]
  simp [hx]

private theorem normalColumnMap_det_ne_zero {a b : ℝ} (ha : a ≠ 0) (x : Space3) :
    (matrixOf (normalColumnMap a b x)).det ≠ 0 := by
  have hInv : (normalColumnMap a⁻¹ (-b/a) x).comp (normalColumnMap a b x) =
      ContinuousLinearMap.id ℝ Four := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply, normalColumnMap_apply, normalColumnMap_apply,
      ContinuousLinearMap.id_apply]
    have h₁ : a⁻¹ * (a * v.1) = v.1 := by field_simp
    have h₂ : (a*v.1)*(-b/a) = -(v.1*b) := by field_simp
    simp [h₁, h₂, add_assoc]
  apply isUnit_iff_ne_zero.mp
  exact Matrix.isUnit_det_of_left_inverse (by rw [← matrixOf_comp, hInv, matrixOf_id])

/-- Nondegeneracy of the literal normal chart at every positive-radius
face point with the nonzero transverse-time coefficient. -/
theorem faceSignedNormalChart_jacobian_ne_zero {A B : ℝ → ℝ} {x : Space3} (hx : x ≠ 0)
    (hA : DifferentiableAt ℝ A ‖x‖) (hB : DifferentiableAt ℝ B ‖x‖) (h : A ‖x‖ ≠ 0) :
    (jacobian (faceSignedNormalChart A B) (0,x)).det ≠ 0 := by
  have he : fderiv ℝ (faceSignedNormalChart A B) (0,x) =
      normalColumnMap (A ‖x‖) (B ‖x‖ / ‖x‖) x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [faceSignedNormalChart_fderiv hx hA hB, normalColumnMap_apply, mul_div_assoc]
  rw [jacobian,he]
  exact normalColumnMap_det_ne_zero h x

private theorem normalizedJacobian_scale {A B : ℝ → ℝ} {r : ℝ} {p : Four}
    (hr : 0 < r) (hn : DifferentiableAt ℝ (faceSignedNormalized A B) (r,p))
    (hQ : DifferentiableAt ℝ (faceSignedNormalChart A B) (r • p)) :
    normalizedJacobian A B (r,p) = jacobian (faceSignedNormalChart A B) (r • p) := by
  rw [normalizedJacobian_eq hn]
  have hs : DifferentiableAt ℝ (fun q : Four => r • q) p :=
    (r • ContinuousLinearMap.id ℝ Four).differentiableAt
  have hn' : DifferentiableAt ℝ (fun q => faceSignedNormalized A B (r,q)) p := by
    have he : (fun q => faceSignedNormalized A B (r,q)) =
        fun q : Four => r⁻¹ • faceSignedNormalChart A B (r • q) :=
      funext (faceSignedNormalized_eq hr A B)
    rw [he]
    exact (hQ.comp p hs).const_smul r⁻¹
  ext a i
  rw [← d4_coord hn', ← d4_coord hQ]
  have he : coordinate a ∘ (fun q => faceSignedNormalized A B (r,q)) =
      fun q : Four => r⁻¹ * coordinate a (faceSignedNormalChart A B (r • q)) := by
    funext q
    rw [Function.comp_apply, faceSignedNormalized_eq hr, map_smul]
    rfl
  rw [he]
  change d4 (fun q => r⁻¹ * (coordinate a ∘ faceSignedNormalChart A B) (r • q)) i p = _
  rw [signedScale_d4_const ((coordinate a).differentiableAt.comp (r • p) hQ),
    inv_mul_cancel₀ hr.ne', one_mul]

private theorem scalarJet_of_rescaled {F f : Function4} {r w V D W : ℝ} {p : Four}
    (hr : 0 < r) (hw : 0 < w)
    (hF : FaceCartesianScalarJet F p V D W)
    (h : F =ᶠ[𝓝 p] fun q => w * f (r • q)) :
    FaceCartesianScalarJet f (r • p) (V/w) (D/(w*r)) (W/(w*r^2)) := by
  have hcan (q : Four) : r⁻¹ • (r • q) = q := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hcan' (q : Four) : r • (r⁻¹ • q) = q := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  let G : Function4 := fun q => w⁻¹ * F (r⁻¹ • q)
  have hL : Continuous (fun q : Four => r⁻¹ • q) := continuous_const_smul r⁻¹
  have hL' : ContDiffAt ℝ 2 (fun q : Four => r⁻¹ • q) (r • p) :=
    (r⁻¹ • ContinuousLinearMap.id ℝ Four).contDiff.contDiffAt
  have hF' : ContDiffAt ℝ 2 F (r⁻¹ • (r • p)) := by simpa only [hcan] using hF.smooth
  have hG : ContDiffAt ℝ 2 G (r • p) := contDiffAt_const.mul (hF'.comp (r • p) hL')
  have hGerm : f =ᶠ[𝓝 (r • p)] G := by
    have h' : F =ᶠ[𝓝 (r⁻¹ • (r • p))] fun q => w * f (r • q) := by rwa [hcan]
    exact (hL.continuousAt.tendsto.eventually h').mono fun q hq => by
      change f q = w⁻¹ * F (r⁻¹ • q)
      change F (r⁻¹ • q) = w * f (r • (r⁻¹ • q)) at hq
      rw [hq, hcan', ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
  have hf := hG.congr_of_eventuallyEq hGerm
  have hD (i : Index) : d4 F i =ᶠ[𝓝 p] d4 (fun q => w * f (r • q)) i :=
    (h.fderiv (𝕜 := ℝ)).mono fun _ hq => congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 i)) hq
  refine ⟨(le_div_iff₀ hw).2 ?_, fun i => (le_div_iff₀ (mul_pos hw hr)).2 ?_,
    fun i j => (le_div_iff₀ (mul_pos hw (sq_pos_of_pos hr))).2 ?_, hf⟩
  · have hV := hF.value
    rw [h.self_of_nhds, abs_mul, abs_of_pos hw, mul_comm] at hV
    exact hV
  · have hFi := hF.first i
    rw [(hD i).self_of_nhds, signedScale_d4_const (hf.differentiableAt two_ne_zero),
      abs_mul, abs_of_pos (mul_pos hw hr), mul_comm] at hFi
    exact hFi
  · have he := congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 j)) ((hD i).fderiv_eq (𝕜 := ℝ))
    change d4 (d4 F i) j p = d4 (d4 (fun q => w * f (r • q)) i) j p at he
    have hFi := hF.second i j
    rw [he, signedScale_d4_second hf, abs_mul, abs_of_pos (mul_pos hw (sq_pos_of_pos hr)),
      mul_comm] at hFi
    exact hFi

private theorem signedDet_smooth {S : Set (ℝ × Four)} {M : ℝ × Four → Tensor}
    (h : ∀ i j, ContDiffOn ℝ 2 (fun z => M z i j) S) :
    ContDiffOn ℝ 2 (fun z => (M z).det) S := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => h (σ j) j)

private theorem signedInverse_smooth {S : Set (ℝ × Four)} {M : ℝ × Four → Tensor}
    (h : ∀ i j, ContDiffOn ℝ 2 (fun z => M z i j) S)
    (hD : ∀ z ∈ S, (M z).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ 2 (fun z => (M z)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  refine ((signedDet_smooth h).inv hD).mul (signedDet_smooth ?_)
  intro a b
  by_cases ha : a = j
  · subst a
    simpa only [Matrix.updateRow_self] using
      (contDiffOn_const (c := (Pi.single i (1 : ℝ) : Index → ℝ) b))
  · simpa only [Matrix.updateRow_ne ha] using h a b

/-- Uniform signed-normal coordinate and inverse frame rates on both
positive-radius face types. The signed coefficients specify the
normalized normal column and may have either orientation.
The constants are independent of the point and direction on the face. -/
theorem faceSignedNormalChart_transition_bounds {A B : ℝ → ℝ} {I : Set ℝ} {R : ℝ}
    (hI : IsOpen I) (hIR : Icc 0 R ⊆ I) (hA : ContDiffOn ℝ 3 A I) (hB : ContDiffOn ℝ 3 B I)
    (hAn : ∀ r ∈ Icc 0 R, A r ≠ 0) :
    ∃ J ≥ 0, ∃ L ≥ 0, ∀ x : Space3, 0 < ‖x‖ → ‖x‖ ≤ R →
      let p : Four := (0,x)
      let Q := faceSignedNormalChart A B
      let M := faceSignedNormalFrame A B
      Q p = p ∧ ContDiffAt ℝ 2 Q p ∧
        (∀ a i, |d4 (coordinate a ∘ Q) i p| ≤ J) ∧
        (∀ a i j, |d4 (d4 (coordinate a ∘ Q) i) j p| ≤ J/‖x‖) ∧
        ∀ a b, FaceCartesianScalarJet (fun q => M q a b) p L (L/‖x‖) (L/‖x‖^2) := by
  let K : Set (ℝ × Four) := Icc 0 R ×ˢ ({0} ×ˢ sphere (0 : Space3) 1)
  let S : Set (ℝ × Four) := {z | z.2.2 ≠ 0 ∧ z.1 * ‖z.2.2‖ ∈ I}
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_singleton.prod (isCompact_sphere _ _))
  have hS : IsOpen S := (isOpen_ne.preimage continuous_snd.snd).inter
    (hI.preimage (continuous_fst.mul continuous_snd.snd.norm))
  have hN (z : ℝ × Four) (hz : z ∈ K) : ‖z.2.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2.2
  have hKS : K ⊆ S := fun z hz => ⟨norm_ne_zero_iff.mp ((hN z hz).trans_ne one_ne_zero),
    by rw [hN z hz, mul_one]; exact hIR hz.1⟩
  have hF := faceSignedNormalized_smooth hI hA hB
  have hEntry (a : Index) : ContDiffOn ℝ 3
      (fun z => coordinate a (faceSignedNormalized A B z)) S :=
    (coordinate a).contDiff.comp_contDiffOn hF
  have hMat (a b : Index) : ContDiffOn ℝ 2 (fun z => normalizedJacobian A B z a b) S :=
    sliceD_smooth hS (n := 2) (by exact hEntry a) b
  have hDet (z : ℝ × Four) (hz : z ∈ K) : (normalizedJacobian A B z).det ≠ 0 := by
    rcases z with ⟨r,⟨t,x⟩⟩
    have ht : t = 0 := hz.2.1
    subst t
    have hA' := (hA.contDiffAt (hI.mem_nhds (hIR hz.1))).differentiableAt (by norm_num)
    have hB' := (hB.contDiffAt (hI.mem_nhds (hIR hz.1))).differentiableAt (by norm_num)
    rw [normalizedJacobian_eq ((hF.contDiffAt (hS.mem_nhds (hKS hz))).differentiableAt
      (by norm_num)), normalizedJacobian_base (hN _ hz) hA' hB']
    exact normalColumnMap_det_ne_zero (hAn r hz.1) x
  let U := S ∩ (fun z => (normalizedJacobian A B z).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U := (signedDet_smooth hMat).continuousOn.isOpen_inter_preimage
    hS isClosed_singleton.isOpen_compl
  have hKU : K ⊆ U := fun z hz => ⟨hKS hz,hDet z hz⟩
  have hInv (i : Index × Index) : ContDiffOn ℝ 2
      (fun z => (normalizedJacobian A B z)⁻¹ i.1 i.2) U :=
    signedInverse_smooth (fun a b => (hMat a b).mono inter_subset_left)
      (fun _ hz => hz.2) i.1 i.2
  obtain ⟨J,hJ,hCoord⟩ := compact_slice_coordinate_jets hK hS hKS
    (fun a => (hEntry a).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  obtain ⟨L,hL,hFrame⟩ := compact_slice_coordinate_jets hK hU hKU hInv
  refine ⟨J,hJ,L,hL,fun x hx hxR => ?_⟩
  let r := ‖x‖
  let n : Space3 := r⁻¹ • x
  let p : Four := (0,n)
  have hn : ‖n‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    inv_mul_cancel₀ hx.ne']
  have hp : (r,p) ∈ K := ⟨⟨hx.le,hxR⟩,rfl,mem_sphere_zero_iff_norm.mpr hn⟩
  have hP : r • p = (0,x) := by
    change (r * 0, r • (r⁻¹ • x)) = _
    rw [mul_zero, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  have hReal : (0 : ℝ) < r⁻¹ := inv_pos.mpr hx
  have hC (a : Index) : FaceCartesianScalarJet
      (coordinate a ∘ faceSignedNormalChart A B) (0,x) (J/r⁻¹) J (J/r) := by
    have he : (fun q => coordinate a (faceSignedNormalized A B (r,q))) =ᶠ[𝓝 p]
        fun q => r⁻¹ * (coordinate a ∘ faceSignedNormalChart A B) (r • q) :=
      .of_forall fun q => by
        change coordinate a (faceSignedNormalized A B (r,q)) =
          r⁻¹ * coordinate a (faceSignedNormalChart A B (r • q))
        rw [faceSignedNormalized_eq (r := r) hx, map_smul]
        rfl
    have hJet := scalarJet_of_rescaled hx hReal (hCoord r p hp a) he
    rwa [hP, inv_mul_cancel₀ hx.ne', div_one, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hx.ne', one_mul] at hJet
  have hNear : ∀ᶠ q in 𝓝 p, (r,q) ∈ S :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hS.mem_nhds (hKS hp))
  have hQ (q : Four) (hq : (r,q) ∈ S) : ContDiffAt ℝ 3 (faceSignedNormalChart A B) (r • q) := by
    have hArg : ‖(r • q).2‖ ∈ I := by
      change ‖r • q.2‖ ∈ I
      rw [norm_smul_pos_space hx]
      exact hq.2
    exact faceSignedNormalChart_smooth
      (show (r • q).2 ≠ 0 from smul_ne_zero hx.ne' hq.1)
      (hA.contDiffAt (hI.mem_nhds hArg)) (hB.contDiffAt (hI.mem_nhds hArg))
  have hQs : ContDiffAt ℝ 2 (faceSignedNormalChart A B) (0,x) := by
    simpa only [hP] using (hQ p (hKS hp)).of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)
  refine ⟨by simp [faceSignedNormalChart], hQs, fun a i => (hC a).first i,
    fun a i j => (hC a).second i j, fun a b => ?_⟩
  have he : (fun q => (normalizedJacobian A B (r,q))⁻¹ a b) =ᶠ[𝓝 p]
      fun q => 1 * faceSignedNormalFrame A B (r • q) a b :=
    hNear.mono fun q hq => by
      change (normalizedJacobian A B (r,q))⁻¹ a b = 1 * faceSignedNormalFrame A B (r • q) a b
      rw [normalizedJacobian_scale (r := r) hx
        ((hF.contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num))
        ((hQ q hq).differentiableAt (by norm_num)), faceSignedNormalFrame, one_mul]
  have hJet := scalarJet_of_rescaled (r := r) (f := fun q => faceSignedNormalFrame A B q a b)
    hx one_pos (hFrame r p hp (a,b)) he
  simpa only [hP, div_one, one_mul] using hJet

/-- Averaging the areal lapse coefficient gives the smooth representative
of (V/r) on the entire signed radial interval. -/
def faceSignedArealAverage (k : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, k (t*r)

/-- The transverse-time coefficient, with (ε) the sign of the negative
mixed metric coefficient in the areal quotient chart. -/
def faceSignedArealA (ε : ℝ) (k : ℝ → ℝ) (r : ℝ) : ℝ := ε * (k r)⁻¹

/-- The transverse-radial coefficient, using the regular representative
of (V/r) at the vertex. -/
def faceSignedArealB (k : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(faceSignedArealAverage k r / (2 * k r))

private theorem faceSignedArealAverage_smooth {k : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (h0 : (0 : ℝ) ∈ I) (hk : ContDiffOn ℝ 3 k I) :
    ContDiffOn ℝ 3 (faceSignedArealAverage k) I := by
  let f : ℝ × ℝ → ℝ := fun p => p.2 * p.1
  have hf : ContDiff ℝ 3 f := contDiff_snd.mul contDiff_fst
  refine QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral hI
    (hI.preimage hf.continuous) (f := k ∘ f) ?_ (hk.comp hf.contDiffOn (fun _ hp => hp))
  intro p hp
  change p.2*p.1 ∈ I
  have h := hconv h0 hp.1 (sub_nonneg.mpr hp.2.2) hp.2.1 (sub_add_cancel 1 p.2)
  simpa [smul_eq_mul] using h

private theorem faceSignedArealAverage_eq {k V : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (h0 : V 0 = 0) (hc : ContinuousOn V (Icc 0 r)) (hk : ContinuousOn k (Icc 0 r))
    (hd : ∀ s ∈ Ioo 0 r, HasDerivAt V (k s) s) :
    faceSignedArealAverage k r = V r / r := by
  rw [faceSignedArealAverage, intervalIntegral.integral_comp_mul_right k hr.ne',
    zero_mul, one_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le hc hd
      (hk.intervalIntegrable_of_Icc hr.le), h0, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem extend_radial_interval {S : Set ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hS : IsOpen S) (hRS : Icc 0 R ⊆ S) :
    ∃ I : Set ℝ, IsOpen I ∧ Convex ℝ I ∧ Icc 0 R ⊆ I ∧ I ⊆ S := by
  obtain ⟨ε,hε,hth⟩ := isCompact_Icc.exists_thickening_subset_open hS hRS
  refine ⟨Ioo (-ε) (R+ε), isOpen_Ioo, convex_Ioo _ _, fun r hr => ?_, fun r hr => hth ?_⟩
  · exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · rw [mem_thickening_iff]
    rcases le_or_gt 0 r with hr₀ | hr₀
    · rcases le_or_gt r R with hrR | hrR
      · exact ⟨r,⟨hr₀,hrR⟩,by simpa using hε⟩
      · exact ⟨R,⟨hR,le_rfl⟩,by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrR)]; linarith [hr.2]⟩
    · exact ⟨0,⟨le_rfl,hR⟩,by rw [Real.dist_eq, sub_zero, abs_of_neg hr₀]; linarith [hr.1]⟩

/-- The intrinsic transition rates on a regular vertex-to-rim areal
quotient chart, with either sign for its transverse convention. -/
theorem faceSignedAreal_transition_bounds {k : ℝ → ℝ} {R ε : ℝ} {S : Set ℝ} (hR : 0 ≤ R)
    (hε : ε ≠ 0) (hS : IsOpen S) (hRS : Icc 0 R ⊆ S) (hk : ContDiffOn ℝ 3 k S)
    (hn : ∀ r ∈ S, k r ≠ 0) :
    ∃ J ≥ 0, ∃ L ≥ 0, ∀ x : Space3, 0 < ‖x‖ → ‖x‖ ≤ R →
      let p : Four := (0,x)
      let Q := faceSignedNormalChart (faceSignedArealA ε k) (faceSignedArealB k)
      let M := faceSignedNormalFrame (faceSignedArealA ε k) (faceSignedArealB k)
      Q p = p ∧ ContDiffAt ℝ 2 Q p ∧
        (∀ a i, |d4 (coordinate a ∘ Q) i p| ≤ J) ∧
        (∀ a i j, |d4 (d4 (coordinate a ∘ Q) i) j p| ≤ J/‖x‖) ∧
        ∀ a b, FaceCartesianScalarJet (fun q => M q a b) p L (L/‖x‖) (L/‖x‖^2) := by
  obtain ⟨I,hI,hconv,hIR,hIS⟩ := extend_radial_interval hR hS hRS
  have h0 : (0 : ℝ) ∈ I := hIR ⟨le_rfl,hR⟩
  have hK := hk.mono hIS
  have hNk (r : ℝ) (hr : r ∈ I) : k r ≠ 0 := hn r (hIS hr)
  exact faceSignedNormalChart_transition_bounds hI hIR
    (contDiffOn_const.mul (hK.inv hNk))
    ((faceSignedArealAverage_smooth hI hconv h0 hK).div (contDiffOn_const.mul hK)
       (fun r hr => mul_ne_zero (by norm_num) (hNk r hr)) |>.neg)
    (fun r hr => mul_ne_zero hε (inv_ne_zero (hNk r (hIR hr))))

section CanonicalFuture

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b : ℝ} {z : Label}

/-- The actual future-face normal coordinates in the canonical areal
Cartesian chart with increasing areal radius. -/
def faceCanonicalFutureNormalChart (D : QG.Canonical.Null.Diamond e b z) : Four → Four :=
  let k := fun r => D.k (0,r)
  faceSignedNormalChart (faceSignedArealA 1 k) (faceSignedArealB k)

/-- The corresponding inverse Jacobian acting on displacement components. -/
def faceCanonicalFutureNormalFrame (D : QG.Canonical.Null.Diamond e b z) : Metric4 :=
  let k := fun r => D.k (0,r)
  faceSignedNormalFrame (faceSignedArealA 1 k) (faceSignedArealB k)

private theorem future_k_smooth (D : QG.Canonical.Null.Diamond e b z) :
    ∃ S : Set ℝ, IsOpen S ∧ Icc 0 D.rim ⊆ S ∧
      ContDiffOn ℝ 3 (fun r => D.k (0,r)) S ∧ ∀ r ∈ S, D.k (0,r) ≠ 0 := by
  obtain ⟨δ,hδ,_,hSmooth,hVertex⟩ := D.upper.vertex
  let q : ℝ → ℝ × ℝ := fun r => (0,r)
  let U := Ioo (-δ) δ
  let P := q ⁻¹' D.patch
  have hL : ContDiff ℝ 3 q := contDiff_const.prodMk contDiff_id
  have hU : IsOpen U := isOpen_Ioo
  have hP : IsOpen P := D.chart.1.preimage hL.continuous
  have hV : ContDiffOn ℝ 3 (D.k ∘ q) U :=
    (hSmooth 3).2.1.comp hL.contDiffOn (fun r hr => ⟨⟨by linarith, hδ⟩,hr⟩)
  have hF : ContDiffOn ℝ 3 (D.k ∘ q) P :=
    (D.chart.2.2.1 3).2.1.comp hL.contDiffOn (fun _ h => h)
  have hE : ContDiffOn ℝ 3 (D.k ∘ q) (U ∪ P) := by
    intro r hr
    rcases hr with hr | hr
    · exact (hV.contDiffAt (hU.mem_nhds hr)).contDiffWithinAt
    · exact (hF.contDiffAt (hP.mem_nhds hr)).contDiffWithinAt
  let S := (U ∪ P) ∩ (D.k ∘ q) ⁻¹' {0}ᶜ
  have hS : IsOpen S := hE.continuousOn.isOpen_inter_preimage (hU.union hP)
    isClosed_singleton.isOpen_compl
  refine ⟨S,hS,fun r hr => ?_, hE.mono inter_subset_left, fun _ hr => hr.2⟩
  rcases hr.1.eq_or_lt with h | h
  · subst r
    have h0 : (0 : ℝ) ∈ U := ⟨by linarith, hδ⟩
    have h1 := (hVertex 0 h0).2.2.2.2.1
    exact ⟨Or.inl h0,by change D.k (0,0) ≠ 0; rw [h1]; exact one_ne_zero⟩
  · have hp := D.chart.2.1 ⟨h,hr.2⟩
    exact ⟨Or.inr hp,(D.chart.2.2.2 (0,r) hp).1.ne'⟩

private theorem future_average_eq (D : QG.Canonical.Null.Diamond e b z) {r : ℝ}
    (hr : r ∈ Ioc 0 D.rim) : faceSignedArealAverage (fun s => D.k (0,s)) r = D.V (0,r)/r := by
  obtain ⟨δ,hδ,_,hSmooth,hVertex⟩ := D.upper.vertex
  let q : ℝ → ℝ × ℝ := fun s => (0,s)
  have hQ (s : ℝ) : ContDiffAt ℝ 1 q s := contDiffAt_const.prodMk contDiffAt_id
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hV0 := (hVertex 0 h0).2.2.2.2.2
  have hVcont₀ : ContinuousAt (fun s => D.V (0,s)) 0 :=
    (((hSmooth 1).2.2.1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨h0,h0⟩)).comp 0
      (hQ 0)).continuousAt
  have hVD (s : ℝ) (hs : s ∈ Ioc 0 r) :
      HasDerivAt (fun s => D.V (0,s)) (D.k (0,s)) s := by
    have hs' : s ∈ Ioc 0 D.rim := ⟨hs.1,hs.2.trans hr.2⟩
    have hp := D.chart.2.1 hs'
    have hG := D.chart.2.2.2 (0,s) hp
    have hEq := hG.2.2.1
    exact hEq ▸ (differentiableAt_of_deriv_ne_zero (hEq.trans_ne hG.1.ne')).hasDerivAt
  obtain ⟨S,hS,hRS,hk,_⟩ := future_k_smooth D
  have hk' := hk.continuousOn.mono ((Icc_subset_Icc_right hr.2).trans hRS)
  refine faceSignedArealAverage_eq hr.1 hV0 (fun s hs => ?_) hk'
    (fun s hs => hVD s ⟨hs.1,hs.2.le⟩)
  rcases hs.1.eq_or_lt with h | h
  · subst s
    exact hVcont₀.continuousWithinAt
  · exact (hVD s ⟨h,hs.2⟩).continuousAt.continuousWithinAt

/-- The rates hold uniformly down to the tip on the actual upper face
and through its original rim at areal radius (D.rim). -/
theorem faceCanonicalFutureNormalChart_transition_bounds (D : QG.Canonical.Null.Diamond e b z) :
    ∃ J ≥ 0, ∃ L ≥ 0, ∀ y : Space3, 0 < ‖y‖ → ‖y‖ ≤ D.rim →
      let p : Four := (0,y)
      let Q := faceCanonicalFutureNormalChart D
      let M := faceCanonicalFutureNormalFrame D
      Q p = p ∧ ContDiffAt ℝ 2 Q p ∧
        (∀ a i, |d4 (coordinate a ∘ Q) i p| ≤ J) ∧
        (∀ a i j, |d4 (d4 (coordinate a ∘ Q) i) j p| ≤ J/‖y‖) ∧
        ∀ a b, FaceCartesianScalarJet (fun q => M q a b) p L (L/‖y‖) (L/‖y‖^2) := by
  obtain ⟨S,hS,hRS,hk,hn⟩ := future_k_smooth D
  exact faceSignedAreal_transition_bounds D.regular.2.2.2.2.2.1.le one_ne_zero hS hRS hk hn

/-- The canonical areal Cartesian chart interpreted in the original ADM
spacetime, by the literal radial map at the direction of its spatial part. -/
def faceArealCartesianADM (q : QuotientPoint → QuotientPoint) (p : Four) : Four :=
  radialMap q (faceCartesianUR p) (faceCartesianDirection p.2)

private theorem faceArealCartesianADM_normal_germ
    (q : QuotientPoint → QuotientPoint) (A B : ℝ → ℝ) {r : ℝ} (hr : 0 < r)
    {n : Space3} (hn : ‖n‖ = 1) :
    (fun s : ℝ => faceArealCartesianADM q (faceSignedNormalChart A B (s,r • n))) =ᶠ[𝓝 0]
      fun s => radialMap q (s*A r,r+s*B r) n := by
  have hN : ‖r • n‖ = r := by rw [norm_smul_pos_space hr, hn, mul_one]
  have hP : ∀ᶠ s : ℝ in 𝓝 0, (1 + s*B r/r) > 0 := by
    have hc : ContinuousAt (fun s : ℝ => 1 + s * B r / r) 0 := by fun_prop
    exact hc.preimage_mem_nhds (Ioi_mem_nhds (by norm_num))
  filter_upwards [hP] with s hs
  have hh : 0 < (1 + s*B r/r) * r := mul_pos hs hr
  rw [faceArealCartesianADM, faceSignedNormalChart, hN, smul_smul]
  have hrt : (1 + s*B r/r) * r = r + s*B r := by field_simp [hr.ne']
  have hn' : faceCartesianDirection (((1 + s*B r/r) * r) • n) = n := by
    change ‖((1 + s*B r/r) * r) • n‖⁻¹ • (((1 + s*B r/r) * r) • n) = n
    rw [norm_smul_pos_space hh, hn, mul_one, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  change radialMap q (s*A r, ‖((1+s*B r/r)*r) • n‖)
    (faceCartesianDirection (((1+s*B r/r)*r) • n)) = _
  rw [hn', norm_smul_pos_space hh, hn, mul_one, hrt]

/-- The signed-normal column of the ambient areal chart in ADM
spacetime, with its original quotient frame and orientation coefficient. -/
theorem faceSignedArealADM_normal_deriv {q : QuotientPoint → QuotientPoint}
    {k : ℝ → ℝ} {ε r V : ℝ} (hr : 0 < r) {n : Space3} (hn : ‖n‖ = 1)
    (hq : ContDiffAt ℝ 1 q (0,r)) (hAvg : faceSignedArealAverage k r = V/r) :
    HasDerivAt (fun s : ℝ => faceArealCartesianADM q
      (faceSignedNormalChart (faceSignedArealA ε k) (faceSignedArealB k) (s,r • n)))
      (polarFrame q (0,r) n (ε*(k r)⁻¹, -(V/r) / (2 * k r)) 0) 0 := by
  let A := faceSignedArealA ε k
  let B := faceSignedArealB k
  have hB : B r = -(V/r) / (2 * k r) := by simp only [B, faceSignedArealB, hAvg, neg_div]
  have hA : A r = ε*(k r)⁻¹ := rfl
  have hDiff : DifferentiableAt ℝ (fun a => radialMap q a n) (0,r) :=
    (hq.fst.prodMk (hq.snd.smul contDiffAt_const)).differentiableAt one_ne_zero
  have hLine : HasDerivAt (fun s : ℝ => (s*A r,r+s*B r)) (A r,B r) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (A r)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).mul_const (B r)).const_add r))
  have hBase : ((0 : ℝ)*A r,r+(0 : ℝ)*B r) = (0,r) := by simp
  have hF' : HasFDerivAt (fun a => radialMap q a n) (fderiv ℝ (fun a => radialMap q a n) (0,r))
      ((0 : ℝ)*A r,r+(0 : ℝ)*B r) := hBase.symm ▸ hDiff.hasFDerivAt
  have h := (hF'.comp_hasDerivAt 0 hLine).congr_of_eventuallyEq
    (faceArealCartesianADM_normal_germ q A B hr hn)
  simpa only [hA, hB, polarFrame, inner_zero_right, zero_smul, sub_zero, smul_zero,
    Prod.mk_zero_zero, add_zero] using h

/-- In original ADM spacetime, the new ambient normal coordinate
differentiates to exactly the normalized transverse frame of the
canonical upper chart. This is the frame in the upper ADM-to-raw theorem. -/
theorem faceCanonicalFutureNormalChart_normal_deriv
    (D : QG.Canonical.Null.Diamond e b z) {r : ℝ} (hr : r ∈ Ioc 0 D.rim)
    {n : Space3} (hn : ‖n‖ = 1) :
    HasDerivAt (fun s : ℝ => faceArealCartesianADM D.q
      (faceCanonicalFutureNormalChart D (s,r • n)))
      (polarFrame D.q (0,r) n ((D.k (0,r))⁻¹, -(D.V (0,r)/r) / (2 * D.k (0,r))) 0) 0 := by
  have hp := D.chart.2.1 hr
  simpa only [faceCanonicalFutureNormalChart, one_mul] using
    (faceSignedArealADM_normal_deriv (ε := 1) hr.1 hn
      ((D.chart.2.2.1 1).1.contDiffAt (D.chart.1.mem_nhds hp)) (future_average_eq D hr))

set_option maxHeartbeats 800000 in
/-- The actual upper normalized map transfers the angular Cartesian
prices to the same signed displacement used at the upper cut. -/
theorem faceCanonicalFutureNormalChart_displacement_jet
    (D : QG.Canonical.Null.Diamond e b z) :
    ∃ J ≥ 0, ∃ L ≥ 0, ∀ (y : Space3) (X : Four → Four) (V F W : ℝ),
      0 < ‖y‖ → ‖y‖ ≤ D.rim →
      FaceMoveDisplacementCoordinateBound X (0,y) V (F/‖y‖) (W/‖y‖^2) →
      let A := 4*J*F
      let B := 4*J*F+16*J^2*W
      FaceMoveDisplacementCoordinateBound
        (faceSignedCartesianDisplacement (faceCanonicalFutureNormalChart D)
          (faceCanonicalFutureNormalFrame D) X) (0,y)
        (4*L*V) ((4*L*(V+A))/‖y‖) ((4*L*(V+2*A+B))/‖y‖^2) := by
  obtain ⟨J,hJ,L,hL,h⟩ := faceCanonicalFutureNormalChart_transition_bounds D
  refine ⟨J,hJ,L,hL,fun y X V F W hy hyR hX => ?_⟩
  let p : Four := (0,y)
  let Q := faceCanonicalFutureNormalChart D
  let M := faceCanonicalFutureNormalFrame D
  obtain ⟨hId,hQ,hFirst,hSecond,hFrame⟩ := h y hy hyR
  have hFix : Q p = p := hId
  have hr : (Q p).2 ≠ 0 := by
    rw [hFix]
    exact norm_ne_zero_iff.mp hy.ne'
  have hSecond' : ∀ a i j, |d4 (d4 (coordinate a ∘ Q) i) j p| ≤ J/‖(Q p).2‖ :=
    fun a i j => by simpa only [hFix] using hSecond a i j
  have hM (a b : Index) : FaceCartesianScalarJet (fun q => M q a b) p L
      (L/‖(Q p).2‖) (L/‖(Q p).2‖^2) := by simpa only [hFix] using hFrame a b
  have hBase : FaceMoveDisplacementCoordinateBound X (Q p) V (F/‖(Q p).2‖) (W/‖(Q p).2‖^2) :=
    by simpa only [hFix] using hX
  have hout := faceSignedCartesianDisplacement_jet (p := p) (Q := Q) (M := M) (X := X)
    (Xsigned := faceSignedCartesianDisplacement Q M X) hr hQ hFirst hSecond' hM hBase EventuallyEq.rfl
  simpa only [hFix] using hout

end CanonicalFuture


section CanonicalPast

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {b : ℝ} {z : Label}

/-- The outgoing areal quotient chart on the original canonical past
face, with its transverse coordinate increasing to the past.
The radial profile of (k) is defined on an open collar through the
vertex and rim, and (V/r) is the regular areal coefficient. -/
structure FaceCanonicalPastArealChart (D : QG.Canonical.Null.Diamond e b z) where
  rim : ℝ
  rim_pos : 0 < rim
  q : QuotientPoint → QuotientPoint
  k : ℝ → ℝ
  V : ℝ → ℝ
  strip : Set ℝ
  strip_open : IsOpen strip
  radial_subset : Icc 0 rim ⊆ strip
  k_smooth : ContDiffOn ℝ 3 k strip
  k_nonzero : ∀ r ∈ strip, k r ≠ 0
  q_smooth : ∀ r ∈ Ioc 0 rim, ContDiffAt ℝ 3 q (0,r)
  ends : q (0,0) = (D.past,0) ∧ q (0,rim) = (0,b)
  oriented : ∀ r ∈ Ioc 0 rim, 0 < (q (0,r)).2 ∧ 0 < deriv (fun s => (q (0,s)).1) r
  arealCoefficient : ∀ r ∈ Ioc 0 rim, faceSignedArealAverage k r = V r/r
  face : ∀ r ∈ Ioc 0 rim, ∀ n : Space3, ‖n‖ = 1 →
    QG.Canonical.Null.nullBoundary D.g D.slab (D.past,0) (radialMap q (0,r) n)
  pullback : ∀ r ∈ Ioc 0 rim, ∀ n : Space3, ‖n‖ = 1 →
    let p := radialMap q (0,r) n
    let X := polarFrame q (0,r) n
    ∀ v w u l, metricPair (D.g p) (X v u) (X w l) =
      -k r * (V r/r*v.1*w.1 - v.1*w.2 - v.2*w.1) +
        r^2 * (⟪u,l⟫_ℝ - ⟪n,u⟫_ℝ * ⟪n,l⟫_ℝ)

/-- The past signed normal coordinates after supplying the outgoing
quotient chart on the same diamond. -/
def faceCanonicalPastNormalChart {D : QG.Canonical.Null.Diamond e b z}
    (P : FaceCanonicalPastArealChart D) : Four → Four :=
  faceSignedNormalChart (faceSignedArealA (-1) P.k) (faceSignedArealB P.k)

/-- The inverse Jacobian of the past signed normal chart. -/
def faceCanonicalPastNormalFrame {D : QG.Canonical.Null.Diamond e b z}
    (P : FaceCanonicalPastArealChart D) : Metric4 :=
  faceSignedNormalFrame (faceSignedArealA (-1) P.k) (faceSignedArealB P.k)

/-- The same radial transition orders on the actual outgoing face,
conditional on its areal quotient chart. -/
theorem faceCanonicalPastNormalChart_transition_bounds {D : QG.Canonical.Null.Diamond e b z}
    (P : FaceCanonicalPastArealChart D) :
    ∃ J ≥ 0, ∃ L ≥ 0, ∀ y : Space3, 0 < ‖y‖ → ‖y‖ ≤ P.rim →
      let p : Four := (0,y)
      let Q := faceCanonicalPastNormalChart P
      let M := faceCanonicalPastNormalFrame P
      Q p = p ∧ ContDiffAt ℝ 2 Q p ∧
        (∀ a i, |d4 (coordinate a ∘ Q) i p| ≤ J) ∧
        (∀ a i j, |d4 (d4 (coordinate a ∘ Q) i) j p| ≤ J/‖y‖) ∧
        ∀ a b, FaceCartesianScalarJet (fun q => M q a b) p L (L/‖y‖) (L/‖y‖^2) :=
  faceSignedAreal_transition_bounds P.rim_pos.le (by norm_num) P.strip_open P.radial_subset
    P.k_smooth P.k_nonzero

/-- The outgoing normal coordinate in original ADM spacetime has the
normalized transverse first jet for the original past face. -/
theorem faceCanonicalPastNormalChart_normal_deriv {D : QG.Canonical.Null.Diamond e b z}
    (P : FaceCanonicalPastArealChart D) {r : ℝ} (hr : r ∈ Ioc 0 P.rim)
    {n : Space3} (hn : ‖n‖ = 1) :
    let p := radialMap P.q (0,r) n
    let X := polarFrame P.q (0,r) n
    let N := X (-(P.k r)⁻¹, -(P.V r/r) / (2*P.k r)) 0
    let l := X (0,1) 0
    HasDerivAt (fun s : ℝ => faceArealCartesianADM P.q
      (faceCanonicalPastNormalChart P (s,r • n))) N 0 ∧
    metricPair (D.g p) N l = -1 ∧ metricPair (D.g p) N N = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simpa only [faceCanonicalPastNormalChart, neg_mul, one_mul] using
      (faceSignedArealADM_normal_deriv (ε := -1) hr.1 hn
        ((P.q_smooth r hr).of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)) (P.arealCoefficient r hr))
  · rw [P.pullback r hr n hn]
    have hk := P.k_nonzero r (P.radial_subset ⟨hr.1.le,hr.2⟩)
    simp [hk]
  · rw [P.pullback r hr n hn]
    simp only [inner_zero_right, mul_zero, sub_zero, add_zero]
    field_simp [P.k_nonzero r (P.radial_subset ⟨hr.1.le,hr.2⟩)]
    ring

end CanonicalPast

end QG.Scalar.Laboratory
