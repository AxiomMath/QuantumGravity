import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisMove
import QG.Scalar.Measurements.NullFaces.Charts.FaceCoordinateNoether

/-! The homogeneous Cartesian Ricci equation for the original flat Green pair. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff d4_comm_at d4_smooth_at traceAdjust)
open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply d4_sum matrixD matrixD_apply)
open QG.ScalarModel.Null (Completion Seed lie movePoints)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private vacuumTensor vacuumConnection from QG.Scalar.Measurements.Area.VacuumArea
open private faceVacuumSign faceVacuumTensor_entries from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceAxisMove
open private metricSecond connectionNumeratorSecond inverseDerivative inverseDerivativeVariation
  connectionDerivativeVariation from QG.Scalar.Fields.Peierls.MetricWaveVariation
open private traceAdjust_traceAdjust from QG.Scalar.Geometry.Spacetime.HarmonicEinstein
open private dadd from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem flatFaceRicci_const (G : Tensor) (m : Metric4) (p : Four) (i j : Index) :
    ricciVariation (fun _ => G) m p i j =
      ∑ a, ((∑ b, G⁻¹ a b * connectionNumeratorSecond m p a b j i) / 2 -
        (∑ b, G⁻¹ a b * connectionNumeratorSecond m p j b a i) / 2) := by
  have hfirst (k : Index) : matrixD (fun _ => G) k p = 0 := by
    ext a b
    simp [matrixD_apply,d4]
  have hc (a b : Index) (l : Index) :
      d4 (fun _ : Four => G a b) l = 0 := by
    funext q
    simp [d4]
  have hsecond (k l a b : Index) : metricSecond (fun _ => G) p k l a b = 0 := by
    rw [metricSecond,hc]
    change (fderiv ℝ (fun _ : Four => (0 : ℝ)) p) (unit4 k) = 0
    simp
  have hN (b i j : Index) : connectionNumerator (fun _ => G) p b i j = 0 := by
    simp [connectionNumerator,d4]
  have hN₂ (k b i j : Index) : connectionNumeratorSecond (fun _ => G) p k b i j = 0 := by
    simp [connectionNumeratorSecond,hsecond]
  simp [ricciVariation,ricciVariationQuadratic,vacuumConnection,connectionDerivativeVariation,
    connectionDerivativeVariationLower,inverseDerivative,hfirst,hN,hN₂,raise]

private theorem flatFaceRicci_sub (G : Tensor) {m n : Metric4} {p : Four}
    (hm : ∀ i j, ContDiffAt ℝ 2 (fun q => m q i j) p)
    (hn : ∀ i j, ContDiffAt ℝ 2 (fun q => n q i j) p) :
    ricciVariation (fun _ => G) (m - n) p =
      ricciVariation (fun _ => G) m p - ricciVariation (fun _ => G) n p := by
  have hv (i j : Index) :
      (fun q => (m - n) q i j) =
        affineScalar (fun q => m q i j) (fun q => n q i j) (-1) := by
    funext q
    simp [affineScalar,sub_eq_add_neg]
  have h₂ (k l i j : Index) :
      metricSecond (m - n) p k l i j = metricSecond m p k l i j - metricSecond n p k l i j := by
    rw [metricSecond,hv,d4_d4_affine (hm i j) (hn i j)]
    simp only [neg_one_mul,← sub_eq_add_neg,metricSecond]
  have hC (k b i j : Index) :
      connectionNumeratorSecond (m - n) p k b i j =
        connectionNumeratorSecond m p k b i j - connectionNumeratorSecond n p k b i j := by
    simp only [connectionNumeratorSecond,h₂]
    ring
  ext i j
  simp only [Matrix.sub_apply,flatFaceRicci_const,hC,mul_sub,Finset.sum_sub_distrib,sub_div]
  ring

/-- Equality of the two literal Einstein source rows on the original slab
gives zero linearized Ricci tensor for their advanced-minus-retarded metric. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_ricci
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ p : Four, p.1 ∈ D.slab → ricciVariation D.g (A-R).1 p = 0 := by
  intro D J R A hR hA p hp
  let G := vacuumTensor
  have hv : SeedVacuumFaceGeometry D τ := P.vacuum_face hχ hz
  clear_value D
  have hg : D.g = fun _ => G := hv.metric
  have hφ : D.field = 0 := hv.scalar
  have hDiag : G = Matrix.diagonal faceVacuumSign := by
    ext i j
    rw [Matrix.diagonal_apply,show G i j = _ from faceVacuumTensor_entries i j]
    split <;> simp_all
  have hdet : G.det < 0 := by
    rw [hDiag,Matrix.det_diagonal,Fin.prod_univ_succ]
    norm_num [faceVacuumSign,Fin.succ_ne_zero]
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet.ne
  have hsym : G.IsSymm := QG.Scalar.Geometry.ADM.assemble_symm _ _ _ Matrix.isSymm_one
  have hzero (i : Index) : d4 (0 : Function4) i = 0 := by
    funext q
    change (fderiv ℝ (fun _ : Four => (0 : ℝ)) q) (unit4 i) = 0
    simp
  have hsol : ScalarModel.fieldEq c (fun _ => G) (0 : Function4) p = 0 := by
    simp [ScalarModel.fieldEq,raise,ein,ricci,riemann,vacuumConnection,contract,stress,box,hzero,d4]
    rw [show (fun _ _ : Index => (0 : ℝ)) = 0 from rfl]
    simp
  have hO : IsOpen ((Prod.fst : Four → ℝ) ⁻¹' D.slab) := D.regular.1.preimage continuous_fst
  have hm (V : Source) (hV : ∀ n : ℕ, ContDiffOn ℝ n V.1 (Prod.fst ⁻¹' D.slab))
      (i j : Index) : ContDiffAt ℝ 2 (fun q => V.1 q i j) p :=
    contDiffAt_metric_iff.mp ((hV 2).contDiffAt (hO.mem_nhds hp)) i j
  have hs (V : Source) (hV : ContDiffOn ℝ 2 V.2 (Prod.fst ⁻¹' D.slab)) :
      ContDiffAt ℝ 2 V.2 p := hV.contDiffAt (hO.mem_nhds hp)
  have hM (V : Source) (hV : ∀ n : ℕ, ContDiffOn ℝ n V.1 (Prod.fst ⁻¹' D.slab))
      (hS : ContDiffOn ℝ 2 V.2 (Prod.fst ⁻¹' D.slab))
      (hD : HasDerivAt (fun t : ℝ => ScalarModel.fieldEq c (D.g + t • V.1) (D.field + t • V.2) p)
        (J.1 p,J.2 p) 0) :
      raise G ((-c.gamma⁻¹) • traceAdjust G (ricciVariation (fun _ => G) V.1 p)) = J.1 p := by
    rw [hg,hφ] at hD
    have h0 : ContDiffAt ℝ 2 (0 : Function4) p :=
      contDiffAt_const (c := (0 : ℝ))
    have h := hasDerivAt_fieldEq_at_solution (g := fun _ => G) (φ := (0 : Function4))
      (fun _ _ => contDiffAt_const) (hm V hV) h0 (hs V hS) hu hsym hsol
    dsimp only at h
    have hT : Matrix.of (metricScalarRicciVariation c.gamma (fun _ => G) V.1 0 V.2 p) =
        ricciVariation (fun _ => G) V.1 p := by
      ext i j
      simp [metricScalarRicciVariation,hzero]
    rw [hT] at h
    exact congrArg Prod.fst (h.unique hD)
  let T₁ := ricciVariation (fun _ => G) A.1 p
  let T₂ := ricciVariation (fun _ => G) R.1 p
  have hJ : raise G ((-c.gamma⁻¹) • traceAdjust G T₁) =
      raise G ((-c.gamma⁻¹) • traceAdjust G T₂) :=
    (hM A (fun m => (hA.1 m).1) (hA.1 2).2 (hA.2 p hp).2.1).trans
      (hM R (fun m => (hR.1 m).1) (hR.1 2).2 (hR.2 p hp).2.1).symm
  have hRaise (V : Tensor) : G * raise G V * G = V := by
    calc
      G * raise G V * G = (G * G⁻¹) * V * (G⁻¹ * G) := by
        simp only [raise, Matrix.mul_assoc]
      _ = V := by
        rw [Matrix.mul_nonsing_inv _ hu,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul,Matrix.mul_one]
  have hE := congrArg (fun V : Tensor => G * V * G) hJ
  change G * raise G _ * G = G * raise G _ * G at hE
  rw [hRaise,hRaise] at hE
  have hγ := neg_ne_zero.mpr (inv_ne_zero (QG.Geometry.gamma_pos c).ne')
  have hTrace : traceAdjust G T₁ = traceAdjust G T₂ := smul_right_injective Tensor hγ hE
  have hT := congrArg (traceAdjust G) hTrace
  rw [traceAdjust_traceAdjust G T₁ hu hsym,traceAdjust_traceAdjust G T₂ hu hsym] at hT
  rw [hg]
  change ricciVariation (fun _ => G) (A.1-R.1) p = 0
  rw [flatFaceRicci_sub G (hm A (fun m => (hA.1 m).1)) (hm R (fun m => (hR.1 m).1))]
  exact sub_eq_zero.mpr hT

/-- On any open Cartesian region, the Lie variation of the constant
background is C² and has zero linearized Ricci tensor. -/
theorem flatFaceRicci_lie {S : Set Four} (hS : IsOpen S) {p : Four} (hp : p ∈ S)
    {G : Tensor} (hG : G.IsSymm) {ξ : Four → Four} (hξ : ContDiffOn ℝ 3 ξ S) :
    let L := lie (fun _ => G) ξ
    (∀ i j, ContDiffAt ℝ 2 (fun q => L q i j) p) ∧ ricciVariation (fun _ => G) L p = 0 := by
  intro L
  let A (j : Index) (q : Four) := ∑ k, G k j * at4 (ξ q) k
  have hCoord {q : Four} (hq : q ∈ S) (k : Index) :
      ContDiffAt ℝ 3 (fun z => at4 (ξ z) k) q := by
    simpa only [Function.comp_def,coordinate_apply] using
      (coordinate k).contDiff.contDiffAt.comp q (hξ.contDiffAt (hS.mem_nhds hq))
  have hA {q : Four} (hq : q ∈ S) (j : Index) : ContDiffAt ℝ 3 (A j) q :=
    ContDiffAt.sum fun k _ => contDiffAt_const.mul (hCoord hq k)
  have hA' {q : Four} (hq : q ∈ S) (i j : Index) : ContDiffAt ℝ 2 (d4 (A j) i) q :=
    ((hA hq j).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hcomp {q : Four} (hq : q ∈ S) (i j : Index) :
      d4 (A j) i q = ∑ k, G k j * d4 (fun z => at4 (ξ z) k) i q := by
    rw [show A j = (fun z => ∑ k, G k j * at4 (ξ z) k) by rfl, d4_sum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [QG.Scalar.Geometry.Gauge.d4_mul (differentiableAt_const _)
        ((hCoord hq k).differentiableAt (by norm_num))]
      simp [d4]
    · exact fun k _ => ((hCoord hq k).differentiableAt (by norm_num)).const_mul _
  have hEntry {q : Four} (hq : q ∈ S) (i j : Index) :
      L q i j = d4 (A j) i q + d4 (A i) j q := by
    have hz (k : Index) : d4 (fun _ : Four => G i j) k q = 0 := by simp [d4]
    simp only [L,lie,Matrix.of_apply,hz,mul_zero,hcomp hq,Finset.sum_add_distrib,
      Finset.sum_const_zero,zero_add]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hG.apply k i]
  have hEntry' {q : Four} (hq : q ∈ S) (l a b : Index) :
      d4 (fun z => L z a b) l q = d4 (d4 (A b) a) l q + d4 (d4 (A a) b) l q := by
    have he : (fun z => L z a b) =ᶠ[𝓝 q] fun z => d4 (A b) a z + d4 (A a) b z := by
      filter_upwards [hS.mem_nhds hq] with z hz
      exact hEntry hz a b
    have hd := congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 l)) (he.fderiv_eq (𝕜 := ℝ))
    exact hd.trans (dadd ((hA' hq a b).differentiableAt two_ne_zero)
      ((hA' hq b a).differentiableAt two_ne_zero) l)
  refine ⟨fun i j => ?_,?_⟩
  · apply ((hA' hp i j).add (hA' hp j i)).congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds hp] with z hz
    exact hEntry hz i j
  have hEntry'' (k l a b : Index) :
      metricSecond L p k l a b =
        d4 (d4 (d4 (A b) a) l) k p + d4 (d4 (d4 (A a) b) l) k p := by
    have he : d4 (fun z => L z a b) l =ᶠ[𝓝 p]
        fun z => d4 (d4 (A b) a) l z + d4 (d4 (A a) b) l z := by
      filter_upwards [hS.mem_nhds hp] with z hz
      exact hEntry' hz l a b
    have hd := congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 k)) (he.fderiv_eq (𝕜 := ℝ))
    exact hd.trans (dadd ((d4_smooth_at (hA' hp a b) l).differentiableAt one_ne_zero)
      ((d4_smooth_at (hA' hp b a) l).differentiableAt one_ne_zero) k)
  have hInner (k i j b : Index) :
      d4 (d4 (d4 (A b) i) j) k p = d4 (d4 (d4 (A b) j) i) k p := by
    have he : d4 (d4 (A b) i) j =ᶠ[𝓝 p] d4 (d4 (A b) j) i := by
      filter_upwards [hS.mem_nhds hp] with z hz
      exact d4_comm_at ((hA hz b).of_le (by norm_num)) i j
    exact congrArg (fun F : Four →L[ℝ] ℝ => F (unit4 k)) (he.fderiv_eq (𝕜 := ℝ))
  have hN (k b i j : Index) :
      connectionNumeratorSecond L p k b i j = 2 * d4 (d4 (d4 (A b) i) j) k p := by
    unfold connectionNumeratorSecond
    rw [hEntry'',hEntry'',hEntry'',hInner k j i b,hInner k b i j,hInner k b j i]
    ring
  ext i j
  rw [flatFaceRicci_const,Matrix.zero_apply]
  refine Finset.sum_eq_zero fun a _ => sub_eq_zero.mpr ?_
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hN,hN,hInner a j i b,hInner j a i b,d4_comm_at (hA' hp i b) j a]

/-- The Cartesian vacuum equation for the same moved Green field used
by the face reads. The displacement needs only local C³ regularity. -/
theorem SeedDiamondRawInputs.vacuum_signedGreen_move_ricci
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {τ b : ℝ}
    (P : SeedDiamondRawInputs e (0 : Label) τ b) {χ : Test} {shape : ℝ}
    (hχ : Completion χ) (hz : Seed c χ (0,shape) 0) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∀ {S : Set Four} {p : Four} {ξ : Four → Four},
        IsOpen S → p ∈ S → p.1 ∈ D.slab → ContDiffOn ℝ 3 ξ S →
          ricciVariation D.g (movePoints D.g D.field (A-R) ξ).1 p = 0 := by
  intro D J R A hR hA S p ξ hS hp hDate hξ
  have hv : SeedVacuumFaceGeometry D τ := P.vacuum_face hχ hz
  have hVac : ricciVariation D.g (A-R).1 p = 0 :=
    P.vacuum_signedGreen_ricci hχ hz hR hA p hDate
  clear_value D
  let G := vacuumTensor
  let L := lie (fun _ => G) ξ
  let M := (A-R).1
  have hG : G.IsSymm := QG.Scalar.Geometry.ADM.assemble_symm _ _ _ Matrix.isSymm_one
  have hOpen : IsOpen ((Prod.fst : Four → ℝ) ⁻¹' D.slab) := D.regular.1.preimage continuous_fst
  have hM : ∀ i j, ContDiffAt ℝ 2 (fun q => M q i j) p :=
    contDiffAt_metric_iff.mp
      (((hA.1 2).1.sub (hR.1 2).1).contDiffAt (hOpen.mem_nhds hDate))
  obtain ⟨hL,hLie⟩ := flatFaceRicci_lie hS hp hG hξ
  have hML : ∀ i j, ContDiffAt ℝ 2 (fun q => (M + L) q i j) p := fun i j =>
    (hM i j).add (hL i j)
  have h := flatFaceRicci_sub G hML hL
  rw [add_sub_cancel_right,hLie,sub_zero] at h
  rw [hv.metric] at hVac ⊢
  change ricciVariation (fun _ => G) (M + L) p = 0
  exact h.symm.trans hVac

end QG.Scalar.Laboratory
