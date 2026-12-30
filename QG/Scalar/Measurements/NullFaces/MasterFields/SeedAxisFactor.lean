import QG.Scalar.Measurements.NullFaces.MasterFields.SeedAxisMove
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance

/-! Signed quadratic factor on the original curved cone chart. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Interval Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (linear_expansion)
open private flatFaceRayScale from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiRadial
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance

set_option autoImplicit false
set_option maxHeartbeats 1200000

def seedAxis_region (U I : Set ℝ) : Set FlatFaceRayPoint :=
  (U ×ˢ I) ×ˢ univ

theorem seedAxis_region_open {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) :
    IsOpen (seedAxis_region U I) := (hU.prod hI).prod isOpen_univ

private theorem seedAxis_scale_mem {U I : Set ℝ} (hc : Convex ℝ I) (h0 : 0 ∈ I)
    {p : FlatFaceRayPoint} (hp : p ∈ seedAxis_region U I) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    flatFaceRayScale (p,s) ∈ seedAxis_region U I := by
  refine ⟨⟨hp.1.1,?_⟩,mem_univ _⟩
  simpa only [flatFaceRayScale,smul_eq_mul,mul_zero,zero_add] using
    hc h0 hp.1.2 (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

theorem seedAxis_mean_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) (hc : Convex ℝ I)
    (h0 : 0 ∈ I) {m k : ℕ} {F : FlatFaceRayPoint → E}
    (hF : ContDiffOn ℝ m F (seedAxis_region U I)) :
    ContDiffOn ℝ m (flatFaceRayMean k F) (seedAxis_region U I) := by
  have hO := seedAxis_region_open hU hI
  have hP : ContDiff ℝ m flatFaceRayScale :=
    (contDiff_fst.fst.fst.prodMk (contDiff_snd.mul contDiff_fst.fst.snd)).prodMk contDiff_fst.snd
  exact QG.Scalar.Geometry.Dirichlet.contDiffOn_unitIntegral hO (hO.preimage hP.continuous)
    (f := fun p => p.2^k • F (flatFaceRayScale p))
    (fun p hp => seedAxis_scale_mem hc h0 hp.1 hp.2)
    ((contDiffOn_snd.pow k).smul (hF.comp hP.contDiffOn (fun _ hp => hp)))

theorem seedAxis_radial_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    {m : ℕ} {F : FlatFaceRayPoint → E} (hF : ContDiffOn ℝ (m+1 : ℕ) F (seedAxis_region U I)) :
    ContDiffOn ℝ m (flatFaceRadialD F) (seedAxis_region U I) :=
  (hF.fderiv_of_isOpen (seedAxis_region_open hU hI) (by norm_cast)).clm_apply contDiffOn_const

theorem seedAxis_firstFactor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0 ∈ I) {F : FlatFaceRayPoint → E}
    (hF : ContDiffOn ℝ 1 F (seedAxis_region U I))
    (hVertex : ∀ u ∈ U, ∀ n : Space3, F ((u,0),n) = 0) :
    ∀ p ∈ seedAxis_region U I, F p = p.1.2 • flatFaceRayMean 0 (flatFaceRadialD F) p := by
  rintro ⟨⟨u,r⟩,n⟩ hp
  have hSub : uIcc 0 r ⊆ I := hc.ordConnected.uIcc_subset h0 hp.1.2
  have hSlice : ContinuousOn (fun s => flatFaceRadialD F ((u,s),n)) I :=
    (seedAxis_radial_smooth (m := 0) hU hI hF).continuousOn.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hs => ⟨⟨hp.1.1,hs⟩,mem_univ _⟩)
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => F ((u,s),n)) (f' := fun s => flatFaceRadialD F ((u,s),n))
    (fun s hs => by
      have hm : ((u,s),n) ∈ seedAxis_region U I := ⟨⟨hp.1.1,hSub hs⟩,mem_univ _⟩
      exact flatFaceRadialD_hasDerivAt
        ((hF.contDiffAt ((seedAxis_region_open hU hI).mem_nhds hm)).differentiableAt one_ne_zero))
    ((hSlice.mono hSub).intervalIntegrable)
  rw [hVertex u hp.1.1 n,sub_zero] at hEq
  have hMean := flatFaceRayMean_eq_integral 0 (flatFaceRadialD F) u r n
  simpa only [Nat.zero_add,pow_one,pow_zero,one_smul] using hEq.symm.trans
    (by simpa only [Nat.zero_add,pow_one,pow_zero,one_smul] using hMean.symm)

private theorem seedAxis_secondFactor {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I)
    (hc : Convex ℝ I) (h0 : 0 ∈ I) {F : FlatFaceRayPoint → Tensor}
    (hF : ∀ m : ℕ, ContDiffOn ℝ m F (seedAxis_region U I))
    (hVertex : ∀ u ∈ U, ∀ n : Space3, F ((u,0),n) = 0)
    (hRad : ∀ u ∈ U, ∀ n : Space3, flatFaceRadialD F ((u,0),n) = 0) :
    ∃ K : FlatFaceRayPoint → Tensor, (∀ m : ℕ, ContDiffOn ℝ m K (seedAxis_region U I)) ∧
      ∀ p ∈ seedAxis_region U I, F p = p.1.2^2 • K p := by
  refine ⟨flatFaceRayQuadraticCore F,fun m => ?_,fun p hp => ?_⟩
  · exact seedAxis_mean_smooth hU hI hc h0 (seedAxis_mean_smooth hU hI hc h0
      (seedAxis_radial_smooth hU hI (seedAxis_radial_smooth hU hI (hF (m+2)))))
  · rw [seedAxis_firstFactor hU hI hc h0 (hF 1) hVertex p hp]
    have hD := seedAxis_firstFactor hU hI hc h0 (seedAxis_radial_smooth (m := 1) hU hI (hF 2)) hRad
    change p.1.2 • (∫ s in (0 : ℝ)..1, s^0 • flatFaceRadialD F (flatFaceRayScale (p,s))) =
      p.1.2^2 • (∫ s in (0 : ℝ)..1, s^1 •
        flatFaceRayMean 0 (flatFaceRadialD (flatFaceRadialD F)) (flatFaceRayScale (p,s)))
    rw [intervalIntegral.integral_congr (g := fun s =>
      p.1.2 • (s • flatFaceRayMean 0 (flatFaceRadialD (flatFaceRadialD F)) (flatFaceRayScale (p,s))))]
    · simp only [pow_one,pow_two,← smul_smul]
      rw [intervalIntegral.integral_smul]
    · intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := by simpa using hs
      simp only [pow_zero,one_smul]
      rw [hD _ (seedAxis_scale_mem hc h0 hp hs'),smul_smul]
      have hm : (flatFaceRayScale (p,s)).1.2 = p.1.2*s := mul_comm _ _
      rw [hm]

/-- Factor the moved metric on the full signed seed chart before making
any generator, angular or areal corrections. -/
theorem SeedDiamondRawInputs.signedGreen_axisFactor
    {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ}
    (P : SeedDiamondRawInputs e z τ b) {χ : Test} {p : Param}
    (hχ : Completion χ) (hz : Seed c χ p z) :
    let D := P.realize hχ hz
    ∀ {J R A : Source}, Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      ∃ X : Four → Four, (∀ n : ℕ, ContDiffOn ℝ n X (Prod.fst ⁻¹' D.slab)) ∧
        ∃ K : FlatFaceRayPoint → Tensor,
          (∀ m : ℕ, ContDiffOn ℝ m K ((P.U ×ˢ P.S) ×ˢ univ)) ∧
          ∀ a ∈ P.U ×ˢ P.S, ∀ n : Space3, ((A-R).1 + lie D.g X) (radialMap P.q a n) = a.2^2 • K (a,n) := by
  intro D J R A hR hA
  obtain ⟨X,hX,hAxis⟩ := P.signedGreen_axisMove hχ hz hR hA
  let O : Set Four := Prod.fst ⁻¹' D.slab
  have hO : IsOpen O := D.regular.1.preimage continuous_fst
  let M := (A-R).1 + lie D.g X
  let E : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hh (i j : Index) : ContDiffOn ℝ ∞ (fun p => (A-R).1 p i j) O := by
    apply contDiffOn_infty.mpr
    intro n
    exact contDiffOn_pi.mp (contDiffOn_pi.mp (E.contDiff.comp_contDiffOn ((hA.1 n).1.sub (hR.1 n).1)) i) j
  have hM : ContDiffOn ℝ ∞ M O :=
    E.comp_contDiffOn_iff.mp (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      (hh i j).add (lie_entry_smooth hO (wardBackground_smooth D) (contDiffOn_infty.mpr hX) i j))
  let V (p : FlatFaceRayPoint) := radialMap P.q p.1 p.2
  let F := M ∘ V
  have hV : ContDiffOn ℝ ∞ V (seedAxis_region P.U P.S) := by
    have hq := P.smooth.comp contDiffOn_fst
      (fun (p : FlatFaceRayPoint) (hp : p ∈ seedAxis_region P.U P.S) => hp.1)
    exact hq.fst.prodMk (hq.snd.smul contDiffOn_snd)
  have hF : ContDiffOn ℝ ∞ F (seedAxis_region P.U P.S) :=
    hM.comp hV (fun p hp => P.date p.1 hp.1)
  have h0 : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hVertex (u : ℝ) (hu : u ∈ P.U) (n : Space3) :
      V ((u,0),n) = ((P.q (u,0)).1,0) := by
    simp only [V,radialMap,(P.fields.vertex u hu).1,zero_smul]
  have hf0 (u : ℝ) (hu : u ∈ P.U) (n : Space3) : F ((u,0),n) = 0 := by
    change M (V ((u,0),n)) = 0
    rw [hVertex u hu n]
    exact (hAxis _ (P.date (u,0) ⟨hu,h0⟩)).1
  have hf1 (u : ℝ) (hu : u ∈ P.U) (n : Space3) : flatFaceRadialD F ((u,0),n) = 0 := by
    let t := (P.q (u,0)).1
    have ht : t ∈ D.slab := P.date (u,0) ⟨hu,h0⟩
    let L : Four →L[ℝ] Tensor := fderiv ℝ M (t,0)
    have hL : HasFDerivAt M L (t,0) :=
      ((hM.contDiffAt (hO.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
    have hD (k : Index) : L (unit4 k) = 0 := by
      ext i j
      let l : Tensor →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
        ((ContinuousLinearMap.proj i).comp E.toContinuousLinearMap)
      have hh : HasFDerivAt (fun q => M q i j) (l.comp L) (t,0) := l.hasFDerivAt.comp (t,0) hL
      have he : d4 (fun q => M q i j) k (t,0) = (L (unit4 k)) i j :=
        congrArg (fun f : Four →L[ℝ] ℝ => f (unit4 k)) hh.fderiv
      rw [Matrix.zero_apply,← he]
      exact (hAxis t ht).2 k i j
    have hL0 : L = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      calc
        L y = ∑ k : Index, at4 y k • L (unit4 k) := linear_expansion L y
        _ = 0 := by simp [hD]
        _ = (0 : Four →L[ℝ] Tensor) y := (zero_apply _).symm
    have hp : ((u,(0 : ℝ)),n) ∈ seedAxis_region P.U P.S := ⟨⟨hu,h0⟩,mem_univ _⟩
    have hVN := ((hV.contDiffAt ((seedAxis_region_open P.open_u P.open_s).mem_nhds hp)).differentiableAt (by simp))
    have hMN : HasFDerivAt M L (V ((u,0),n)) := (hVertex u hu n).symm ▸ hL
    have hf : HasFDerivAt F (L.comp (fderiv ℝ V ((u,0),n))) ((u,0),n) :=
      hMN.comp ((u,0),n) hVN.hasFDerivAt
    have hf0' : HasFDerivAt F (0 : FlatFaceRayPoint →L[ℝ] Tensor) ((u,0),n) := by
      simpa only [hL0,ContinuousLinearMap.zero_comp] using hf
    exact congrArg (fun f : FlatFaceRayPoint →L[ℝ] Tensor => f ((0,1),0)) hf0'.fderiv
  obtain ⟨K,hK,hEq⟩ := seedAxis_secondFactor P.open_u P.open_s P.convex_s h0
    (contDiffOn_infty.mp hF) hf0 hf1
  exact ⟨X,hX,K,hK,fun a ha n => hEq (a,n) ⟨ha,mem_univ _⟩⟩

end QG.Scalar.Laboratory
