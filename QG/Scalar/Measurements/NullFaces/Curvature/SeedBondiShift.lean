import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

/-! The original curved raw metric rows and the same Cartesian correction
on all modes of its positive-radius chart. -/

noncomputable section

open Set Filter QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Geometry.Gauge (coordinate coordinate_apply)
open private flatFaceScreen_smooth from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiAmplitudes

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

def seedBondiRawRR (q : QuotientPoint → QuotientPoint) (H : FlatFaceRayPoint → Tensor)
    (p : FlatFaceRayPoint) : ℝ :=
  metricPair (H p) (seedBondiRayTangent q (0,1) p) (seedBondiRayTangent q (0,1) p)

def seedBondiRawRA (q : QuotientPoint → QuotientPoint) (H : FlatFaceRayPoint → Tensor)
    (p : FlatFaceRayPoint) : Space3 :=
  WithLp.toLp 2 fun i =>
    metricPair (H p) (seedBondiRayTangent q (0,1) p) (seedBondiScreen q (axis i) p)

def seedBondiRawTrace (q : QuotientPoint → QuotientPoint) (H : FlatFaceRayPoint → Tensor)
    (p : FlatFaceRayPoint) : ℝ :=
  ∑ i : Axis, metricPair (H p) (seedBondiScreen q (axis i) p) (seedBondiScreen q (axis i) p)

private theorem seedBondi_pair_smooth {S : Set FlatFaceRayPoint} {m : ℕ}
    {H : FlatFaceRayPoint → Tensor} {V W : FlatFaceRayPoint → Four}
    (hH : ContDiffOn ℝ m H S) (hV : ContDiffOn ℝ m V S) (hW : ContDiffOn ℝ m W S) :
    ContDiffOn ℝ m (fun p => metricPair (H p) (V p) (W p)) S := by
  let E : Tensor ≃L[ℝ] (Index → Index → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hh (i j : Index) := contDiffOn_pi.mp (contDiffOn_pi.mp (E.contDiff.comp_contDiffOn hH) i) j
  have hCoord {f : FlatFaceRayPoint → Four} (hf : ContDiffOn ℝ m f S) (i : Index) :
      ContDiffOn ℝ m (fun p => at4 (f p) i) S := by
    simpa only [Function.comp_def,coordinate_apply] using (coordinate i).contDiff.comp_contDiffOn hf
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((hh i j).mul (hCoord hV i)).mul (hCoord hW j)

theorem SeedDiamondRawInputs.bondiScreen_smooth
    (P : SeedDiamondRawInputs e z τ b) (w : Space3) (m : ℕ) :
    ContDiffOn ℝ m (seedBondiScreen P.q w) (seedAxis_region P.U P.S) :=
  contDiffOn_const.prodMk ((P.bondiRadiusRatio.1 m).smul
    ((flatFaceScreen_smooth w).comp contDiff_snd).contDiffOn)

theorem SeedDiamondRawInputs.bondiRawRows_smooth
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor} {m : ℕ}
    (hH : ContDiffOn ℝ m H (seedAxis_region P.U P.S)) :
    ContDiffOn ℝ m (seedBondiRawRR P.q H) (seedAxis_region P.U P.S) ∧
    ContDiffOn ℝ m (seedBondiRawRA P.q H) (seedAxis_region P.U P.S) ∧
    ContDiffOn ℝ m (seedBondiRawTrace P.q H) (seedAxis_region P.U P.S) := by
  have hL := P.bondiRayTangent_smooth (0,1) m
  have hS (i : Axis) := P.bondiScreen_smooth (axis i) m
  exact ⟨seedBondi_pair_smooth hH hL hL,
    (contDiffOn_piLp 2).mpr (fun i => seedBondi_pair_smooth hH hL (hS i)),
    ContDiffOn.sum fun i _ => seedBondi_pair_smooth hH (hS i) (hS i)⟩

def seedBondiCorrectionCore (q : QuotientPoint → QuotientPoint)
    (k : QuotientPoint → ℝ) (H : FlatFaceRayPoint → Tensor) (p : FlatFaceRayPoint) : Four :=
  let rr := seedBondiRawRR q H
  let rA := seedBondiRawRA q H
  let tr := seedBondiRawTrace q H
  let K := k ∘ Prod.fst
  let α := seedBondiAlpha rr K p
  let β := seedBondiBeta rr K tr rA p
  let Y := seedBondiAngular rr K rA p
  α • seedBondiRayTangent q (1,0) p + β • seedBondiRayTangent q (0,1) p +
    (0,seedBondiRadiusRatio q p • flatFaceScreen p.2 Y)

theorem SeedDiamondRawInputs.bondiCorrectionCore_smooth
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S)) (m : ℕ) :
    ContDiffOn ℝ m (seedBondiCorrectionCore P.q P.fields.k H) (seedAxis_region P.U P.S) := by
  have h0 : (0:ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hk (l : ℕ) : ContDiffOn ℝ l (P.fields.k ∘ Prod.fst) (seedAxis_region P.U P.S) :=
    (contDiffOn_infty.mp P.fields.smooth.1 l).comp contDiffOn_fst (fun _ hp => hp.1)
  have hn (p : FlatFaceRayPoint) (hp : p ∈ seedAxis_region P.U P.S) :
      (P.fields.k ∘ Prod.fst) p ≠ 0 := (P.fields.k_pos p.1 hp.1).ne'
  have hR (l : ℕ) := P.bondiRawRows_smooth (hH l)
  have hα := seedBondiAlpha_smooth P.open_u P.open_s P.convex_s h0 (hR m).1 (hk m) hn
  have hβ := seedBondiBeta_smooth P.open_u P.open_s P.convex_s h0
    (hR (m+2)).1 (hk (m+2)) hn (hR (m+1)).2.1 (hR m).2.2
  have hY := seedBondiAngular_smooth P.open_u P.open_s P.convex_s h0
    (hR (m+1)).1 (hk (m+1)) hn (hR m).2.1
  have hProj := hY.sub ((contDiffOn_snd.inner ℝ hY).smul contDiffOn_snd)
  exact ((hα.smul (P.bondiRayTangent_smooth (1,0) m)).add
    (hβ.smul (P.bondiRayTangent_smooth (0,1) m))).add
    (contDiffOn_const.prodMk ((P.bondiRadiusRatio.1 m).smul hProj))

def SeedDiamondRawInputs.bondiReadPoint (P : SeedDiamondRawInputs e z τ b) (p : Four) :
    FlatFaceRayPoint :=
  (Function.invFunOn P.q (P.U ×ˢ P.S) (p.1,‖p.2‖), ‖p.2‖⁻¹ • p.2)

def SeedDiamondRawInputs.bondiCorrection (P : SeedDiamondRawInputs e z τ b)
    (H : FlatFaceRayPoint → Tensor) (p : Four) : Four :=
  let Q := P.bondiReadPoint p
  Q.1.2^3 • seedBondiCorrectionCore P.q P.fields.k H Q

theorem SeedDiamondRawInputs.bondiReadPoint_eq (P : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) :
    P.bondiReadPoint (radialMap P.q a n) = (a,n) := by
  have hρ := (P.fields.orientation a ha hr).1
  have hNorm : ‖(P.q a).2 • n‖ = (P.q a).2 := by
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hn]
  unfold SeedDiamondRawInputs.bondiReadPoint radialMap
  simp only [hNorm,P.injective.leftInvOn_invFunOn ha,smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]

theorem SeedDiamondRawInputs.bondiReadPoint_smooth (P : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) (m : ℕ) :
    ContDiffAt ℝ m P.bondiReadPoint (radialMap P.q a n) := by
  let p := radialMap P.q a n
  have hρ := (P.fields.orientation a ha hr).1
  have hNorm : ‖p.2‖ = (P.q a).2 := by
    simp [p,radialMap,norm_smul,Real.norm_eq_abs,abs_of_pos hρ,hn]
  have hne : p.2 ≠ 0 := norm_ne_zero_iff.mp (hNorm.trans_ne hρ.ne')
  have hNormAt : ContDiffAt ℝ m (fun y : Four => ‖y.2‖) p :=
    contDiffAt_snd.norm ℝ hne
  have hLift : ContDiffAt ℝ m (fun y : Four => (y.1,‖y.2‖)) p :=
    contDiffAt_fst.prodMk hNormAt
  have hInv : ContDiffAt ℝ m (Function.invFunOn P.q (P.U ×ˢ P.S)) (p.1,‖p.2‖) := by
    rw [hNorm]
    exact P.bondiChart_inverse_smooth ha hr m
  exact (hInv.comp p hLift).prodMk ((hNormAt.inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_snd)

theorem SeedDiamondRawInputs.bondiCorrection_smooth
    (P : SeedDiamondRawInputs e z τ b) {H : FlatFaceRayPoint → Tensor}
    (hH : ∀ m : ℕ, ContDiffOn ℝ m H (seedAxis_region P.U P.S))
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2)
    {n : Space3} (hn : ‖n‖ = 1) (m : ℕ) :
    ContDiffAt ℝ m (P.bondiCorrection H) (radialMap P.q a n) := by
  have hRead := P.bondiReadPoint_smooth ha hr hn m
  have hCore := (P.bondiCorrectionCore_smooth hH m).contDiffAt
    ((seedAxis_region_open P.open_u P.open_s).mem_nhds
      (show P.bondiReadPoint (radialMap P.q a n) ∈ seedAxis_region P.U P.S from
        P.bondiReadPoint_eq ha hr hn ▸ ⟨ha,mem_univ _⟩))
  exact (hRead.fst.snd.pow 3).smul (hCore.comp _ hRead)

end QG.Scalar.Laboratory
