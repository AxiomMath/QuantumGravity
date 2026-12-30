import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMetric
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedSphereFields

/-! Local smoothness and the four physical reads of the reconstructed
Cartesian perturbation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame)
open QG.Canonical.Null (tangentBlock tangentMix)
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private seedMasterBackMetric_eval from QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackMetric

set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The reconstruction preserves the common order of differentiability
of the five fields at a positive ray point. -/
theorem seedMasterBackMetric_smoothAt (P : SeedDiamondRawInputs e z τ b)
    {L W ψ : FlatFaceRayPoint → ℝ} {m : FlatFaceRayPoint → Space3} {B : FlatFaceRayPoint → Mat3}
    {a : QuotientPoint} (ha : a ∈ P.U ×ˢ P.S) (hr : 0 < a.2) {n : Space3} (hn : ‖n‖ = 1)
    {j : ℕ∞} (hL : ContDiffAt ℝ j L (a,n)) (hW : ContDiffAt ℝ j W (a,n))
    (hψ : ContDiffAt ℝ j ψ (a,n)) (hm : ContDiffAt ℝ j m (a,n))
    (hB : ContDiffAt ℝ j B (a,n)) :
    let p := radialMap P.q a n
    let v := seedMasterBackMetric P L W ψ m B
    ContDiffAt ℝ j v.1 p ∧ ContDiffAt ℝ j v.2 p := by
  intro p v
  let Q := P.bondiReadPoint
  have hQp : Q p = (a,n) := P.bondiReadPoint_eq ha hr hn
  have hQInf : ContDiffAt ℝ ∞ Q p :=
    contDiffAt_infty.mpr fun r => P.bondiReadPoint_smooth ha hr hn r
  have hQ : ContDiffAt ℝ j Q p := hQInf.of_le (by simp)
  have hD (i : Index) : ContDiffAt ℝ j (fun q => fderiv ℝ Q q (unit4 i)) p :=
    ((hQInf.fderiv_right (m := ∞) (by simp)).of_le (by simp)).clm_apply contDiffAt_const
  have hRadius : ContDiffAt ℝ j (fun q => (Q q).1.2) p := hQ.fst.snd
  have hRadius₀ : (Q p).1.2 ≠ 0 := by rw [hQp]; exact hr.ne'
  have hNear := (P.open_u.prod P.open_s).mem_nhds ha
  have hk₀ : ContDiffAt ℝ j P.fields.k (Q p).1 := by
    rw [hQp]
    exact (P.fields.smooth.1.contDiffAt hNear).of_le (by simp)
  have hV₀ : ContDiffAt ℝ j P.fields.V (Q p).1 := by
    rw [hQp]
    exact (P.fields.smooth.2.1.contDiffAt hNear).of_le (by simp)
  have hk := hk₀.comp p hQ.fst
  have hV := hV₀.comp p hQ.fst
  have hLq := (hQp.symm ▸ hL).comp p hQ
  have hWq := (hQp.symm ▸ hW).comp p hQ
  have hmq := (hQp.symm ▸ hm).comp p hQ
  have hBq : ContDiffAt ℝ j (B ∘ Q) p := (hQp.symm ▸ hB).comp p hQ
  have hEntry (i k : Axis) : ContDiffAt ℝ j (fun q => B (Q q) i k) p := by
    let E : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
    exact contDiffAt_pi.mp (contDiffAt_pi.mp (E.contDiff.contDiffAt.comp p hBq) i) k
  refine ⟨contDiffAt_metric_iff.mpr ?_,(hQp.symm ▸ hψ).comp p hQ⟩
  intro i k
  simp_rw [show ∀ q, v.1 q i k = _ from fun q => seedMasterBackMetric_eval P L W ψ m B q i k]
  have hU (i : Index) (j : Axis) : ContDiffAt ℝ _ (fun q => (fderiv ℝ Q q (unit4 i)).2 j) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp p (hD i).snd
  have hScreen : ContDiffAt ℝ j (fun q => ∑ t : Axis, ∑ u : Axis,
      (fderiv ℝ Q q (unit4 i)).2 t * B (Q q) t u * (fderiv ℝ Q q (unit4 k)).2 u) p :=
    ContDiffAt.sum fun t _ => ContDiffAt.sum fun u _ => ((hU i t).mul (hEntry t u)).mul (hU k u)
  have hCross := ((hD i).fst.fst.mul (hD k).fst.snd).add ((hD i).fst.snd.mul (hD k).fst.fst)
  have hScalar := ((hV.div hRadius hRadius₀).mul hLq).add (hWq.div hRadius hRadius₀)
  have hLead := hk.neg.mul
    (((hScalar.mul (hD i).fst.fst).mul (hD k).fst.fst).add (hLq.mul hCross))
  exact ((hLead.sub ((hD i).fst.fst.mul (hmq.inner ℝ (hD k).snd))).sub
    ((hD k).fst.fst.mul (hmq.inner ℝ (hD i).snd))).add ((hRadius.pow 2).mul hScreen)

theorem seedMasterBackMetric_smoothAtPatch (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    {L W ψ : FlatFaceRayPoint → ℝ} {m : FlatFaceRayPoint → Space3} {B : FlatFaceRayPoint → Mat3}
    {p : Four} (hp : p ∈ seedRicciPhysicalPatch (P.realize hχ hz))
    {j : ℕ∞} (hL : ContDiffAt ℝ j L (P.bondiReadPoint p))
    (hW : ContDiffAt ℝ j W (P.bondiReadPoint p)) (hψ : ContDiffAt ℝ j ψ (P.bondiReadPoint p))
    (hm : ContDiffAt ℝ j m (P.bondiReadPoint p)) (hB : ContDiffAt ℝ j B (P.bondiReadPoint p)) :
    let v := seedMasterBackMetric P L W ψ m B
    ContDiffAt ℝ j v.1 p ∧ ContDiffAt ℝ j v.2 p := by
  obtain ⟨a,ha,n,hn,rfl⟩ := (P.seedRicciPhysicalPatch_geometry hχ hz p).mp hp
  have hRaw : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  have hr : 0 < a.2 := ha.2.2
  have hRead : P.bondiReadPoint (radialMap (P.realize hχ hz).q a n) = (a,n) :=
    P.bondiReadPoint_eq hRaw hr hn
  rw [hRead] at hL hW hψ hm hB
  exact seedMasterBackMetric_smoothAt P hRaw hr hn hL hW hψ hm hB

/-- The original unprojected scalar, lapse, clock, shift and screen reads,
with the radial gauge rows, on every positive ray of the signed diamond. -/
theorem seedMasterBackMetric_reads (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (L W ψ : FlatFaceRayPoint → ℝ) (m : FlatFaceRayPoint → Space3) (B : FlatFaceRayPoint → Mat3)
    {a : QuotientPoint} (ha : a ∈ (P.realize hχ hz).patch)
    {n : Space3} (hn : ‖n‖ = 1) (hm : ⟪m (a,n),n⟫_ℝ = 0)
    (hB : (B (a,n)).IsSymm) (hBt : B (a,n) *ᵥ (fun i => n i) = 0) :
    let D := P.realize hχ hz
    let p := radialMap D.q a n
    let v := seedMasterBackMetric P L W ψ m B
    v.2 p = ψ (a,n) ∧ (v.1 p).IsSymm ∧
      seedRicciLapse D v.1 (a,n) = L (a,n) ∧ seedRicciClock D v.1 (a,n) = W (a,n) ∧
      (∀ i : Axis, seedSphereShift D v.1 i (a,n) = m (a,n) i) ∧
      seedSphereBlock D v.1 (a,n) = B (a,n) ∧
      metricPair (v.1 p) (polarFrame D.q a n (0,1) 0) (polarFrame D.q a n (0,1) 0) = 0 ∧
      ∀ i : Axis, tangentMix D v.1 a n (0,1) i = 0 := by
  intro D p v
  have hRaw : a ∈ P.U ×ˢ P.S := ⟨ha.1,ha.2.1⟩
  have hr : 0 < a.2 := ha.2.2
  have hk : D.k a ≠ 0 := (P.fields.k_pos a hRaw).ne'
  have hFrame := seedMasterBackMetric_frame P L W ψ m B hRaw hr hn hm hB hBt
  change ∀ (v' w' : QuotientPoint) (u l : Space3),
    metricPair (v.1 p) (polarFrame P.q a n v' u) (polarFrame P.q a n w' l) = _ at hFrame
  have hRead : P.bondiReadPoint p = (a,n) := P.bondiReadPoint_eq hRaw hr hn
  have hSym : (v.1 p).IsSymm :=
    seedMasterBackMetric_symmetric P L W ψ m B p (hRead.symm ▸ hB)
  have hL : seedRicciLapse D v.1 (a,n) = L (a,n) := by
    unfold seedRicciLapse
    change -metricPair (v.1 p) (polarFrame P.q a n (1,0) 0) (polarFrame P.q a n (0,1) 0) /
      D.k a = L (a,n)
    rw [hFrame]
    have hkn : P.fields.k a ≠ 0 := hk
    simp [show D.k a = P.fields.k a from rfl, hkn]
  refine ⟨seedMasterBackMetric_scalar P L W ψ m B hRaw hr hn,hSym,hL,?_,?_,?_,?_,?_⟩
  · rw [seedRicciClock,hL]
    change -a.2*metricPair (v.1 p) (polarFrame P.q a n (1,0) 0) (polarFrame P.q a n (1,0) 0) /
      P.fields.k a - P.fields.V a*L (a,n) = W (a,n)
    rw [hFrame]
    simp
    field_simp [hr.ne']
    rw [mul_div_cancel_left₀ _ (show P.fields.k a ≠ 0 from hk)]
    ring
  · intro i
    unfold seedSphereShift tangentMix
    change -metricPair (v.1 p) (polarFrame P.q a n (1,0) 0) (polarFrame P.q a n 0 (axis i)) =
      m (a,n) i
    rw [hFrame]
    simp [axis,EuclideanSpace.inner_single_right]
  · ext i k
    simp only [seedSphereBlock,Matrix.smul_apply,smul_eq_mul,tangentBlock,Matrix.of_apply]
    change (a.2^2)⁻¹ * metricPair (v.1 p) (polarFrame P.q a n 0 (axis i))
      (polarFrame P.q a n 0 (axis k)) = B (a,n) i k
    rw [hFrame]
    simp [axis,PiLp.single_apply,hr.ne']
  · change metricPair (v.1 p) (polarFrame P.q a n (0,1) 0) (polarFrame P.q a n (0,1) 0) = 0
    rw [hFrame]
    simp
  · intro i
    unfold tangentMix
    change metricPair (v.1 p) (polarFrame P.q a n (0,1) 0) (polarFrame P.q a n 0 (axis i)) = 0
    rw [hFrame]
    simp

end QG.Scalar.Laboratory
