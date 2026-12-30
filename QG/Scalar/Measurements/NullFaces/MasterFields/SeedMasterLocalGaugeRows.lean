import QG.Scalar.Measurements.NullFaces.Flux.SeedPolarLieEntries

/-! Residual gauge equations near a positive areal sphere. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint radialMap polarFrame lie)
open QG.Canonical.Null (Diamond tangentBlock tangentMix)
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFaceScreen_normal flatFaceScreen_trace from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiCancellation

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

def seedMasterLocalLie (D : Diamond e b z) (v : Source) (ξ : Four → Four)
    (p : QuotientPoint) : Prop :=
  ∀ᶠ a in 𝓝 p, a ∈ D.patch ∧ ∀ n : Angle,
    let q := radialMap D.q a n.val
    let t := polarFrame D.q a n.val (0,1) 0
    ContDiffAt ℝ 2 ξ q ∧ v.1 q = lie D.g ξ q ∧ v.2 q = fderiv ℝ D.field q (ξ q) ∧
    metricPair (v.1 q) t t = 0 ∧ (∀ i, tangentMix D v.1 a n.val (0,1) i = 0) ∧
    (tangentBlock D v.1 a n.val).trace = 0

theorem SeedDiamondRawInputs.seedMaster_localGaugeRows
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {a₀ : QuotientPoint} {ξ : Four → Four} {v : Source}
    (hNear : seedMasterLocalLie (P.realize hχ hz) v ξ a₀) :
    let D := P.realize hχ hz
    let X := P.polarLieCoordinate ξ
    ∀ᶠ a in 𝓝 a₀, a ∈ D.patch ∧ ∀ n : Angle,
      let p : FlatFaceRayPoint := (a,n.val)
      let d := fderiv ℝ X p
      let R : FlatFaceRayPoint := ((0,1),0)
      (d R).1.1 = 0 ∧
      (∀ i : Axis, a.2^2*⟪(d R).2,flatFaceScreen n.val (axis i)⟫_ℝ =
        D.k a*(flatFaceAngularD X p i).1.1) ∧
      2*(X p).1.2 = -a.2*flatFaceRayDivergence (fun q => (X q).2) p := by
  intro D X
  filter_upwards [hNear] with a ha
  refine ⟨ha.1,fun n => ?_⟩
  let p : FlatFaceRayPoint := (a,n.val)
  let d := fderiv ℝ X p
  let R₀ : FlatFaceRayPoint := ((0,1),0)
  let S (i : Axis) := flatFaceScreen n.val (axis i)
  let L := lie D.g ξ
  have hn := mem_sphere_zero_iff_norm.mp n.property
  have hξ := (ha.2 n).1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have hξ' : ContDiffAt ℝ (↑(1 : ℕ)) ξ (radialMap P.q a n.val) := hξ
  have hSmooth := (P.polarLieCoordinate_smooth ⟨ha.1.1,ha.1.2.1⟩ ha.1.2.2
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) 1 (by
      simpa only [seedBondiParametrize,show seedBondiUnit n.val = n.val by
        simp [seedBondiUnit,hn]] using hξ')).differentiableAt_one
  have hLie := (ha.2 n).2.1
  have hMetric := (ha.2 n).2.2.2
  have hk := (D.chart.2.2.2 a ha.1).1.ne'
  have hr : 0 < a.2 := ha.1.2.2
  have hT (i : Axis) := flatFaceScreen_normal n.val hn (axis i)
  have hFrame (i : Axis) : polarFrame D.q a n.val 0 (S i) = polarFrame D.q a n.val 0 (axis i) := by
    have hSi : ⟪n.val,S i⟫_ℝ = 0 := hT i
    simp only [polarFrame,hSi,zero_smul,sub_zero]
    rfl
  have hD (i : Axis) := P.polarLieMetric_radialMixed hχ hz (p := p) ha.1 hn hξ (hT i)
  refine ⟨?_,fun i => ?_,?_⟩
  · have he := (hD 0).1
    have hz₀ := hMetric.1
    change metricPair (v.1 (radialMap D.q a n.val))
      (polarFrame D.q a n.val (0,1) 0) (polarFrame D.q a n.val (0,1) 0) = 0 at hz₀
    rw [hLie] at hz₀
    change metricPair (L (radialMap D.q a n.val))
      (polarFrame D.q a n.val (0,1) 0) (polarFrame D.q a n.val (0,1) 0) =
      -2*D.k a*(d R₀).1.1 at he
    rw [hz₀] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (mul_ne_zero (by norm_num) hk)
  · have he := (hD i).2.1
    have hz₀ := hMetric.2.1 i
    change metricPair (v.1 (radialMap D.q a n.val))
      (polarFrame D.q a n.val (0,1) 0) (polarFrame D.q a n.val 0 (axis i)) = 0 at hz₀
    rw [hLie] at hz₀
    change metricPair (L (radialMap D.q a n.val))
      (polarFrame D.q a n.val (0,1) 0) (polarFrame D.q a n.val 0 (S i)) =
      a.2^2*⟪(d R₀).2,S i⟫_ℝ - D.k a*(flatFaceAngularD X p i).1.1 at he
    rw [hFrame i,hz₀] at he
    exact sub_eq_zero.mp he.symm
  · have hDiag (i : Axis) : tangentBlock D v.1 a n.val i i =
        2*a.2*(X p).1.2*⟪S i,S i⟫_ℝ +
        2*a.2^2*⟪S i,(flatFaceAngularD X p i).2⟫_ℝ := by
      change metricPair (v.1 (radialMap D.q a n.val))
        (polarFrame D.q a n.val 0 (axis i)) (polarFrame D.q a n.val 0 (axis i)) = _
      rw [hLie,← hFrame i]
      rw [← real_inner_comm (S i) (flatFaceAngularD X p i).2]
      exact P.polarLieMetric_angularDiagonal hχ hz (p := p) ha.1 hn hξ (hT i)
    have hDiv (i : Axis) : (flatFaceAngularD (fun q => (X q).2) p i) =
        (flatFaceAngularD X p i).2 := by
      unfold flatFaceAngularD
      rw [hSmooth.hasFDerivAt.snd.fderiv]
      rfl
    have htrace := hMetric.2.2
    change (∑ i : Axis, tangentBlock D v.1 a n.val i i) = 0 at htrace
    simp only [hDiag,Finset.sum_add_distrib,← Finset.mul_sum] at htrace
    change 2*a.2*(X p).1.2*(∑ i : Axis, ⟪S i,S i⟫_ℝ) +
      2*a.2^2*(∑ i : Axis, ⟪S i,(flatFaceAngularD X p i).2⟫_ℝ) = 0 at htrace
    rw [flatFaceScreen_trace n.val hn] at htrace
    have hFact : 2*a.2*(2*(X p).1.2+a.2*flatFaceRayDivergence (fun q => (X q).2) p) = 0 := by
      unfold flatFaceRayDivergence
      simp only [hDiv]
      linarith only [htrace]
    have hZero := (mul_eq_zero.mp hFact).resolve_left (mul_ne_zero (by norm_num) hr.ne')
    linarith only [hZero]

end QG.Scalar.Laboratory
