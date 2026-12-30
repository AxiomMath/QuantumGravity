import QG.Scalar.Measurements.NullFaces.Charts.FaceArealRadialEinstein
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond

/-! The radial Einstein constraint on the original registered incoming face. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Geometry QG.Scalar.Geometry.Gauge Filter Set Matrix
open scoped ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Canonical.BH.FractionSymbol
open private base pole_coords stereoChart stereoChart_smooth stereoChart_pullback stereo_norm stereo
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein

set_option autoImplicit false

private theorem SeedDiamondRawInputs.arealPullback {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {a : QuotientPoint} (ha : a ∈ D.U ×ˢ D.S) (hr : 0 < a.2) :
    let p := facePastArealPole a.1 a.2
    let ψ := stereoChart D.q
    let g := QG.Canonical.waitMetric e [(z,0)] 0
    let f := QG.Canonical.waitScalar e [(z,0)] 0
    let K := D.fields.k
    let E (y : QuotientPoint) := K y * (D.fields.V y / y.2)
    ContDiffAt ℝ 3 ψ p ∧ pullMetric ψ g =ᶠ[𝓝 p] facePastArealMetric (-K) E ∧
      f ∘ ψ =ᶠ[𝓝 p] D.fields.φ ∘ base := by
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  let f := QG.Canonical.waitScalar e [(z,0)] 0
  let P := D.U ×ˢ (D.S ∩ Ioi (0 : ℝ))
  let K := D.fields.k
  let E (y : QuotientPoint) := K y * (D.fields.V y / y.2)
  let Φ := D.fields.φ
  let p := facePastArealPole a.1 a.2
  let ψ := stereoChart D.q
  have hP : IsOpen P := D.open_u.prod (D.open_s.inter isOpen_Ioi)
  have hSub : P ⊆ D.U ×ˢ D.S := fun _ hy => ⟨hy.1,hy.2.1⟩
  have haP : a ∈ P := ⟨ha.1,ha.2,hr⟩
  have hNear := hP.mem_nhds haP
  have hb : base p = a := (pole_coords a.1 a.2).1
  have hBase : ContinuousAt base p := ((coordinate 0).prod (coordinate 1)).continuous.continuousAt
  have hBt : Tendsto base (𝓝 p) (𝓝 a) := hb ▸ hBase
  have hq : ContDiffOn ℝ ∞ D.q P := D.smooth.mono hSub
  have hψ : ContDiffAt ℝ 3 ψ p :=
    stereoChart_smooth (hb.symm ▸ (hq.of_le (by simp)).contDiffAt hNear)
  have hPull : pullMetric ψ g =ᶠ[𝓝 p] facePastArealMetric (-K) E := by
    filter_upwards [hBt.eventually hNear] with y hy
    apply stereoChart_pullback ((hq.contDiffAt (hP.mem_nhds hy)).differentiableAt (by simp))
    intro v w Y Z
    have h := (D.fields.metric (base y) (hSub hy) hy.2.2 (stereo y) (stereo_norm y)).2 v w Y Z
    dsimp only [ψ,E,Pi.neg_apply]
    change metricPair (g (radialMap D.q (base y) (stereo y)))
      (polarFrame D.q (base y) (stereo y) v Y) (polarFrame D.q (base y) (stereo y) w Z) = _
    calc
      _ = _ := h
      _ = _ := by dsimp only [K]; ring
  have hScalar : f ∘ ψ =ᶠ[𝓝 p] Φ ∘ base := by
    filter_upwards [hBt.eventually hNear] with y hy
    exact (D.fields.metric (base y) (hSub hy) hy.2.2 (stereo y) (stereo_norm y)).1
  exact ⟨hψ,hPull,hScalar⟩

/-- The literal mixed coefficient of the registered Bondi chart solves
the (rr) Einstein equation on every positive cut of the raw tube. -/
theorem SeedDiamondRawInputs.radialConstraint {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {a : QuotientPoint} (ha : a ∈ D.U ×ˢ D.S) (hr : 0 < a.2) :
    HasDerivAt (fun r => D.fields.k (a.1,r))
      (c.gamma / 4 * a.2 * D.fields.k a * (deriv (fun r => D.fields.φ (a.1,r)) a.2)^2) a.2 := by
  let g := QG.Canonical.waitMetric e [(z,0)] 0
  let f := QG.Canonical.waitScalar e [(z,0)] 0
  let O := Ioo (-τ) τ ×ˢ (univ : Set Space3)
  let K := D.fields.k
  let E (y : QuotientPoint) := K y * (D.fields.V y / y.2)
  let Φ := D.fields.φ
  let p := facePastArealPole a.1 a.2
  let ψ := stereoChart D.q
  have hNear := (D.open_u.prod D.open_s).mem_nhds ha
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hb : base p = a := (pole_coords a.1 a.2).1
  have hψO : ψ p ∈ O := ⟨D.date _ (hb.symm ▸ ha),mem_univ _⟩
  obtain ⟨_,_,_,_,hg,hf,_,_,_,hField⟩ := seedRaw_regularFields (e := e) hχ hz D.regular
  have hg₂ : ContDiffOn ℝ 2 g O :=
    contDiffOn_metric_of_entries hO (fun i j => (hg i j).of_le (by simp))
  obtain ⟨hψ,hPull,hScalar⟩ := D.arealPullback ha hr
  have hK : ContDiffAt ℝ 1 K a := ((D.fields.smooth.1).contDiffAt hNear).of_le (by simp)
  have hV : ContDiffAt ℝ 1 D.fields.V a :=
    ((D.fields.smooth.2.1).contDiffAt hNear).of_le (by simp)
  have hE : ContDiffAt ℝ 1 E a := hK.mul (hV.div contDiffAt_snd hr.ne')
  have hΦ : DifferentiableAt ℝ Φ a :=
    ((D.fields.smooth.2.2).contDiffAt hNear).differentiableAt (by simp)
  have h := faceAreal_radialEinstein_of_pullback hO hr.ne' hK.neg hE
    (neg_ne_zero.mpr (D.fields.k_pos a ha).ne') hΦ hψ hψO hg₂
    (fun y hy => (hField y hy).1) ((hf.contDiffAt (hO.mem_nhds hψO)).differentiableAt (by simp))
    hPull hScalar (hField (ψ p) hψO).2
  have hd := h.neg
  change HasDerivAt (fun s => -(-K (a.1,s)))
    (-(c.gamma / 4 * a.2 * (-K (a.1,a.2)) * (deriv (fun s => Φ (a.1,s)) a.2)^2)) a.2 at hd
  simpa only [neg_mul,mul_neg,neg_neg] using hd

/-- On the actual diamond realized by the raw chart, the same identity
holds on the entire marked interval, including the rim. -/
theorem SeedDiamondRawInputs.realize_radialConstraint {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {τ b : ℝ} (D : SeedDiamondRawInputs e z τ b)
    {χ : Test} {θ : Param} (hχ : Completion χ) (hz : Seed c χ θ z)
    {r : ℝ} (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) :
    let F := D.realize hχ hz
    HasDerivAt (fun s => F.k (0,s))
      (c.gamma / 4 * r * F.k (0,r) * (QG.Canonical.Null.φr F r)^2) r :=
  D.radialConstraint hχ hz (a := (0,r)) ⟨D.zero_u,D.arc ⟨hr.1.le,hr.2⟩⟩ hr.1

end QG.Scalar.Laboratory
