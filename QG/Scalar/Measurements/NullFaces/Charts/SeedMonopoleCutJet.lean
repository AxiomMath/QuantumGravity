import QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleConstraints

/-! A first transverse jet satisfying the original characteristic master equation on the marked cut. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.Null (Completion Param Seed)
open scoped ContDiff Interval Topology

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private lowCut_deriv_zero lowCut_integral_zero lowCut_integral_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.SeedLowVolterra

set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem cut_master_jet {R : ℝ} (hR : 0 < R) {D Z T : ℝ → ℝ}
    (hD : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ D r)
    (hZ : ∀ r ∈ Ioc 0 R, ContDiffAt ℝ ∞ Z r) (hT : LowCutTest R T) :
    let N (r : ℝ) := (D r * deriv T r + ∫ s in (0 : ℝ)..r, Z s * T s) / 2
    let M (u r : ℝ) := T r + u * N r
    LowCutTest R N ∧ (∀ u, LowCutTest R (M u)) ∧
      ∀ r ∈ Ioc 0 R,
        M 0 r = T r ∧ ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => M p.1 p.2) (0,r) ∧
        HasDerivAt (fun u => M u r) (N r) 0 ∧
        HasDerivAt (fun u => deriv (M u) r)
          ((deriv (fun s => D s * deriv T s) r + Z r * T r) / 2) 0 := by
  intro N M
  let Q (s : ℝ) := Z s * T s
  let P (s : ℝ) := D s * deriv T s
  have hQ₀ : Q =ᶠ[𝓝 0] 0 := hT.1.mono fun _ h => by simp [Q,h]
  have hP₀ : P =ᶠ[𝓝 0] 0 := (lowCut_deriv_zero hT.1).mono fun _ h => by simp [P,h]
  have hQ (r : ℝ) (hr : r ∈ Icc 0 R) : ContDiffAt ℝ ∞ Q r := by
    rcases hr.1.eq_or_lt with h | h
    · subst r
      exact contDiffAt_const.congr_of_eventuallyEq hQ₀
    exact (hZ r ⟨h,hr.2⟩).mul (hT.2 r ⟨h,hr.2⟩)
  have hP (r : ℝ) (hr : r ∈ Ioc 0 R) : ContDiffAt ℝ ∞ P r :=
    (hD r hr).mul ((hT.2 r hr).derivWithin (m := ∞) (by simp))
  have hN : LowCutTest R N := by
    refine ⟨(hP₀.and (lowCut_integral_zero hQ₀)).mono ?_,fun r hr => ?_⟩
    · intro r h
      change P r = 0 ∧ (∫ s in (0 : ℝ)..r, Q s) = 0 at h
      change (P r + (∫ s in (0 : ℝ)..r, Q s))/2 = 0
      simp only [h.1,h.2,add_zero,zero_div]
    exact ((hP r hr).add (lowCut_integral_smooth hR hQ r (Ioc_subset_Icc_self hr)).1).div_const 2
  have hM (u : ℝ) : LowCutTest R (M u) := by
    refine ⟨(hT.1.and hN.1).mono ?_,fun r hr => (hT.2 r hr).add (contDiffAt_const.mul (hN.2 r hr))⟩
    intro r h
    change T r = 0 ∧ N r = 0 at h
    simp [M,h.1,h.2]
  refine ⟨hN,hM,fun r hr => ⟨by simp [M],?_,?_,?_⟩⟩
  · exact ((hT.2 r hr).comp (0,r) contDiffAt_snd).add
      (contDiffAt_fst.mul ((hN.2 r hr).comp (0,r) contDiffAt_snd))
  · simpa only [one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (N r)).const_add (T r))
  · have hN' : HasDerivAt N ((deriv P r + Q r)/2) r :=
      (((hP r hr).differentiableAt (by simp)).hasDerivAt.add
        (lowCut_integral_smooth hR hQ r (Ioc_subset_Icc_self hr)).2).div_const 2
    have hT' := ((hT.2 r hr).differentiableAt (by simp)).hasDerivAt
    have hMr (u : ℝ) : deriv (M u) r = deriv T r + u * ((deriv P r + Q r)/2) :=
      (hT'.add (hN'.const_mul u)).deriv
    simp only [hMr]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const ((deriv P r + Q r)/2)).const_add (deriv T r))

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The curved monopole coefficient `𝒵₀` of Volume III, `char-lowpot`, in
the original signed areal chart. The equation in this chart is
`2 T_{ur} = (D T_r)_r + 𝒵₀ T`, with `D = V/r`. -/
def seedMonopolePotential (E : SeedDiamondRawInputs e z τ b) (a : ℝ × ℝ) : ℝ :=
  let D (p : ℝ × ℝ) := E.fields.V p / p.2
  let F := radialSliceDeriv E.fields.φ
  let G (p : ℝ × ℝ) := p.2 * angularSliceDeriv E.fields.φ p
  let P₀ := 2 * G a - E.fields.V a * F a
  let K := -(radialSliceDeriv D a)/a.2 + c.gamma/2 * P₀ * (radialSliceDeriv F a + F a/a.2)
  (-K) + 2 * radialSliceDeriv G a *
    (c.gamma/2 * F a - 2 * angularSliceDeriv E.fields.k a/(E.fields.k a * G a) +
      2 * angularSliceDeriv G a/G a^2 - D a * radialSliceDeriv G a/G a^2)

/-- Realize the first transverse jet of the exact curved monopole master
equation on the marked incoming face, including at the rim. The extension
is smooth near each positive marked point and vanishes near the vertex
for all `u`. The equation asserted here is its restriction to `u = 0`. -/
theorem SeedDiamondRawInputs.curved_monopole_master_jet
    (E : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    {B : ℝ} (hStrict : QG.Canonical.Null.Strict (E.realize hχ hz) B true)
    {F : ℝ → ℝ} (hF : LowCutTest (E.realize hχ hz).B F) :
    let T := fun r => F ((E.realize hχ hz).affine r)
    let D := fun r => E.fields.V (0,r)/r
    let Z := fun r => seedMonopolePotential E (0,r)
    let N (r : ℝ) := (D r * deriv T r + ∫ s in (0 : ℝ)..r, Z s * T s) / 2
    let M (u r : ℝ) := T r + u * N r
    LowCutTest E.rim N ∧ (∀ u, LowCutTest E.rim (M u)) ∧
      ∀ r ∈ Ioc 0 E.rim,
        M 0 r = T r ∧ ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => M p.1 p.2) (0,r) ∧
        HasDerivAt (fun u => M u r) (N r) 0 ∧
        HasDerivAt (fun u => deriv (M u) r)
          ((deriv (fun s => D s * deriv T s) r + Z r * T r) / 2) 0 := by
  intro T D Z N M
  let P := E.U ×ˢ (E.S ∩ Ioi (0 : ℝ))
  let K := E.fields.k
  let V := E.fields.V
  let d (a : ℝ × ℝ) := V a/a.2
  let G (a : ℝ × ℝ) := a.2 * angularSliceDeriv E.fields.φ a
  let f := radialSliceDeriv E.fields.φ
  have hP : IsOpen P := E.open_u.prod (E.open_s.inter isOpen_Ioi)
  have hSub : P ⊆ E.U ×ˢ E.S := fun _ h => ⟨h.1,h.2.1⟩
  have hD : ContDiffOn ℝ ∞ d P := (E.fields.smooth.2.1.mono hSub).div contDiffOn_snd
    (fun a h => (show 0 < a.2 from h.2.2).ne')
  obtain ⟨hAngular,hRadial⟩ := seedUpper_sliceSmooth hP (E.fields.smooth.2.2.mono hSub)
  have hG : ContDiffOn ℝ ∞ G P := contDiffOn_snd.mul hAngular
  have hFr := (seedUpper_sliceSmooth hP hRadial).2
  have hDr := (seedUpper_sliceSmooth hP hD).2
  obtain ⟨hGu,hGr⟩ := seedUpper_sliceSmooth hP hG
  have hKu := (seedUpper_sliceSmooth hP (E.fields.smooth.1.mono hSub)).1
  refine cut_master_jet E.rim_pos ?_ ?_ (E.affine_lowCutTest hχ hz hF)
  · intro r hr
    have hAt : (0,r) ∈ P := ⟨E.zero_u,E.arc (Ioc_subset_Icc_self hr),hr.1⟩
    exact (hD.contDiffAt (hP.mem_nhds hAt)).comp r (contDiffAt_const.prodMk contDiffAt_id)
  · intro r hr
    have hAt : (0,r) ∈ P := ⟨E.zero_u,E.arc (Ioc_subset_Icc_self hr),hr.1⟩
    have hNear := hP.mem_nhds hAt
    have hK := E.fields.smooth.1.contDiffAt ((E.open_u.prod E.open_s).mem_nhds (hSub hAt))
    have hV := E.fields.smooth.2.1.contDiffAt ((E.open_u.prod E.open_s).mem_nhds (hSub hAt))
    have hg : G (0,r) ≠ 0 := mul_ne_zero hr.1.ne' (abs_pos.mp
      ((inv_pos.mpr (zero_lt_one.trans_le hStrict.1)).trans_le (((hStrict.2 r hr).1 (by decide)).1)))
    have hk := (E.fields.k_pos (0,r) (hSub hAt)).ne'
    have hp : ContDiffAt ℝ ∞ (fun a => 2 * G a - V a * f a) (0,r) :=
      (contDiffAt_const.mul (hG.contDiffAt hNear)).sub (hV.mul (hRadial.contDiffAt hNear))
    have hμ : ContDiffAt ℝ ∞ (fun a => radialSliceDeriv f a + f a/a.2) (0,r) :=
      (hFr.contDiffAt hNear).add ((hRadial.contDiffAt hNear).div contDiffAt_snd hr.1.ne')
    have hBase := ((hDr.contDiffAt hNear).neg.div contDiffAt_snd hr.1.ne').add
      ((contDiffAt_const.mul hp).mul hμ : ContDiffAt ℝ ∞
        (fun a => c.gamma/2 * (2 * G a - V a * f a) * (radialSliceDeriv f a + f a/a.2)) (0,r))
    have hg' := (hGr.contDiffAt hNear)
    have hg2 := (hG.contDiffAt hNear).pow 2
    have hFactor : ContDiffAt ℝ ∞ (fun a => c.gamma/2 * f a -
        2 * angularSliceDeriv K a/(K a * G a) + 2 * angularSliceDeriv G a/(G a)^2 -
        d a * radialSliceDeriv G a/(G a)^2) (0,r) :=
      (((contDiffAt_const.mul (hRadial.contDiffAt hNear)).sub
      ((contDiffAt_const.mul (hKu.contDiffAt hNear)).div
        (hK.mul (hG.contDiffAt hNear)) (mul_ne_zero hk hg))).add
      ((contDiffAt_const.mul (hGu.contDiffAt hNear)).div hg2 (pow_ne_zero 2 hg))).sub
      (((hD.contDiffAt hNear).mul hg').div hg2 (pow_ne_zero 2 hg))
    have hZ : ContDiffAt ℝ ∞ (seedMonopolePotential E) (0,r) :=
      hBase.neg.add ((contDiffAt_const.mul hg').mul hFactor)
    exact hZ.comp r (contDiffAt_const.prodMk contDiffAt_id)

end QG.Scalar.Laboratory
