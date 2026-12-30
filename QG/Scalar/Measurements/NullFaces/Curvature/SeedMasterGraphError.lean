import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphForced
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphTarget

/-! From exact tilted Cauchy data to a small affine energy error. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff BigOperators

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceR seedUpper_sliceU from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {U I : Set ℝ} {χ : Test} {θ : Param} {positive : Bool}

/-- Prescribed areal configuration with zero transverse velocity. -/
def seedMasterGraphTrace (s R : ℝ) (Y : ModeIndex → QuotientPoint → ℝ)
    (f : ModeIndex → ℝ → ℝ) : Prop :=
  ∀ j, ∀ r ∈ Ioc 0 R, let p : QuotientPoint := (s*(R-r),r)
    Y j p = f j r ∧ radialSliceDeriv (Y j) p = deriv (f j) r ∧ angularSliceDeriv (Y j) p = 0

/-- A joint residual bound controls the sum of canonical error energies.
The same forcing costs work on the full quarter interval of slopes. -/
theorem seedMaster_graphError (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (G : SeedMasterGraph P U I)
    (f : ModeIndex → ℝ → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hsupp : ∀ j, tsupport (f j) ⊆ Ioo 0 P.rim)
    (H : ModeIndex → ℝ) (hH : ∀ j, 0 ≤ H j)
    {s : ℝ} (hs : s ∈ Ioc 0 (G.s/4))
    (Y : ModeIndex → QuotientPoint → ℝ) (hData : seedMasterGraphTrace s P.rim Y f)
    {F : Profile} (hF : energyDomain positive (P.realize hχ hz).B F)
    {ι : Type*} [Fintype ι] (j : ι → ModeIndex) :
    let D := P.realize hχ hz
    let K := 32*G.M^2
    let a (i : ι) := seedMasterAngular positive (j i)
    let T (i : ι) (p : QuotientPoint) := f (j i) p.2
    (∀ i, ∀ p ∈ seedMasterGraphTriangle G.s P.rim,
      4*K*((T i p)^2+(radialSliceDeriv (T i) p)^2)+
        2*(seedMasterResidual G.d P.fields.k (a i) (T i) p)^2 ≤ H (j i)) →
    (∀ i r, r ∈ Ioc 0 D.rim → F (j i) (D.affine r) = Y (j i) (0,r)-f (j i) r) →
    (∀ i p, p ∈ U ×ˢ I → 0 < p.2 → ContDiffAt ℝ 2 (Y (j i)) p) →
    (∀ i, ∃ Y₀ : QuotientPoint → ℝ, (∀ u ∈ U, ContDiffAt ℝ 1 Y₀ (u,0)) ∧
      ∀ p ∈ U ×ˢ I, 0 < p.2 → Y (j i) p = p.2*Y₀ p) →
    (∀ p ∈ seedMasterGraphTriangle G.s P.rim, 0 < p.2 →
      ∑ i, (seedMasterResidual G.d P.fields.k (a i) (Y (j i)) p)^2 ≤
        K*∑ i, ((Y (j i) p)^2+(radialSliceDeriv (Y (j i)) p)^2)) →
    (∑ i, seedMasterModeEnergy positive D.B F (j i)) ≤
      Real.exp ((3*(4*K)+2)*P.rim)*P.rim*s*∑ i, H (j i) := by
  intro D K a T hCost hRead hY hVertex hResidual
  let X (i : ι) := Y (j i)-T i
  let A := seedMasterGraphTriangle s P.rim
  have hK : 1 ≤ K := G.one_le
  have hK₀ := zero_lt_one.trans_le hK
  have h4 : K ≤ 4*K := by linarith
  have hi : A ⊆ seedMasterGraphTriangle G.s P.rim :=
    seedMasterGraphTriangle_mono (by linarith [hs.2,G.slope])
  have hsub : A ⊆ U ×ˢ I := hi.trans G.inside
  have hsK : s*(4*K) ≤ 1/2 := by
    have hh := mul_le_mul_of_nonneg_right hs.2 hK₀.le
    have hg : G.s*K ≤ 1/2 := G.small
    linarith
  have hOpen := P.open_u.prod P.open_s
  have hd (p : QuotientPoint) (hp : p ∈ U ×ˢ I) : ContDiffAt ℝ 1 G.d p :=
    (G.smooth.of_le (by simp)).contDiffAt (hOpen.mem_nhds (G.sub hp))
  have hk (p : QuotientPoint) (hp : p ∈ U ×ˢ I) : ContDiffAt ℝ 1 P.fields.k p :=
    (P.fields.smooth.1.of_le (by simp)).contDiffAt (hOpen.mem_nhds (G.sub hp))
  have hT (i : ι) := seedMaster_arealTargetLift (f (j i)) (hf (j i)) (hsupp (j i))
  choose Y₀ hY₀ hYEq using hVertex
  choose T₀ hT₀ hTEq using fun i => (hT i).2.2.2
  have hX (i : ι) (p : QuotientPoint) (hp : p ∈ U ×ˢ I) (hr : 0 < p.2) :
      ContDiffAt ℝ 2 (X i) p := (hY i p hp hr).sub (hT i).1.contDiffAt
  have hX₀ (i : ι) (p : QuotientPoint) (hp : p ∈ U ×ˢ I) (hr : p.2 = 0) :
      ContDiffAt ℝ 1 (Y₀ i-T₀ i) p := by
    rcases p with ⟨u,r⟩
    change r = 0 at hr
    subst r
    exact (hY₀ i u hp.1).sub (hT₀ i _ rfl)
  have hFactor (i : ι) (p : QuotientPoint) (hp : p ∈ U ×ˢ I) (hr : 0 < p.2) :
      X i p = p.2*((Y₀ i-T₀ i) p) := by
    change Y (j i) p-T i p = p.2*(Y₀ i p-T₀ i p)
    rw [hYEq i p hp hr,mul_sub,← hTEq i p hr]
  have hBounds (p : QuotientPoint) (hp : p ∈ A) (_ : 0 < p.2) :
      ((4*K)⁻¹ ≤ G.d p ∧ G.d p ≤ 4*K) ∧ ((4*K)⁻¹ ≤ P.fields.k p ∧ P.fields.k p ≤ 4*K) ∧
        |angularSliceDeriv G.d p| ≤ 4*K ∧ |angularSliceDeriv P.fields.k p| ≤ 4*K := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := G.base p (hi hp)
    have hInv := one_div_le_one_div_of_le hK₀ h4
    rw [one_div,one_div] at hInv
    exact ⟨⟨hInv.trans h₁.1,h₁.2.trans h4⟩,⟨hInv.trans h₂.1,h₂.2.trans h4⟩,h₃.trans h4,h₄.trans h4⟩
  have hRes (p : QuotientPoint) (hp : p ∈ A) (hr : 0 < p.2) :=
    seedMasterResidualError_sub_modes G.d P.fields.k K a (fun i => H (j i))
      (fun i => Y (j i)) T (hd p (hsub hp)) (fun i => hY i p (hsub hp) hr)
      (fun i => (hT i).1.contDiffAt) hK₀.le (fun i => hCost i p (hi hp)) (hResidual p (hi hp) hr)
  have hZero (i : ι) (r : ℝ) (hr : r ∈ Ioc 0 P.rim) :
      let p : QuotientPoint := (s*(P.rim-r),r)
      X i p = 0 ∧ radialSliceDeriv (X i) p = 0 ∧ angularSliceDeriv (X i) p = 0 := by
    intro p
    have hp : p ∈ A := ⟨⟨hr.1.le,hr.2⟩,mul_nonneg hs.1.le (sub_nonneg.mpr hr.2),le_rfl⟩
    have hDY := (hY i p (hsub hp) hr.1).differentiableAt two_ne_zero
    have hDT : DifferentiableAt ℝ (T i) p := (hT i).1.differentiable two_ne_zero p
    have hR : radialSliceDeriv (X i) p = radialSliceDeriv (Y (j i)) p-radialSliceDeriv (T i) p :=
      ((seedUpper_sliceR hDY).fun_sub (seedUpper_sliceR hDT)).deriv
    have hU : angularSliceDeriv (X i) p = angularSliceDeriv (Y (j i)) p-angularSliceDeriv (T i) p :=
      ((seedUpper_sliceU hDY).fun_sub (seedUpper_sliceU hDT)).deriv
    obtain ⟨hv,hYr,hYu⟩ := hData (j i) r hr
    obtain ⟨hTr,hTu⟩ := (hT i).2.2.1 p
    exact ⟨sub_eq_zero.mpr hv,hR.trans (sub_eq_zero.mpr (hYr.trans hTr.symm)),
      hU.trans (sub_eq_zero.mpr (hYu.trans hTu.symm))⟩
  have hkCut (r : ℝ) (hr : r ∈ Ioc 0 D.rim) : D.k (0,r) ≤ K := by
    have hh : r ∈ Ioc 0 P.rim := hr
    have hp : (0,r) ∈ A := ⟨⟨hh.1.le,hh.2⟩,le_rfl,mul_nonneg hs.1.le (sub_nonneg.mpr hh.2)⟩
    exact (G.base (0,r) (hi hp)).2.1.2
  have hCut := (seedMaster_affineModes P hχ hz G.d G.smooth.continuousOn G.speed
    hkCut j X hF hRead).1
  apply hCut.trans
  exact seedMaster_graphEnergyForced G.d P.fields.k a (4*K) s P.rim (∑ i, H (j i))
    X (fun i => Y₀ i-T₀ i) (U ×ˢ I) (G.open_u.prod G.open_i) hsub hd hk hX hX₀ hFactor
    hs.1 P.rim_pos (hK.trans h4) hsK (Finset.sum_nonneg fun i _ => hH (j i))
    (fun i => seedMasterAngular_nonneg positive (j i)) hBounds hRes hZero

end QG.Scalar.Measurements.Stations
