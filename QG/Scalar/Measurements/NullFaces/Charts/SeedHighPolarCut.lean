import QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialInverse

/-! The original high polar radial inverse, with the actual signed seed coefficients. -/

noncomputable section

open Filter MeasureTheory Matrix QG.Canonical.Null Set
open QG.ScalarModel (Constants Realized Label Test Source)
open QG.ScalarModel.Null (Block2 Completion Duo ModeIndex Param Seed Harmonics angular dot2)
open scoped ContDiff Interval Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private polarCut_smooth_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialInverse

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
variable {z : Label} {τ b C : ℝ} {χ : Test} {θ : Param}

private theorem SeedDiamondRawInputs.highPolarCut_coefficients
    (D : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (a : ℝ) {r : ℝ} (hr : r ∈ Ioc 0 (D.realize hχ hz).rim) :
    let A := D.realize hχ hz
    ContDiffAt ℝ ∞ (polarM A a) r ∧ ContDiffAt ℝ ∞ (fun s => A.k (0,s)/s^2) r := by
  intro A
  have hNear : ((0 : ℝ),r) ∈ D.U ×ˢ D.S := ⟨D.zero_u,D.arc ⟨hr.1.le,hr.2⟩⟩
  have hOpen := (D.open_u.prod D.open_s).mem_nhds hNear
  have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => ((0 : ℝ),s)) r := contDiffAt_const.prodMk contDiffAt_id
  obtain ⟨hU,hF⟩ := seedUpper_sliceSmooth (D.open_u.prod D.open_s) D.fields.smooth.2.2
  have hFr : ContDiffAt ℝ ∞ (φr A) r := (hF.contDiffAt hOpen).comp r hLine
  have hUr : ContDiffAt ℝ ∞ (φu A) r := (hU.contDiffAt hOpen).comp r hLine
  have hK : ContDiffAt ℝ ∞ (fun s => A.k (0,s)) r := (D.fields.smooth.1.contDiffAt hOpen).comp r hLine
  have hV : ContDiffAt ℝ ∞ (fun s => A.V (0,s)) r := (D.fields.smooth.2.1.contDiffAt hOpen).comp r hLine
  have hId : ContDiffAt ℝ ∞ (fun s : ℝ => s) r := contDiffAt_id
  refine ⟨?_,hK.div (hId.pow 2) (pow_ne_zero _ hr.1.ne')⟩
  have hW : ContDiffAt ℝ ∞ (polarW A a) r :=
    (contDiffAt_const.mul (((contDiffAt_const.mul hId).mul hK).sub (contDiffAt_const.mul hV))).add
      (((contDiffAt_const.mul hV).mul (hId.pow 2)).mul (hFr.pow 2))
  have hC (i : Fin 2) : ContDiffAt ℝ ∞ (fun s => polarC A a s i) r := by
    fin_cases i
    · exact contDiffAt_const.mul hId
    · exact ((contDiffAt_const.mul (hId.pow 2)).mul hFr).div_const 2
  have hG (i : Fin 2) : ContDiffAt ℝ ∞ (fun s => polarG A s i) r := by
    fin_cases i
    · exact contDiffAt_const
    · exact hId.mul hUr
  have hDot {U V : ℝ → Duo} (h₁ : ∀ i, ContDiffAt ℝ ∞ (fun s => U s i) r)
      (h₂ : ∀ i, ContDiffAt ℝ ∞ (fun s => V s i) r) :
      ContDiffAt ℝ ∞ (fun s => dot2 (U s) (V s)) r := by
    change ContDiffAt ℝ ∞ (fun s => ∑ i : Fin 2, U s i * V s i) r
    exact ContDiffAt.sum fun i _ => (h₁ i).mul (h₂ i)
  let E : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  refine E.contDiff.contDiffAt.comp r (f := fun s i j => polarM A a s i j) ?_
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hDot hC hC
  · exact hW
  · exact (contDiffAt_const.mul (hDot hC hG)).sub hW
  · exact hDot hG hG

private theorem highPolarCut_backSub_smooth {M B : ℝ → Block2} {r : ℝ}
    (hM : ContDiffAt ℝ ∞ M r) (hB : ContDiffAt ℝ ∞ B r) (hDet : (M r).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun s => facePolarP (M s) (B s)) r := by
  let tr : Block2 ≃L[ℝ] Block2 := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toContinuousLinearEquiv
  have hMt : ContDiffAt ℝ ∞ (fun s => (M s)ᵀ) r := tr.contDiff.contDiffAt.comp r hM
  have hBt : ContDiffAt ℝ ∞ (fun s => (B s)ᵀ) r := tr.contDiff.contDiffAt.comp r hB
  have hUnit : IsUnit ((M r)ᵀ) := (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.mpr (by simpa using hDet))
  have hInv : ContDiffAt ℝ ∞ (fun s => ((M s)ᵀ)⁻¹) r := by
    simp only [nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ hUnit.unit).comp r hMt
  simpa only [facePolarP, two_nsmul] using ((hInv.add hInv).mul hBt).neg

/-- On a fixed original strictly positive seed face, the two-component
radial right inverse for affine tests is smooth through the marked radius.
The target uses the literal `sqrt hbar` factor of `polarProfile`. The
momentum graph starts from zero at the vertex. A zero target germ gives
the homogeneous gauge equation at that cut. -/
theorem SeedDiamondRawInputs.curved_high_polar_cut_inverse
    (D : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (D.realize hχ hz) C true) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {F : ℝ → Duo} (hF : ∀ i, LowCutTest (D.realize hχ hz).B (fun ℓ => F ℓ i)) :
    let A := D.realize hχ hz
    let a := angular j
    let M := polarM A a
    let B := polarB A a
    let T s := Real.sqrt c.hbar • F (A.affine s)
    let P r := facePolarP (M r) (B r)
    let m r := A.k (0,r)/r^2
    let t₂ r := ∫ s in (0 : ℝ)..r, ((P s).mulVec (deriv T s)) 1
    let t₁ r := ∫ s in (0 : ℝ)..r, m s * t₂ s + ((P s).mulVec (deriv T s)) 0
    let t : ℝ → Duo := fun s => ![t₁ s,t₂ s]
    let H s := T s + (B s).mulVec (t s)
    let N s := (M s).mulVec (t s)
    H =ᶠ[𝓝 0] 0 ∧ N =ᶠ[𝓝 0] 0 ∧
    ∀ r ∈ Ioc 0 A.rim,
      ContDiffAt ℝ ∞ H r ∧ ContDiffAt ℝ ∞ N r ∧
      HasDerivAt N ((2 : ℝ) • (B r)ᵀ.mulVec (deriv H r) - (polarJ A r)ᵀ.mulVec (N r)) r ∧
      H r - (B r).mulVec ((M r)⁻¹.mulVec (N r)) = T r ∧
      (T =ᶠ[𝓝 r] 0 → HasDerivAt t ((polarJ A r).mulVec (t r)) r) := by
  intro A a M B T P m t₂ t₁ t H N
  have hComponent (i : Fin 2) : LowCutTest A.rim (fun s => F (A.affine s) i) :=
    D.affine_lowCutTest hχ hz (hF i)
  have hT₀ : T =ᶠ[𝓝 0] 0 := by
    filter_upwards [(hComponent 0).1, (hComponent 1).1] with s h₀ h₁
    ext i
    fin_cases i
    · simp [T, h₀]
    · simp [T, h₁]
  have hT (r : ℝ) (hr : r ∈ Ioc 0 A.rim) : ContDiffAt ℝ ∞ T r := by
    apply contDiffAt_pi.mpr
    intro i
    exact contDiffAt_const.mul ((hComponent i).2 r hr)
  have hM (r : ℝ) (hr : r ∈ Ioc 0 A.rim) := (D.highPolarCut_coefficients hχ hz a hr).1
  have hB (r : ℝ) (hr : r ∈ Ioc 0 A.rim) := D.realize_polarB_contDiffAt hχ hz a hr
  have hm (r : ℝ) (hr : r ∈ Ioc 0 A.rim) := (D.highPolarCut_coefficients hχ hz a hr).2
  have hP (r : ℝ) (hr : r ∈ Ioc 0 A.rim) : ContDiffAt ℝ ∞ P r :=
    highPolarCut_backSub_smooth (hM r hr) (hB r hr) (facePolarDet_pos_of_strict A hStrict hr j hj).ne'
  obtain ⟨ht₀,ht⟩ := polarCut_orbit_primitives (P := P) (m := m) D.rim_pos hP hm hT₀ hT
  have ht₀' : t =ᶠ[𝓝 0] 0 := ht₀
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hT₀, ht₀'] with r hTzero htzero
    change T r + (B r).mulVec (t r) = 0
    change T r = 0 at hTzero
    change t r = 0 at htzero
    rw [hTzero, htzero, mulVec_zero, add_zero]
  · filter_upwards [ht₀'] with r h
    change (M r).mulVec (t r) = 0
    change t r = 0 at h
    rw [h, mulVec_zero]
  intro r hr
  obtain ⟨htC,htD,htHom⟩ := ht r hr
  have hRead := D.realize_polar_radial_read_at hχ hz hStrict j hj hr
    ((hT r hr).differentiableAt (by simp)).hasDerivAt htD
  exact ⟨(hT r hr).add (polarCut_smooth_mulVec (hB r hr) htC),
    polarCut_smooth_mulVec (hM r hr) htC,hRead.1,hRead.2,htHom⟩

/-- Once the spacetime lift realizes the two radial rows, its profile is
exactly the original affine target in the selected high polar component. -/
theorem SeedDiamondRawInputs.curved_high_polar_profile_of_raw
    (D : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hStrict : Strict (D.realize hχ hz) C true) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {F : ℝ → Duo} (hF : ∀ i, LowCutTest (D.realize hχ hz).B (fun ℓ => F ℓ i))
    (Harm : Harmonics) (v : Source) :
    let A := D.realize hχ hz
    let a := angular j
    let P r := facePolarP (polarM A a r) (polarB A a r)
    let m r := A.k (0,r)/r^2
    let T s := Real.sqrt c.hbar • F (A.affine s)
    let t₂ r := ∫ s in (0 : ℝ)..r, ((P s).mulVec (deriv T s)) 1
    let t₁ r := ∫ s in (0 : ℝ)..r, m s * t₂ s + ((P s).mulVec (deriv T s)) 0
    (rawEven A Harm v j = fun s => T s + (polarB A a s).mulVec ![t₁ s,t₂ s]) →
      polarProfile A Harm v j (fun ℓ => F ℓ (if j.type = .polar then 0 else 1)) := by
  intro A a P m T t₂ t₁ hRaw
  obtain ⟨_,hN₀,hRead⟩ := D.curved_high_polar_cut_inverse hχ hz hStrict j hj hF
  let N s := (polarM A a s).mulVec ![t₁ s,t₂ s]
  refine ⟨N,hN₀.eq_of_nhds,(continuousAt_const.congr_of_eventuallyEq hN₀).continuousWithinAt,?_⟩
  intro r hr
  obtain ⟨_,_,hN,hTarget,_⟩ := hRead r hr
  rw [hRaw]
  refine ⟨hN,?_⟩
  rw [show (T r + (polarB A a r).mulVec ![t₁ r,t₂ r] -
      (polarB A a r).mulVec (((polarM A a r)⁻¹).mulVec (N r))) = T r from hTarget]
  simp [T, (Real.sqrt_pos.2 c.quantum).ne']

end QG.Scalar.Laboratory
