import QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredDiamond

/-! Positivity of the seed momentum determinant and its factors at the vertex. -/

noncomputable section

open Matrix Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceSmooth from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi
open private monopoleG from QG.Scalar.Measurements.NullFaces.Charts.SeedMonopoleCancellation
open private polarEntries polarColumns from QG.Scalar.Measurements.NullFaces.Charts.SeedPolarMomentumDerivative
open private seedHighPolarX seedHighPolarY seedHighPolarW seedHighPolarM seedHighPolarB
  from QG.Scalar.Measurements.NullFaces.Charts.SeedHighPolarMomentum

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem seedMaster_V_bounds (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {p : QuotientPoint}
    (hp : p ∈ P.U ×ˢ P.S) (hr : 0 < p.2) :
    0 < P.fields.V p ∧ P.fields.V p ≤ p.2 * P.fields.k p := by
  let k (r : ℝ) := P.fields.k (p.1,r)
  let V (r : ℝ) := P.fields.V (p.1,r)
  have hZero : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hSub : Icc 0 p.2 ⊆ P.S := P.convex_s.ordConnected.out hZero hp.2
  have hLift (r : ℝ) (h : r ∈ Icc 0 p.2) : (p.1,r) ∈ P.U ×ˢ P.S := ⟨hp.1,hSub h⟩
  have hLine : Continuous (fun r : ℝ => ((p.1,r) : QuotientPoint)) :=
    continuous_const.prodMk continuous_id
  have hk : ContinuousOn k (Icc 0 p.2) :=
    P.fields.smooth.1.continuousOn.comp hLine.continuousOn hLift
  have hV : ContinuousOn V (Icc 0 p.2) :=
    P.fields.smooth.2.1.continuousOn.comp hLine.continuousOn hLift
  have hVertex : V 0 = 0 := (P.fields.vertex p.1 hp.1).2.2.2.2
  have hV' (r : ℝ) (h : r ∈ Ioo 0 p.2) : HasDerivAt V (k r) r :=
    P.fields.radialEinstein (p.1,r) (hLift r (Ioo_subset_Icc_self h)) h.1
  have hVMono : StrictMonoOn V (Icc 0 p.2) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hV
    intro r h
    rw [interior_Icc] at h
    rw [(hV' r h).deriv]
    exact P.fields.k_pos (p.1,r) (hLift r (Ioo_subset_Icc_self h))
  let F (r : ℝ) := r * k r - V r
  have hF' (r : ℝ) (h : r ∈ Ioo 0 p.2) : HasDerivAt F
      (r * (c.gamma / 4 * r * k r * (radialSliceDeriv P.fields.φ (p.1,r))^2)) r := by
    have hk' := P.radialConstraint hχ hz (hLift r (Ioo_subset_Icc_self h)) h.1
    simpa only [F,k,radialSliceDeriv,one_mul,add_sub_cancel_left] using
      (((hasDerivAt_id' r).fun_mul hk').fun_sub (hV' r h))
  have hFMono : MonotoneOn F (Icc 0 p.2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuousOn_id.mul hk).sub hV) ?_ ?_
    · intro r h
      rw [interior_Icc] at h
      exact (hF' r h).differentiableAt.differentiableWithinAt
    · intro r h
      rw [interior_Icc] at h
      rw [(hF' r h).deriv]
      have hkr : 0 < k r := P.fields.k_pos (p.1,r) (hLift r (Ioo_subset_Icc_self h))
      positivity [h.1, QG.Geometry.gamma_pos c]
  have hL : (0 : ℝ) ∈ Icc 0 p.2 := ⟨le_rfl,hr.le⟩
  have hR : p.2 ∈ Icc 0 p.2 := ⟨hr.le,le_rfl⟩
  have hFp : 0 ≤ F p.2 := by
    simpa [F,hVertex] using hFMono hL hR hr.le
  exact ⟨by simpa [V,hVertex] using hVMono hL hR hr, sub_nonneg.mp hFp⟩

private theorem seedMaster_polar_det (X Y g W : ℝ) :
    (polarEntries X Y g W).det = X^2 * g^2 + (W - Y*g)^2 := by
  simp [polarEntries,Matrix.det_fin_two]
  ring

/-- The actual high polar momentum matrix has positive determinant at all
positive radii of the open seed chart for every angular parameter `a > 2`. -/
theorem SeedDiamondRawInputs.seedMaster_det_pos (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 2 < a)
    {p : QuotientPoint} (hp : p ∈ (P.realize hχ hz).patch) :
    0 < (seedHighPolarM P a p).det := by
  have hp' : p ∈ P.U ×ˢ P.S := ⟨hp.1,hp.2.1⟩
  have hr : 0 < p.2 := hp.2.2
  have hk : 0 < P.fields.k p := P.fields.k_pos p hp'
  obtain ⟨hVpos,hVle⟩ := seedMaster_V_bounds P hχ hz hp' hr
  have ha₀ : 0 < a := by linarith
  have hγ := QG.Geometry.gamma_pos c
  have hX : 0 < seedHighPolarX P a p := by
    unfold seedHighPolarX polarA
    exact mul_pos (Real.sqrt_pos.2 (div_pos (mul_pos ha₀ (sub_pos.2 ha)) hγ)) hr
  have hW : 0 < seedHighPolarW P a p := by
    have hMain : 0 < (a+1)*p.2*P.fields.k p - 3*P.fields.V p := by
      have h := mul_pos (sub_pos.2 ha) (mul_pos hr hk)
      nlinarith only [h,hVle]
    unfold seedHighPolarW
    exact add_pos_of_pos_of_nonneg (mul_pos (div_pos ha₀ hγ) hMain) (by positivity)
  rw [seedHighPolarM,seedMaster_polar_det]
  by_cases hg : monopoleG P p = 0
  · simpa [hg] using (pow_pos hW 2)
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (pow_pos hX 2) (sq_pos_of_ne_zero hg)) (sq_nonneg _)

private theorem seedMaster_det_block_contDiffAt {F : QuotientPoint → Block2}
    {p : QuotientPoint} (hF : ∀ i j, ContDiffAt ℝ 2 (fun q => F q i j) p) :
    ContDiffAt ℝ 2 F p := by
  let A : (Fin 2 → Fin 2 → ℝ) ≃L[ℝ] Block2 := (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact A.contDiff.contDiffAt.comp p (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hF i))

/-- The actual high polar momentum matrix and gauge columns have one
common radius factor, with a `C²` extension and invertible momentum
factor at every vertex of the signed seed chart. -/
theorem SeedDiamondRawInputs.seedMaster_axisMatrices (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) {a : ℝ} (ha : 2 < a)
    (d : QuotientPoint → ℝ) (hd : ∀ u ∈ P.U, ContDiffAt ℝ 2 d (u,0) ∧ d (u,0) = 1)
    (hV : ∀ p ∈ (P.realize hχ hz).patch, (P.realize hχ hz).V p = p.2*d p) :
    ∃ M₀ B₀ : QuotientPoint → Block2,
      (∀ u ∈ P.U, ContDiffAt ℝ 2 M₀ (u,0) ∧ ContDiffAt ℝ 2 B₀ (u,0) ∧
        IsUnit (M₀ (u,0)).det) ∧
      ∀ p ∈ (P.realize hχ hz).patch,
        seedHighPolarM P a p = p.2 • M₀ p ∧ seedHighPolarB P a p = p.2 • B₀ p := by
  let y (q : QuotientPoint) := a*q.2*radialSliceDeriv P.fields.φ q/2
  let g (q : QuotientPoint) := angularSliceDeriv P.fields.φ q
  let w (q : QuotientPoint) := a/c.gamma*((a+1)*P.fields.k q-3*d q) +
    a/4*d q*q.2^2*(radialSliceDeriv P.fields.φ q)^2
  let M₀ (q : QuotientPoint) : Block2 :=
    !![q.2*((polarA c a)^2 + (y q)^2),w q; 2*q.2*y q*g q-w q,q.2*(g q)^2]
  let B₀ (q : QuotientPoint) : Block2 := polarColumns (polarA c a) (y q) (g q)
  refine ⟨M₀,B₀,?_,?_⟩
  · intro u hu
    have hOpen := P.open_u.prod P.open_s
    have hZero : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
    have hNear := hOpen.mem_nhds (show (u,0) ∈ P.U ×ˢ P.S from ⟨hu,hZero⟩)
    obtain ⟨hφu,hφr⟩ := seedUpper_sliceSmooth hOpen P.fields.smooth.2.2
    have hF : ContDiffAt ℝ 2 (radialSliceDeriv P.fields.φ) (u,0) :=
      (hφr.contDiffAt hNear).of_le (by simp)
    have hg : ContDiffAt ℝ 2 g (u,0) := (hφu.contDiffAt hNear).of_le (by simp)
    have hk : ContDiffAt ℝ 2 P.fields.k (u,0) :=
      (P.fields.smooth.1.contDiffAt hNear).of_le (by simp)
    have hy : ContDiffAt ℝ 2 y (u,0) :=
      ((contDiffAt_const.mul contDiffAt_snd).mul hF).div_const 2
    have hw : ContDiffAt ℝ 2 w (u,0) :=
      (contDiffAt_const.mul ((contDiffAt_const.mul hk).sub (contDiffAt_const.mul (hd u hu).1))).add
        (((contDiffAt_const.mul (hd u hu).1).mul (contDiffAt_snd.pow 2)).mul (hF.pow 2))
    refine ⟨seedMaster_det_block_contDiffAt ?_,seedMaster_det_block_contDiffAt ?_,?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact contDiffAt_snd.mul ((contDiffAt_const (c := (polarA c a)^2)).add (hy.pow 2))
      · exact hw
      · exact ((((contDiffAt_const (c := (2 : ℝ))).mul contDiffAt_snd).mul hy).mul hg).sub hw
      · exact contDiffAt_snd.mul (hg.pow 2)
    · intro i j
      fin_cases i <;> fin_cases j
      · exact contDiffAt_const
      · exact contDiffAt_const
      · exact hy
      · exact hg
    · have hw₀ : w (u,0) = a/c.gamma*(a-2) := by
        dsimp only [w,Prod.snd]
        rw [(P.fields.vertex u hu).2.2.2.1,(hd u hu).2]
        ring
      have hDet : (M₀ (u,0)).det = (a/c.gamma*(a-2))^2 := by
        simp [M₀,Matrix.det_fin_two,hw₀,pow_two]
      rw [hDet]
      have ha₀ : 0 < a := by linarith
      exact (pow_pos (mul_pos (div_pos ha₀ (QG.Geometry.gamma_pos c)) (sub_pos.2 ha)) 2).ne'.isUnit
  · intro p hp
    have hV' : P.fields.V p = p.2*d p := hV p hp
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₀,y,g,w,seedHighPolarM,polarEntries,seedHighPolarX,seedHighPolarY,
          monopoleG,seedHighPolarW,hV',smul_eq_mul] <;> ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B₀,y,g,seedHighPolarB,polarColumns,seedHighPolarX,seedHighPolarY,
          monopoleG,smul_eq_mul] <;> ring

end QG.Scalar.Laboratory
