import QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyRead

/-! The even radial flux identity for the literal high-mode momentum read. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open QG.ScalarModel.Null (Block2 Completion Duo ModeIndex Param Seed angular dot2)
open QG.Canonical.Null (Diamond polarB polarM polarJ)
open scoped ContDiff Matrix Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private polarHasDerivAt_mulVec from QG.Scalar.Measurements.NullFaces.Charts.FacePolarRadialRead
open private highEnergy_a from QG.Scalar.Measurements.NullFaces.Flux.SeedHighEnergyCoefficients

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The skew product of the two components, in areal radius. -/
def seedFluxEvenSkew (H G : ℝ → Duo) (r : ℝ) : ℝ :=
  dot2 (H r) (deriv G r) - dot2 (deriv H r) (G r)

def seedFluxEvenShift (D : Diamond e b z) (a : ℝ) (H : ℝ → Duo) (r : ℝ) : Duo :=
  ((polarM D a r)⁻¹).mulVec (seedPolarMomentum D a H r)

def seedFluxEvenRead (D : Diamond e b z) (a : ℝ) (H : ℝ → Duo) (r : ℝ) : Duo :=
  H r - (polarB D a r).mulVec (seedFluxEvenShift D a H r)

/-- The boundary term for the two-component skew product. -/
def seedFluxEvenBoundary (D : Diamond e b z) (a : ℝ) (H G : ℝ → Duo) (r : ℝ) : ℝ :=
  let B := polarB D a r
  let M := polarM D a r
  let t := seedFluxEvenShift D a H r
  let s := seedFluxEvenShift D a G r
  dot2 (seedFluxEvenRead D a H r) (B.mulVec s) -
    dot2 (B.mulVec t) (seedFluxEvenRead D a G r) +
    dot2 t ((M - Bᵀ * B).mulVec s)

private theorem seedFluxEven_dotDeriv {u v : ℝ → Duo} {u' v' : Duo} {r : ℝ}
    (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) :
    HasDerivAt (fun q => dot2 (u q) (v q))
      (dot2 u' (v r) + dot2 (u r) v') r := by
  simpa only [dot2, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 2))) =>
      (hasDerivAt_pi.mp hu i).fun_mul (hasDerivAt_pi.mp hv i))

private theorem seedFluxEven_transposeDeriv {F : ℝ → Block2} {A : Block2} {r : ℝ}
    (hF : HasDerivAt F A r) : HasDerivAt (fun s => (F s)ᵀ) Aᵀ r :=
  hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hF j) i

private theorem seedFluxEven_skewAlgebra {M B : ℝ → Block2} {H G t s : ℝ → Duo}
    {r : ℝ} {J B' : Block2} {H' G' t' s' : Duo}
    (hGram : M r + (M r)ᵀ = (2 : ℝ) • ((B r)ᵀ * B r))
    (hB : HasDerivAt B B' r)
    (hM : HasDerivAt M
      ((2 : ℝ) • ((B r)ᵀ * (B' + B r * J)) - Jᵀ * M r - M r * J) r)
    (hH : HasDerivAt H H' r) (hG : HasDerivAt G G' r)
    (ht : HasDerivAt t t' r) (hs : HasDerivAt s s' r)
    (hn : HasDerivAt (fun q => (M q).mulVec (t q))
      ((2 : ℝ) • (B r)ᵀ.mulVec H' - Jᵀ.mulVec ((M r).mulVec (t r))) r)
    (hm : HasDerivAt (fun q => (M q).mulVec (s q))
      ((2 : ℝ) • (B r)ᵀ.mulVec G' - Jᵀ.mulVec ((M r).mulVec (s r))) r) :
    let T (q : ℝ) := H q - (B q).mulVec (t q)
    let V (q : ℝ) := G q - (B q).mulVec (s q)
    HasDerivAt (fun q =>
      dot2 (T q) ((B q).mulVec (s q)) - dot2 ((B q).mulVec (t q)) (V q) +
        dot2 (t q) ((M q - (B q)ᵀ * B q).mulVec (s q)))
      (seedFluxEvenSkew H G r - seedFluxEvenSkew T V r) r := by
  intro T V
  let U (q : ℝ) := (B q).mulVec (t q)
  let W (q : ℝ) := (B q).mulVec (s q)
  let K (q : ℝ) := M q - (B q)ᵀ * B q
  let M' := (2 : ℝ) • ((B r)ᵀ * (B' + B r * J)) - Jᵀ * M r - M r * J
  have hU := polarHasDerivAt_mulVec hB ht
  have hW := polarHasDerivAt_mulVec hB hs
  have hT : HasDerivAt T (H' - _) r := hH.sub hU
  have hV : HasDerivAt V (G' - _) r := hG.sub hW
  have hK : HasDerivAt K (M' - (B'ᵀ * B r + (B r)ᵀ * B')) r :=
    hM.sub ((seedFluxEven_transposeDeriv hB).mul hB)
  have hFun : (fun q => dot2 (T q) (W q) - dot2 (U q) (V q) + dot2 (t q) ((K q).mulVec (s q))) =
      (fun q => dot2 (H q) (W q) - dot2 (U q) (G q) + dot2 (t q) ((K q).mulVec (s q))) := by
    funext q
    simp only [T, V, U, W, dot2, Fin.sum_univ_two, Pi.sub_apply]
    ring
  change HasDerivAt (fun q => dot2 (T q) (W q) - dot2 (U q) (V q) + dot2 (t q) ((K q).mulVec (s q))) _ r
  rw [hFun]
  refine (((seedFluxEven_dotDeriv hH hW).sub (seedFluxEven_dotDeriv hU hG)).add
    (seedFluxEven_dotDeriv ht (polarHasDerivAt_mulVec hK hs))).congr_deriv ?_
  rw [seedFluxEvenSkew, seedFluxEvenSkew, hH.deriv, hG.deriv, hT.deriv, hV.deriv]
  have hTrans : M'ᵀ + (M r)ᵀ * J - Jᵀ * M r = (2 : ℝ) • (B'ᵀ * B r) := by
    ext i j
    have h := congrArg (fun A : Block2 => (Jᵀ * A) i j) hGram
    simp only [Matrix.mul_add, Matrix.mul_smul] at h
    fin_cases i <;> fin_cases j <;>
      simp only [M', Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
        Matrix.transpose_transpose, Matrix.mul_add,
        Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two] at h ⊢ <;>
      linear_combination -h
  have hnt := congrArg (fun v => dot2 v (s r))
    ((polarHasDerivAt_mulVec hM ht).unique hn)
  have hms := congrArg (dot2 (t r))
    ((polarHasDerivAt_mulVec hM hs).unique hm)
  have hTr := congrArg (fun A : Block2 => dot2 (t r) (A.mulVec (s r))) hTrans
  have hGramT := congrArg (fun A : Block2 => dot2 t' (A.mulVec (s r))) hGram
  change dot2 ((M'.mulVec (t r)) + (M r).mulVec t') (s r) = _ at hnt
  change dot2 (t r) ((M'.mulVec (s r)) + (M r).mulVec s') = _ at hms
  simp only [T,V,K,M',dot2,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.mul_apply,
    Matrix.smul_apply,Matrix.transpose_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply] at hnt hms hTr hGramT ⊢
  linear_combination -hnt + hms + hTr + hGramT

private theorem seedFluxEven_det_pos (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (hD : FacePolarCertified (P.realize hχ hz))
    (j : ModeIndex) (hj : 2 ≤ j.degree) {r : ℝ} (hr : r ∈ Ioc 0 (P.realize hχ hz).rim) :
    0 < (polarM (P.realize hχ hz) (angular j) r).det := by
  have hA : 0 < QG.ScalarModel.Null.polarA c (angular j) := by
    have h₆ := highEnergy_a j hj
    exact Real.sqrt_pos.2
      (div_pos (mul_pos (by linarith) (by linarith)) (QG.Geometry.gamma_pos c))
  exact (show 0 < (QG.ScalarModel.Null.polarA c (angular j))^4*r^2/4 by positivity [hr.1]).trans_le
    (hD.det hr j hj).1

/-- At a positive cut the momentum built on the certified seed gives the
exact derivative of the endpoint expression for the even skew difference. -/
theorem SeedDiamondRawInputs.seedFluxEven_boundary_hasDerivAt
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    FacePolarCertified D → ∀ (j : ModeIndex), 2 ≤ j.degree → ∀ (H G : ℝ → Duo),
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m H r) →
      (∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m G r) →
      ∀ {r : ℝ}, r ∈ Ioc 0 D.rim →
        let a := angular j
        HasDerivAt (seedFluxEvenBoundary D a H G)
          (seedFluxEvenSkew H G r -
            seedFluxEvenSkew (seedFluxEvenRead D a H) (seedFluxEvenRead D a G) r) r := by
  intro D hD j hj H G hH hG r hr a
  let M := polarM D a
  let B := polarB D a
  let J := polarJ D r
  let N (Y : ℝ → Duo) := seedPolarMomentum D a Y
  let t (Y : ℝ → Duo) := seedFluxEvenShift D a Y
  have ha : 2 ≤ a := (by norm_num : (2 : ℝ) ≤ 6).trans (highEnergy_a j hj)
  have hM := P.realize_polarM_derivative hχ hz hr ha
  have hB := ((P.realize_polarB_contDiffAt hχ hz a hr).differentiableAt (by simp)).hasDerivAt
  have hdet : 0 < (M r).det := seedFluxEven_det_pos P hχ hz hD j hj hr
  have hUnit : IsUnit (M r) :=
    (Matrix.isUnit_iff_isUnit_det (M r)).mpr (isUnit_iff_ne_zero.mpr hdet.ne')
  have hInverse : DifferentiableAt ℝ (fun s => (M s)⁻¹) r := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    have h := (contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) hUnit.unit).differentiableAt_one
    rw [hUnit.unit_spec] at h
    exact h.comp r hM.differentiableAt
  have hNear : ∀ᶠ q in 𝓝 r, (M q).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp hM.continuousAt).eventually_ne hdet.ne'
  have hRecover {q : ℝ} (hq : (M q).det ≠ 0) (Y : ℝ → Duo) :
      (M q).mulVec (t Y q) = N Y q := by
    change (M q).mulVec ((M q)⁻¹.mulVec (N Y q)) = _
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq), one_mulVec]
  have hData (Y : ℝ → Duo) (hY : ∀ r ∈ Icc 0 D.rim, ∀ m : ℕ, ContDiffAt ℝ m Y r) :
      DifferentiableAt ℝ (t Y) r ∧
      HasDerivAt (fun q => (M q).mulVec (t Y q))
        ((2 : ℝ) • (B r)ᵀ.mulVec (deriv Y r) - Jᵀ.mulVec ((M r).mulVec (t Y r))) r := by
    have hN := (P.physicalPolarMomentum hχ hz a Y hY).2.2.2.2 r hr
    change HasDerivAt (N Y) ((2 : ℝ) • (B r)ᵀ.mulVec (deriv Y r) - Jᵀ.mulVec (N Y r)) r at hN
    refine ⟨(polarHasDerivAt_mulVec hInverse.hasDerivAt hN).differentiableAt, ?_⟩
    rw [hRecover hdet.ne']
    exact hN.congr_of_eventuallyEq (hNear.mono fun q hq => hRecover hq Y)
  obtain ⟨ht,hn⟩ := hData H hH
  obtain ⟨hs,hm⟩ := hData G hG
  exact seedFluxEven_skewAlgebra (by simpa only [two_nsmul, two_smul] using facePolarM_add_transpose D a r) hB hM
    ((hH r (Ioc_subset_Icc_self hr) 1).differentiableAt_one.hasDerivAt)
    ((hG r (Ioc_subset_Icc_self hr) 1).differentiableAt_one.hasDerivAt)
    ht.hasDerivAt hs.hasDerivAt hn hm

end QG.Scalar.Laboratory
