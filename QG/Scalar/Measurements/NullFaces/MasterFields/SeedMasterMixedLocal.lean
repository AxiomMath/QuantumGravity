import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedChart
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedCauchy
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterMixedRotation

/-! Local master solutions on the tilted graph with prescribed configurations. -/

noncomputable section

open Filter Metric Set
open QG.ScalarModel.Null (QuotientPoint)
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false

private theorem mixedLocal_zero_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : QuotientPoint → QuotientPoint} {p : QuotientPoint} {r : ℝ}
    (hF : ContinuousAt F p) (hDiag : F p = (r,r)) {U : QuotientPoint → E} {f : ℝ → E}
    (hZero : ∀ l b : ℝ, (∀ t ∈ Icc l b, f t = 0 ∧ deriv f t = 0) →
      ∀ q ∈ Icc l b ×ˢ Icc l b, U q = 0)
    (hf : f =ᶠ[𝓝 r] 0) : (U ∘ F) =ᶠ[𝓝 p] 0 := by
  have he : {t : ℝ | f t = 0 ∧ deriv f t = 0} ∈ 𝓝 r :=
    (eventually_eventuallyEq_nhds.mpr hf).mono fun t ht =>
      ⟨ht.eq_of_nhds, ht.deriv_eq.trans (deriv_const t (0 : E))⟩
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp he
  let I := Icc (r-δ/2) (r+δ/2)
  have hI : I ∈ 𝓝 r := Icc_mem_nhds (by linarith) (by linarith)
  have hData (t : ℝ) (ht : t ∈ I) : f t = 0 ∧ deriv f t = 0 := by
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hSquareI : I ×ˢ I ∈ 𝓝 (F p) := by
    rw [hDiag,nhds_prod_eq]
    exact Filter.prod_mem_prod hI hI
  filter_upwards [hF.preimage_mem_nhds hSquareI] with q hq
  exact hZero (r-δ/2) (r+δ/2) hData (F q) hq

/-- A fixed physical graph neighborhood admits a smooth master solution for
each smooth configuration. The solution has zero date derivative on the graph
and vanishes near graph points where the configuration vanishes locally. -/
theorem seedMasterMixedLocal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {O : Set QuotientPoint} (hO : IsOpen O)
    {d : QuotientPoint → ℝ} {M P Z : QuotientPoint → E →L[ℝ] E}
    (hd : ContDiffOn ℝ ∞ d O) (hM : ContDiffOn ℝ ∞ M O)
    (hP : ContDiffOn ℝ ∞ P O) (hZ : ContDiffOn ℝ ∞ Z O) {s R r₀ : ℝ}
    (hs : 0 < s) (hr₀ : 0 < r₀)
    (hp₀ : (s*(R-r₀),r₀) ∈ O) (hsp : s*d (s*(R-r₀),r₀) < 2)
    (hInv : ∀ p ∈ O, ∀ w : E, P p (M p w) = w ∧ M p (P p w) = w) :
    ∃ G : Set QuotientPoint, IsOpen G ∧ (s*(R-r₀),r₀) ∈ G ∧ G ⊆ O ∧
      ∀ f : ℝ → E, ContDiff ℝ ∞ f →
        ∃ T : QuotientPoint → E, ContDiffOn ℝ ∞ T G ∧
          (∀ p ∈ G,
            let A := (P p).comp (angularSliceDeriv M p - (d p/2) • radialSliceDeriv M p)
            (2 : ℝ) • (radialSliceDeriv (angularSliceDeriv T) p + A (radialSliceDeriv T p)) =
              radialSliceDeriv (fun q => d q • radialSliceDeriv T q) p + Z p (T p)) ∧
          ∀ r : ℝ, let p : QuotientPoint := (s*(R-r),r)
            p ∈ G → T p = f r ∧ radialSliceDeriv T p = deriv f r ∧
              angularSliceDeriv T p = 0 ∧ (f =ᶠ[𝓝 r] 0 → T =ᶠ[𝓝 p] 0) := by
  obtain ⟨F,h₀,hSource,_,hF,_,_,_,β,_,hDer,hDiag,
    ε₀,hε₀,hSquare,_,A,B,C,hA,hB,hC,hCoeff⟩ :=
    seedMasterMixedChart hO hd hM hP hZ hs hr₀ hp₀ hsp
  obtain ⟨ε,hε,_,hCauchy⟩ := seedMasterMixedCauchy (isOpen_ball.prod isOpen_ball)
    (show (r₀,r₀) ∈ ball r₀ ε₀ ×ˢ ball r₀ ε₀ from ⟨mem_ball_self hε₀,mem_ball_self hε₀⟩)
    (hA.mono hSquare) (hB.mono hSquare) (hC.mono hSquare)
  let J := ball r₀ ε ×ˢ ball r₀ ε
  let G := F.source ∩ F ⁻¹' J
  have hG : IsOpen G := F.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball)
  have hpG : (s*(R-r₀),r₀) ∈ G := by
    refine ⟨h₀,?_⟩
    change F (s*(R-r₀),r₀) ∈ J
    rw [(hDiag r₀ h₀).1]
    exact ⟨mem_ball_self hε,mem_ball_self hε⟩
  have hSub : G ⊆ O := fun _ hp => (hSource hp.1).1
  have hFG := hF.mono (show G ⊆ F.source from inter_subset_left)
  have hdG := hd.mono hSub
  have hChart (p : QuotientPoint) (hp : p ∈ G) :
      fderiv ℝ F p (0,1) = (0,β p) ∧ fderiv ℝ F p (1,-d p/2) = (-1/s,0) :=
    (hDer p hp.1).2
  have hβ (p : QuotientPoint) (hp : p ∈ G) : 0 < β p := (hDer p hp.1).1
  refine ⟨G,hG,hpG,hSub,fun f hf => ?_⟩
  obtain ⟨U,V,hU,hV,hEq,hDataU,hDataV,hZero⟩ := hCauchy f hf
  have hRot (p : QuotientPoint) (hp : p ∈ G) :
      V (F p) = M p (radialSliceDeriv U (F p)) := by
    rw [(hEq (F p) hp.2).1,(hCoeff p hp.1).1,(hInv p (hSub hp) (V (F p))).2]
  have hEqV (p : QuotientPoint) (hp : p ∈ G) : angularSliceDeriv V (F p) =
      (2*(-1/s)*β p)⁻¹ • M p (Z p (U (F p))) := by
    rw [(hEq (F p) hp.2).2,(hCoeff p hp.1).2.1,
      smul_apply,ContinuousLinearMap.comp_apply]
  obtain ⟨hT,hEquation⟩ := seedMasterMixedRotation hG hs hdG hFG (hM.mono hSub) hU hV hChart hβ
    (fun p hp w => (hInv p (hSub hp) w).1) hRot hEqV
  obtain ⟨_,hPull⟩ := seedMasterTiltedPullback hG hs hdG hFG hU hChart
  refine ⟨U ∘ F,hT,hEquation,fun r => ?_⟩
  intro p hp
  have hDiagF : F p = (r,r) := (hDiag r hp.1).1
  have hNorm : β p * (1-s*d p/2) = 1 := (hDiag r hp.1).2
  have hInvβ : (β p)⁻¹ = 1-s*d p/2 := by
    apply mul_left_cancel₀ (hβ p hp).ne'
    rw [mul_inv_cancel₀ (hβ p hp).ne',hNorm]
  have hSquareR : (r,r) ∈ J := hDiagF ▸ hp.2
  have hCoeffs := hCoeff p hp.1
  rw [hDiagF] at hCoeffs
  have hWy : radialSliceDeriv U (r,r) = (1-s*d p/2) • deriv f r := by
    rw [(hEq (r,r) hSquareR).1,hDataV r hSquareR.1,hCoeffs.1,hCoeffs.2.2,
      smul_apply,map_smul,(hInv p (hSub hp) (deriv f r)).1,hInvβ]
  obtain ⟨hVal,hRad,hAng⟩ := seedMasterTiltedPullback_graph hs hU hf hDiagF hNorm
    hDataU hWy (hPull p hp).1 (hPull p hp).2.1
  refine ⟨hVal,hRad,hAng,fun hfZero => ?_⟩
  apply mixedLocal_zero_germ (hF.continuousOn p hp.1 |>.continuousAt (F.open_source.mem_nhds hp.1))
    hDiagF _ hfZero
  exact fun l b hData q hq => (hZero l b hData q hq).1

end QG.Scalar.Laboratory
