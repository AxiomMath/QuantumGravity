import QG.Scalar.Measurements.NullFaces.Curvature.SeedBondiChart

/-! Orientation of the original incoming signed chart. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private angularSliceDeriv radialSliceDeriv angularSliceDeriv_eq radialSliceDeriv_eq
  from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ}

/-- Quotient Jacobian in the order (clock, areal radius) to (date, ADM radius). -/
def seedFluxQuotientDet (q : QuotientPoint → QuotientPoint) (a : QuotientPoint) : ℝ :=
  let U := fderiv ℝ q a (1,0)
  let R := fderiv ℝ q a (0,1)
  U.1 * R.2 - U.2 * R.1

/-- The original signed incoming chart keeps the vertex orientation on its
positive radial side, including the exterior rim cut. -/
theorem SeedDiamondRawInputs.seedFluxQuotientDet_neg
    (P : SeedDiamondRawInputs e z τ b) {u r : ℝ}
    (ha : (u,r) ∈ P.U ×ˢ P.S) (hr : 0 ≤ r) :
    seedFluxQuotientDet P.q (u,r) < 0 := by
  have hOpen := P.open_u.prod P.open_s
  have hZero : (0 : ℝ) ∈ P.S := P.arc ⟨le_rfl,P.rim_pos.le⟩
  have hAxis : (u,0) ∈ P.U ×ˢ P.S := ⟨ha.1,hZero⟩
  have hAt (a : QuotientPoint) (hm : a ∈ P.U ×ˢ P.S) : DifferentiableAt ℝ P.q a :=
    (P.smooth.contDiffAt (hOpen.mem_nhds hm)).differentiableAt (by simp)
  have hRadius (a : QuotientPoint) (hm : a ∈ P.U ×ˢ P.S) :
      0 < (fderiv ℝ P.q a (0,1)).2 := by
    obtain ⟨hv,d,hd,hRay⟩ := P.ray a hm
    rw [← radialSliceDeriv_eq (hAt a hm), radialSliceDeriv, hRay.deriv]
    exact mul_pos hv hd
  have hAxisDeriv : HasDerivAt (fun w => P.q (w,0)) (fderiv ℝ P.q (u,0) (1,0)) u := by
    have h := (hAt (u,0) hAxis).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u (0 : ℝ)))
    exact h
  have hRadZero : (fderiv ℝ P.q (u,0) (1,0)).2 = 0 := by
    have hEq : (fun w => (P.q (w,0)).2) =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      (show ∀ᶠ w in 𝓝 u, w ∈ P.U from P.open_u.mem_nhds ha.1).mono
        fun w hw => (P.fields.vertex w hw).1
    have hAxisR : HasDerivAt (fun w => (P.q (w,0)).2) (fderiv ℝ P.q (u,0) (1,0)).2 u := by
      simpa using hAxisDeriv.hasFDerivAt.snd.hasDerivAt
    rw [← hAxisR.deriv, hEq.deriv_eq]
    simp
  have hTimeNeg : (fderiv ℝ P.q (u,0) (1,0)).1 < 0 := by
    have hClock : (fun w => radialMap P.q (w,0) 0) = fun w => ((P.q (w,0)).1,0) := by
      funext w
      simp [radialMap]
    have h := (P.fields.vertex u ha.1).2.1
    change (deriv (fun w => radialMap P.q (w,0) 0) u).1 < 0 at h
    rw [hClock, (hAxisDeriv.hasFDerivAt.fst.hasDerivAt.prodMk
      (hasDerivAt_const u (0 : Space3))).deriv] at h
    simpa using h
  have hNegZero : seedFluxQuotientDet P.q (u,0) < 0 := by
    simp only [seedFluxQuotientDet, hRadZero, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos hTimeNeg (hRadius _ hAxis)
  have hSub : Icc 0 r ⊆ P.S := P.convex_s.ordConnected.out hZero ha.2
  have hDetNonzero (s : ℝ) (hs : s ∈ Icc 0 r) : seedFluxQuotientDet P.q (u,s) ≠ 0 := by
    rcases hs.1.eq_or_lt with he | hPos
    · subst s
      exact hNegZero.ne
    have hPoint : (u,s) ∈ P.U ×ˢ P.S := ⟨ha.1,hSub hs⟩
    let L := fderiv ℝ P.q (u,s)
    let U := L (1,0)
    let R := L (0,1)
    intro hDet
    have hKer : L (R.2,-U.2) = L (0,0) := by
      rw [show ((R.2,-U.2) : QuotientPoint) = R.2 • ((1,0) : QuotientPoint) +
          (-U.2) • ((0,1) : QuotientPoint) by simp, map_add, map_smul, map_smul]
      rw [show ((0,0) : QuotientPoint) = 0 from rfl, map_zero]
      change R.2 • U + (-U.2) • R = 0
      change U.1 * R.2 - U.2 * R.1 = 0 at hDet
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
        linarith only [hDet]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
        ring
    exact (hRadius _ hPoint).ne' (congrArg Prod.fst
      ((P.bondiChart_bijective_derivative hPoint hPos).1 hKer))
  have hL : ContinuousOn (fun s : ℝ => fderiv ℝ P.q (u,s)) (Icc 0 r) :=
    ((P.smooth.fderiv_of_isOpen hOpen (m := ∞) (by simp)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨ha.1,hSub hs⟩))
  have hU := hL.clm_apply (continuousOn_const (c := ((1,0) : QuotientPoint)))
  have hR := hL.clm_apply (continuousOn_const (c := ((0,1) : QuotientPoint)))
  have hCont : ContinuousOn (fun s => seedFluxQuotientDet P.q (u,s)) (Icc 0 r) :=
    (hU.fst.mul hR.snd).sub (hU.snd.mul hR.fst)
  by_contra! h
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hr hCont (show (0 : ℝ) ∈
      Icc (seedFluxQuotientDet P.q (u,0)) (seedFluxQuotientDet P.q (u,r)) from ⟨hNegZero.le,h⟩)
  exact hDetNonzero s hs he

end QG.Scalar.Laboratory
