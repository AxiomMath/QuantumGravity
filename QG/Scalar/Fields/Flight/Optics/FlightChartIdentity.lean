import QG.Scalar.Fields.Flight.Optics.FlightChartRay
import QG.Scalar.Measurements.Stations.Optics.StationOpticalRaw
import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice

/-! The incoming proper clock of a physical probe is determined by its
recovered optical points. The normalization is fixed at the equator. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {χ : Test} {θ : Param} {τ d t ε : ℝ}
    {F : QuotientPoint → QuotientPoint}

theorem flight_chart_identity (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {P : SeedDiamondRawInputs e z τ d} (hχ : Completion χ) (hz : Seed c χ θ z)
    {Q : QuotientPoint → QuotientPoint} {u v : QuotientPoint → ℝ}
    (ht : t < 0) (hd : d < ε) (h : StationProbeChart P d t Q u v)
    (hRec : ∀ p : QuotientPoint, t ≤ p.1 → p.1+p.2 ≤ d → 0 < p.2 → P.q (Q p) = F p)
    (p : QuotientPoint) (h₀ : 0 ≤ p.1) (h₁ : p.1+p.2 ≤ d) (hr : 0 < p.2) :
    Q p = (A.K (p.1+p.2) - A.K d,singletonPsi e z (F p)^2 * (F p).2) := by
  have hD := P.radius_pos
  have hSquare {s : ℝ} (hs : s ∈ Icc 0 d) : (s,0) ∈ stationOpticalSquare ε :=
    ⟨⟨(neg_lt_zero.mpr A.width).trans_le hs.1,hs.2.trans_lt hd⟩,
      neg_lt_zero.mpr A.width,A.width⟩
  let a (s : ℝ) := (Q (s,0)).1
  have hRay (s : ℝ) (hs : s ∈ Icc 0 d) :=
    flight_chart_ray h hRec (ht.trans_le hs.1) hs.2 (A.smooth.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hSquare hs)))
  have hAxis (s : ℝ) (hs : s ∈ Icc 0 d) : P.q (a s,0) = F (s,0) := by
    have hQ : Q (s,0) = (a s,0) :=
      Prod.ext rfl (h.axis s ⟨ht.le.trans hs.1,hs.2⟩).2.2
    rw [← hQ]
    exact (hRay s hs).1
  have hK (s : ℝ) (hs : s ∈ Icc 0 d) : A.C (P.q (a s,0)) = A.K s := by
    rw [hAxis s hs,A.clock _ (hSquare hs),add_zero]
  have hEnd : a d = 0 := by
    have hAt : Q (0,d) ∈ P.U ×ˢ P.S := (h.interior (0,d) ht.le (by simp) hD).2.1
    have he : Q (0,d) = (0,P.rim) := P.injective hAt
      ⟨P.zero_u,P.arc (right_mem_Icc.mpr P.rim_pos.le)⟩ (by
        rw [P.equator,hRec (0,d) ht.le (by simp) hD,A.equator d
          ⟨(neg_lt_zero.mpr A.width).trans hD,hd⟩])
    have h₀' := (hRay d (right_mem_Icc.mpr hD.le)).2 d
      ⟨hD.le,by linarith only [ht]⟩
    rw [sub_self,he] at h₀'
    exact h₀'.symm
  obtain ⟨hAreal,hRaw⟩ := P.stationOpticalRaw hχ hz
  have hDiff (s : ℝ) (hs : s ∈ Icc 0 d) :
      HasDerivWithinAt (fun r => A.K r - a r) 0 (Icc 0 d) s := by
    obtain ⟨hSmooth,hU,_⟩ := h.axis s ⟨ht.le.trans hs.1,hs.2⟩
    have hLine : DifferentiableAt ℝ (fun r : ℝ => (r,(0:ℝ))) s :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have ha : DifferentiableAt ℝ a s := (hSmooth.differentiableAt_one.comp s hLine).fst
    let q := P.q (a s,0)
    have hSrc : (A.y,q) ∈ A.H.source := by
      dsimp only [q]
      rw [hAxis s hs]
      exact A.image _ (hSquare hs)
    have hZero : q.2 = 0 := (P.fields.vertex (a s) hU).1
    have hq : (q.1,(0:ℝ)) = q := Prod.ext rfl hZero.symm
    have hAx := A.axis q.1 (by rw [hq]; exact hSrc)
    rw [hq] at hAx
    have hTime := hAx.comp (a s) (hRaw (a s) hU)
    have hOne : -(singletonLapse e z q) * -(singletonLapse e z q)⁻¹ = 1 := by
      rw [neg_mul_neg,mul_inv_cancel₀ (A.pos _ hSrc).2.1.ne']
    change HasDerivAt (fun r => A.C ((P.q (r,0)).1,0))
      (-(singletonLapse e z q) * -(singletonLapse e z q)⁻¹) (a s) at hTime
    rw [hOne] at hTime
    have hKDer := (hTime.comp s ha.hasDerivAt).hasDerivWithinAt (s := Icc 0 d)
    have hK' : HasDerivWithinAt A.K (deriv a s) (Icc 0 d) s := by
      rw [one_mul] at hKDer
      apply hKDer.congr_of_mem _ hs
      intro r hr'
      have hVert := (P.fields.vertex (a r) (h.axis r ⟨ht.le.trans hr'.1,hr'.2⟩).2.1).1
      change A.K r = A.C ((P.q (a r,0)).1,0)
      rw [show ((P.q (a r,0)).1,(0:ℝ)) = P.q (a r,0) from Prod.ext rfl hVert.symm]
      exact (hK r hr').symm
    have hSub := hK'.sub ha.hasDerivAt.hasDerivWithinAt
    rw [sub_self] at hSub
    exact hSub
  have hs : p.1+p.2 ∈ Icc 0 d := ⟨add_nonneg h₀ hr.le,h₁⟩
  have hEq := (convex_Icc 0 d).is_const_of_fderivWithin_eq_zero
    (f := fun s => A.K s - a s)
    (fun s hs => (hDiff s hs).differentiableWithinAt)
    (fun s hs => (hDiff s hs).hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc hD s hs) |>.trans (by simp))
    hs (right_mem_Icc.mpr hD.le)
  have hLeg : (Q p).1 = a (p.1+p.2) := by
    have hRad := (hRay _ hs).2 p.2 ⟨hr.le,by linarith only [h₀,ht]⟩
    rwa [add_sub_cancel_right] at hRad
  refine Prod.ext ?_ ?_
  · change (Q p).1 = A.K (p.1+p.2) - A.K d
    rw [hLeg]
    linarith only [hEq,hEnd]
  · obtain ⟨_,hAt,hPos,_⟩ := h.interior p (ht.le.trans h₀) h₁ hr
    rw [← hRec p (ht.le.trans h₀) h₁ hr]
    exact (hAreal _ hAt hPos.le).symm

end QG.Scalar.Fields
