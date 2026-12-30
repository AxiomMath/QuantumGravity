import QG.Scalar.Measurements.Stations.Optics.StationRankPatch
import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoordinate
import QG.Scalar.Measurements.Stations.Rays.RadialClock

/-! Uniform areal and affine rates on the incoming cap. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open PilotGrazingAmbient QG.Boson QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}

open private singletonPsi from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private seedDiamond_integralClock from QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondAssembly

/-- Uniform bounds for the derivative of the cap radius on a registered box. -/
theorem StationRankBox.capRadius (R : StationRankBox D B) (hb : 0 < b) :
    ∃ L ≥ (1:ℝ), ∀ θ ∈ closedBall p B.r,
      let f := fun x => (D.bondi θ b (b-x,x)).2
      ∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 f x ∧ L⁻¹ ≤ deriv f x ∧ deriv f x ≤ L := by
  let I := Ioo (b - D.ε) D.ε
  let K := closedBall p B.r ×ˢ Icc 0 b
  let site (q : Param × ℝ) : Param × QuotientPoint := (q.1,(b-q.2,q.2))
  let jointRadius (q : Param × QuotientPoint) :=
    (singletonPsi e (seedLabel c χ q.1) (D.F q))^2 * (D.F q).2
  let radius := jointRadius ∘ site
  let slope := seedFibreDerivative radius
  have hbε : b < D.ε := by linarith only [hb,R.width]
  have hSite : ContDiff ℝ ∞ site :=
    contDiff_fst.prodMk ((contDiff_const.sub contDiff_snd).prodMk contDiff_snd)
  have hSiteMaps : MapsTo site (D.O ×ˢ I) (D.O ×ˢ stationOpticalSquare D.ε) := by
    intro q hq
    have hl : b - D.ε < q.2 := hq.2.1
    have hu : q.2 < D.ε := hq.2.2
    exact ⟨hq.1,⟨by dsimp [site]; linarith, by dsimp [site]; linarith⟩,
      ⟨by dsimp [site]; linarith,hu⟩⟩
  have hJoint : ContDiffOn ℝ ∞ jointRadius (D.O ×ˢ stationOpticalSquare D.ε) :=
    (D.patch.conformal.pow 2).mul D.patch.smooth.snd
  have hRadius : ContDiffOn ℝ ∞ radius (D.O ×ˢ I) :=
    hJoint.comp hSite.contDiffOn hSiteMaps
  have hKSub : K ⊆ D.O ×ˢ I := by
    intro q hq
    have hl : 0 ≤ q.2 := hq.2.1
    exact ⟨(R.covered q.1 hq.1).1,⟨by linarith only [hbε,hl],hq.2.2.trans_lt hbε⟩⟩
  have hAt (q : Param × ℝ) (hq : q ∈ K) : ContDiffAt ℝ ∞ radius q :=
    hRadius.contDiffAt ((D.patch.opened.prod isOpen_Ioo).mem_nhds (hKSub hq))
  have hSlope : ContinuousOn slope K :=
    (seedFibreDerivative_smooth D.patch.opened isOpen_Ioo hRadius).continuousOn.mono hKSub
  have hDerivative (q : Param × ℝ) (hq : q ∈ K) :
      HasDerivAt (fun s => radius (q.1,s)) (slope q) q.2 :=
    ((hAt q hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))
  have hMember (θ : Param) (hθ : θ ∈ closedBall p B.r) :
      (fun s => radius (θ,s)) = (fun s => (D.bondi θ b (b-s,s)).2) ∧
        ∀ s ∈ Icc 0 b, 0 < deriv (fun t => radius (θ,t)) s := by
    have hV := B.covers hθ
    have hRaw : ∃ P : SeedDiamondRawInputs e (B.z θ) τ b, Seed c χ θ (B.z θ) := by
      obtain ⟨P,hz,_⟩ := B.raw θ hV
      exact ⟨P,hz⟩
    rw [B.label θ hV] at hRaw
    obtain ⟨P,hz⟩ := hRaw
    obtain ⟨A,_,_,hRead⟩ := D.slice θ (R.covered θ hθ).1
    obtain ⟨_,_,_,hSub,_,hPositive,_,_⟩ := A.incomingRadius hχ hz P hbε
    exact ⟨funext fun s => hRead (b-s,s),fun s hs => hPositive s (hSub hs)⟩
  have hPositive (q : Param × ℝ) (hq : q ∈ K) : 0 < slope q :=
    (hDerivative q hq).deriv ▸ (hMember q.1 hq.1).2 q.2 hq.2
  have hCompact : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hNonempty : K.Nonempty := ⟨(p,0),mem_closedBall_self B.positive.1.le,le_rfl,hb.le⟩
  obtain ⟨q₀,hq₀,hMin⟩ := hCompact.exists_isMinOn hNonempty hSlope
  obtain ⟨q₁,hq₁,hMax⟩ := hCompact.exists_isMaxOn hNonempty hSlope
  let L := max 1 (max (slope q₀)⁻¹ (slope q₁))
  have hL : 1 ≤ L := le_max_left _ _
  have hLower : L⁻¹ ≤ slope q₀ :=
    (inv_le_comm₀ (zero_lt_one.trans_le hL) (hPositive q₀ hq₀)).2
      ((le_max_left _ _).trans (le_max_right _ _))
  have hUpper : slope q₁ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  intro θ hθ f s hs
  have hq : (θ,s) ∈ K := ⟨hθ,hs⟩
  have hEq : (fun t => radius (θ,t)) = f := (hMember θ hθ).1
  have hSmooth : ContDiffAt ℝ ∞ (fun t => radius (θ,t)) s :=
    (hAt (θ,s) hq).comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hDer := hDerivative (θ,s) hq
  rw [hEq] at hSmooth hDer
  refine ⟨hSmooth.of_le (by simp),?_⟩
  rw [hDer.deriv]
  exact ⟨hLower.trans (hMin hq),(hMax hq).trans hUpper⟩

/-- Invert the cap radius and the physical affine clock on the open ray. -/
theorem StationRankCone.capRate {u v : QuotientPoint → ℝ} {H : Amp → FaceAffineL2 (B.D θ).B}
    (C : StationRankCone D B θ u v H) {L : ℝ} (hL : 1 ≤ L)
    (hf : let f := fun x => (D.bondi θ b (b-x,x)).2
      ∀ x ∈ Icc 0 b, ContDiffAt ℝ 1 f x ∧ L⁻¹ ≤ deriv f x ∧ deriv f x ≤ L)
    (hk : ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B,
      C.P.fields.k (D.bondi θ b (b-C.X s,C.X s)) ≤ L) :
    ∀ s ∈ Ioo 0 (C.P.realize hχ C.hz).B, (L^2)⁻¹ ≤ deriv C.X s ∧ deriv C.X s ≤ L := by
  let E := C.P.realize hχ C.hz
  let f (x : ℝ) := (D.bondi θ b (b-x,x)).2
  have hRead (t : ℝ) (ht : t ∈ Ioo 0 E.B) : E.affine (f (C.X t)) = t := by
    obtain ⟨_,r,_,ha,hr⟩ := C.cap t ht
    simpa only [f,hr] using ha
  intro s hs
  obtain ⟨hx,r,hr,_,hBondi⟩ := C.cap s hs
  have hfr : f (C.X s) = r := congrArg Prod.snd hBondi
  have hr' := Ioo_subset_Icc_self hr
  obtain ⟨hSmooth,hfLower,hfUpper⟩ := hf (C.X s) (Ioo_subset_Icc_self hx)
  let k := C.P.fields.k (0,r)
  have hkLower : 1 ≤ k := (radial_clock_lower C.P hχ C.hz r hr').1
  have hkUpper : k ≤ L := by simpa only [hBondi] using hk s hs
  have hAff : HasDerivAt E.affine k (f (C.X s)) := by
    rw [hfr]
    exact (seedDiamond_integralClock C.P.open_s C.P.convex_s C.P.zero_u C.P.rim_pos
      C.P.arc C.P.fields.smooth.1 C.P.fields.k_pos).2.2.2 r (C.P.arc hr')
  have hX := (C.cone.smooth s (Ioo_subset_Icc_self hs)).differentiableAt_one.hasDerivAt
  have hF : HasDerivAt f (deriv f (C.X s)) (C.X s) := hSmooth.differentiableAt_one.hasDerivAt
  let d := k * deriv f (C.X s)
  have hId : HasDerivAt (fun t : ℝ => t) (d * deriv C.X s) s := by
    have hComp := hAff.comp s (hF.comp s hX)
    rw [← mul_assoc] at hComp
    refine hComp.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    exact (hRead t ht).symm
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hfNonneg : 0 ≤ deriv f (C.X s) := (inv_nonneg.mpr hLpos.le).trans hfLower
  have hdLower : L⁻¹ ≤ d := hfLower.trans (le_mul_of_one_le_left hfNonneg hkLower)
  have hdUpper : d ≤ L^2 := by
    rw [pow_two]
    exact mul_le_mul hkUpper hfUpper hfNonneg hLpos.le
  have hdPos : 0 < d := (inv_pos.mpr hLpos).trans_le hdLower
  have hProd := hId.unique (hasDerivAt_id' s)
  have hRate : deriv C.X s = d⁻¹ := calc
    _ = d⁻¹ * (d * deriv C.X s) := by rw [← mul_assoc,inv_mul_cancel₀ hdPos.ne',one_mul]
    _ = _ := by rw [hProd,mul_one]
  rw [hRate]
  exact ⟨inv_anti₀ hdPos hdUpper,
    by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hLpos) hdLower⟩

end QG.Scalar.Measurements.Stations
