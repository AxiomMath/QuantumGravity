import QG.Scalar.Measurements.Stations.Optics.StationOpticalSlice
import QG.Scalar.Measurements.NullFaces.Charts.SeedDiamondCausal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Radial causal paths from optical coordinates to the original seed tips. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Fields
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private radialADM_pair from QG.Scalar.Measurements.Survey.Apparatus.PilotBondiFace
open private seedUpper_metricScale from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem launchDomain_arc {g : Metric4} {I : Set ℝ} {l : ℝ} (hl : 0 ≤ l)
    {γ : ℝ → Four} (hγ : ∀ t ∈ Icc 0 l, ContDiffAt ℝ 1 γ t)
    (hDate : ∀ t ∈ Icc 0 l, (γ t).1 ∈ I)
    (hCausal : ∀ t ∈ Ico 0 l, 0 ≤ (deriv γ t).1 ∧
      metricPair (g (γ t)) (deriv γ t) (deriv γ t) ≤ 0) :
    Reaches g I (γ 0) (γ l) := by
  let s (u : ℝ) := l * Real.smoothTransition u
  have hs (u : ℝ) : s u ∈ Icc 0 l :=
    ⟨mul_nonneg hl (Real.smoothTransition.nonneg u),
      mul_one l ▸ mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u) hl⟩
  have hSmooth : ContDiff ℝ 1 s := contDiff_const.mul Real.smoothTransition.contDiff
  have hMono : Monotone s := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone h) hl
  apply Relation.ReflTransGen.single
  refine ⟨γ ∘ s,by simp [s,Real.smoothTransition.zero],by simp [s,Real.smoothTransition.one],
    contDiff_iff_contDiffAt.mpr (fun u => (hγ _ (hs u)).comp u hSmooth.contDiffAt),?_⟩
  intro u _
  have hDeriv : deriv (γ ∘ s) u = deriv s u • deriv γ (s u) :=
    ((((hγ _ (hs u)).differentiableAt one_ne_zero).hasDerivAt).scomp u
      (hSmooth.differentiable one_ne_zero u).hasDerivAt).deriv
  refine ⟨hDate _ (hs u),?_⟩
  rw [hDeriv]
  rcases (hs u).2.eq_or_lt with hEnd | hBefore
  · have hMax : IsLocalMax s u := Eventually.of_forall fun v => hEnd ▸ (hs v).2
    rw [hMax.deriv_eq_zero,zero_smul,← zero_smul ℝ ((1,0) : Four),seedUpper_metricScale]
    simp
  · obtain ⟨hFuture,hMetric⟩ := hCausal _ ⟨(hs u).1,hBefore⟩
    have hSpeed := hMono.deriv_nonneg (x := u)
    refine ⟨mul_nonneg hSpeed hFuture,?_⟩
    rw [Function.comp_apply,seedUpper_metricScale]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hSpeed hSpeed) hMetric

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ ε b : ℝ} {F : QuotientPoint → QuotientPoint}
  {χ : Test} {θ : Param}

/-- With the optical tip identified, incoming radial paths and the central
axis give both reachability tests throughout the positive optical triangle. -/
theorem StationOpticalSlice.launchReaches
    (A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    (hχ : Completion χ) (hz : Seed c χ θ z)
    (P : SeedDiamondRawInputs e z τ b) (hb : b < ε) (hTip : F (b,0) = (P.future,0)) :
    ∀ p : QuotientPoint, 0 ≤ p.1 → 0 < p.2 → p.1+p.2 ≤ b →
      ∀ n : Space3, ‖n‖ = 1 →
      let g := Canonical.waitMetric e [(z,0)] 0
      let I := Ioo (-τ) τ
      Reaches g I (-P.future,0) (radialMap F p n) ∧
        Reaches g I (radialMap F p n) (P.future,0) := by
  let g := Canonical.waitMetric e [(z,0)] 0
  let I := Ioo (-τ) τ
  let ψ := singletonPsi e z
  let α := singletonLapse e z
  let β := singletonShift e z
  let v := seedUpper_speed ψ α β
  have hOpen : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hSquare (q : QuotientPoint) (hq₁ : q.1 ∈ Icc 0 b) (hq₂ : q.2 ∈ Icc 0 b) :
      q ∈ stationOpticalSquare ε :=
    ⟨⟨(neg_lt_zero.mpr A.width).trans_le hq₁.1,hq₁.2.trans_lt hb⟩,
      ⟨(neg_lt_zero.mpr A.width).trans_le hq₂.1,hq₂.2.trans_lt hb⟩⟩
  have hAxis {s : ℝ} (hs : s ∈ Icc 0 b) : (F (s,0)).2 = 0 := by
    have h := congrArg Prod.snd (A.reflect (s,0) (hSquare (s,0) hs ⟨le_rfl,P.radius_pos.le⟩))
    change (F (s,-(0 : ℝ))).2 = -(F (s,0)).2 at h
    rw [neg_zero] at h
    linarith
  have hDate (q : QuotientPoint) (hq : q ∈ stationOpticalSquare ε) : (F q).1 ∈ I :=
    A.date _ (A.image q hq)
  obtain ⟨_,_,_,_,_,_,hPositive,hMetric,_,_⟩ := seedRaw_regularFields hχ hz P.regular
  have incoming (s r l : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hl : l ∈ Icc 0 r)
      (hTotal : s+r ≤ b) (n : Space3) (hn : ‖n‖ = 1) :
      Reaches g I (radialMap F (s,r) n) (radialMap F (s+l,r-l) n) := by
    let q (t : ℝ) : QuotientPoint := (s+t,r-t)
    let γ (t : ℝ) : Four := radialMap F (q t) n
    have hIn (t : ℝ) (ht : t ∈ Icc 0 l) : q t ∈ stationOpticalSquare ε :=
      hSquare (q t) ⟨by dsimp [q]; linarith [ht.1],by dsimp [q]; linarith [ht.2,hl.2]⟩
        ⟨by dsimp [q]; linarith [ht.2,hl.2],by dsimp [q]; linarith [ht.1]⟩
    have hq : ContDiff ℝ 1 q :=
      (contDiff_const.add contDiff_id).prodMk (contDiff_const.sub contDiff_id)
    have hγ (t : ℝ) (ht : t ∈ Icc 0 l) : ContDiffAt ℝ 1 γ t := by
      have hF := ((A.smooth.contDiffAt (hOpen.mem_nhds (hIn t ht))).of_le (by simp :
        (1 : ℕ∞ω) ≤ ∞)).comp t hq.contDiffAt
      exact hF.fst.prodMk (hF.snd.smul contDiffAt_const)
    have hEndpoints : γ 0 = radialMap F (s,r) n := by simp [γ,q]
    rw [← hEndpoints]
    change Reaches g I (γ 0) (γ l)
    apply launchDomain_arc hl.1 hγ (fun t ht => hDate (q t) (hIn t ht))
    intro t ht
    have ht' : t ∈ Icc 0 l := ⟨ht.1,ht.2.le⟩
    let a := F (q t)
    let B := fderiv ℝ F (q t) (1,-1)
    have hqD : HasDerivAt q (1,-1) t := by
      simpa only [q,Pi.add_apply,Pi.sub_apply,zero_add,zero_sub] using
        (((hasDerivAt_const t s).add (hasDerivAt_id' t)).prodMk
          ((hasDerivAt_const t r).sub (hasDerivAt_id' t)))
    have hF := (A.smooth.contDiffAt (hOpen.mem_nhds (hIn t ht'))).differentiableAt (by simp)
    have hD : HasDerivAt (F ∘ q) B t := hF.hasFDerivAt.comp_hasDerivAt t hqD
    have h₁ : HasDerivAt (fun u => (F (q u)).1) B.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hD
    have h₂ : HasDerivAt (fun u => (F (q u)).2) B.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hD
    have hγD : deriv γ t = (B.1,B.2 • n) := (h₁.prodMk (h₂.smul_const n)).deriv
    have hJet := A.jets (q t) (hIn t ht')
    have ha : a ∈ I ×ˢ (univ : Set ℝ) := ⟨hDate _ (hIn t ht'),mem_univ _⟩
    have haRad : 0 < a.2 := A.radius (q t) (hIn t ht') (by dsimp [q]; linarith [ht.2,hl.2])
    refine ⟨hγD ▸ hJet.2.1.le,?_⟩
    have hG : g (a.1,a.2 • n) = NativePilotAdmission.pilotRadialADM (ψ a) (α a) (β a) n :=
      (hMetric a ha haRad n hn).1
    rw [show γ t = (a.1,a.2 • n) from rfl,hγD,hG,
      radialADM_pair _ _ _ hn,show B.2 = -v a * B.1 from hJet.2.2.2]
    change -(α a)^2 * B.1^2 + ψ a^4 * (- (α a / ψ a^2 + β a) * B.1 + β a * B.1)^2 ≤ 0
    have hψ : ψ a ≠ 0 := (hPositive a ha).1.ne'
    have hSq : ψ a^4 * (-(α a / ψ a^2 + β a) * B.1 + β a * B.1)^2 = α a^2 * B.1^2 := by
      field_simp [hψ]
      ring
    rw [hSq]
    linarith
  have central (s : ℝ) (hs : s ∈ Icc 0 b) : Reaches g I ((F (s,0)).1,0) (P.future,0) := by
    let q (t : ℝ) : QuotientPoint := (s+t,0)
    let γ (t : ℝ) : Four := ((F (q t)).1,0)
    have hIn (t : ℝ) (ht : t ∈ Icc 0 (b-s)) : q t ∈ stationOpticalSquare ε :=
      hSquare (q t) ⟨by dsimp [q]; linarith [hs.1,ht.1],by dsimp [q]; linarith [ht.2]⟩
        ⟨le_rfl,P.radius_pos.le⟩
    have hq : ContDiff ℝ 1 q := (contDiff_const.add contDiff_id).prodMk contDiff_const
    have hγ (t : ℝ) (ht : t ∈ Icc 0 (b-s)) : ContDiffAt ℝ 1 γ t :=
      ((((A.smooth.contDiffAt (hOpen.mem_nhds (hIn t ht))).of_le (by simp :
        (1 : ℕ∞ω) ≤ ∞)).comp t hq.contDiffAt).fst).prodMk contDiffAt_const
    have hbEnd : s + (b-s) = b := by ring
    have hStart : γ 0 = ((F (s,0)).1,0) := by simp [γ,q]
    have hEnd : γ (b-s) = (P.future,0) := by simp [γ,q,hbEnd,hTip]
    rw [← hStart,← hEnd]
    apply launchDomain_arc (sub_nonneg.mpr hs.2) hγ (fun t ht => hDate (q t) (hIn t ht))
    intro t ht
    have ht' : t ∈ Icc 0 (b-s) := ⟨ht.1,ht.2.le⟩
    let T := (fderiv ℝ F (q t) (1,0)).1
    have hqD : HasDerivAt q (1,0) t := by
      simpa only [q,Pi.add_apply,zero_add] using
        (((hasDerivAt_const t s).add (hasDerivAt_id' t)).prodMk (hasDerivAt_const t (0 : ℝ)))
    have hF := (A.smooth.contDiffAt (hOpen.mem_nhds (hIn t ht'))).differentiableAt (by simp)
    have hD := hF.hasFDerivAt.comp_hasDerivAt t hqD
    have h₁ : HasDerivAt (fun u => (F (q u)).1) T t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hD
    have hγD : deriv γ t = T • ((1,0) : Four) := by
      simpa using (h₁.prodMk (hasDerivAt_const t (0 : Space3))).deriv
    have hJet := A.jets (q t) (hIn t ht')
    have hDir : ((1,0) : QuotientPoint) = (2:ℝ)⁻¹ • (((1,1) : QuotientPoint)+(1,-1)) := by
      apply Prod.ext <;> norm_num
    have hT : 0 ≤ T := by
      dsimp [T]
      rw [hDir,map_smul,map_add]
      exact mul_nonneg (by norm_num) (add_nonneg hJet.1.le hJet.2.1.le)
    refine ⟨hγD ▸ mul_nonneg hT zero_le_one,?_⟩
    rw [hγD,seedUpper_metricScale]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hT hT) (P.centre _ (hDate _ (hIn t ht'))).le
  have toTip (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hTotal : s+r ≤ b)
      (n : Space3) (hn : ‖n‖ = 1) : Reaches g I (radialMap F (s,r) n) (P.future,0) := by
    have hSum : s+r ∈ Icc 0 b := ⟨add_nonneg hs hr,hTotal⟩
    have hArc := incoming s r r hs hr ⟨hr,le_rfl⟩ hTotal n hn
    rw [sub_self,show radialMap F (s+r,0) n = ((F (s+r,0)).1,0) by
      simp [radialMap,hAxis hSum]] at hArc
    exact hArc.trans (central (s+r) hSum)
  intro p hs hr hTotal n hn
  have hSum : p.1+p.2 ∈ Icc 0 b := ⟨add_nonneg hs hr.le,hTotal⟩
  have hEquator := A.equator (p.1+p.2) ⟨(neg_lt_zero.mpr A.width).trans_le hSum.1,hSum.2.trans_lt hb⟩
  have hReach := toTip 0 (p.1+p.2) le_rfl hSum.1 (by simpa only [zero_add] using hTotal) n hn
  have hSymm (t : ℝ) (ht : t ∈ I) : -t ∈ I :=
    ⟨neg_lt_neg ht.2,by simpa only [neg_neg] using neg_lt_neg ht.1⟩
  have hReflect (a : Four) (ha : a.1 ∈ I) (u : Four) :
      metricPair (g (reflectADML a)) (-reflectADML u) (-reflectADML u) = metricPair (g a) u u :=
    seedArrival_waitMetric_reflection hz (P.regular _ ha) a.2 u
  have hPast : Reaches g I (-P.future,0) (radialMap F (0,p.1+p.2) n) := by
    have hBack := seedArrival_reaches_reflection hSymm hReflect hReach
    simpa only [reflectADML_apply,radialMap,hEquator,neg_zero] using hBack
  have hIn := incoming 0 (p.1+p.2) p.1 le_rfl hSum.1 ⟨hs,by linarith⟩
    (by simpa only [zero_add] using hTotal) n hn
  have hPoint : (0+p.1,p.1+p.2-p.1) = p := Prod.ext (by simp) (by dsimp; ring)
  rw [hPoint] at hIn
  exact ⟨hPast.trans hIn,toTip p.1 p.2 hs hr.le hTotal n hn⟩

end QG.Scalar.Measurements.Stations
