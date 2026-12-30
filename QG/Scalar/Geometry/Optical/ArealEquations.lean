import QG.Scalar.Geometry.Optical.ArealMetric
import QG.Scalar.Geometry.Optical.ArealReduction
import QG.Scalar.Measurements.NullFaces.Charts.FaceArealRadialEinstein
import QG.Scalar.Geometry.Optical.Transport

/-! Field equations of the physical optical square, away from its axis. -/

noncomputable section
open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Geometry QG.Scalar.Geometry.Gauge
open QG.Scalar.Laboratory QG.Scalar.Measurements.Stations QG.Canonical.BH.FractionSymbol
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Optical

open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private base pole_coords stereoChart stereoChart_smooth stereoChart_pullback stereo stereo_norm
  areal_det_unit from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private physical_spatialParity from QG.Scalar.Geometry.Optical.ArealMetric
open private box_congr from QG.Scalar.Geometry.Spacetime.IsometryConnection

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {τ ε : ℝ} {F : Plane → Plane} {χ : Test} {θ : Param}

private theorem areal_box_of_pullback {g : Metric4} {f : Function4}
    {ρ : Four → Four} {O : Set Four} (hO : IsOpen O)
    {K E Φ : Plane → ℝ} {a : Plane} (hr : a.2 ≠ 0) (hk : K a ≠ 0)
    (hρ : ContDiffAt ℝ 3 ρ (facePastArealPole a.1 a.2))
    (hρO : ρ (facePastArealPole a.1 a.2) ∈ O)
    (hg : ∀ i j, ContDiffOn ℝ 1 (fun p => g p i j) O)
    (hf : ContDiffOn ℝ 2 f O) (hs : ∀ p ∈ O, (g p).IsSymm)
    (hm : pullMetric ρ g =ᶠ[𝓝 (facePastArealPole a.1 a.2)] facePastArealMetric K E)
    (hscalar : f ∘ ρ =ᶠ[𝓝 (facePastArealPole a.1 a.2)] Φ ∘ base)
    (hBox : box g f (ρ (facePastArealPole a.1 a.2)) = 0) :
    box (facePastArealMetric K E) (Φ ∘ base) (facePastArealPole a.1 a.2) = 0 := by
  let w := facePastArealPole a.1 a.2
  have hA : IsUnit (facePastArealMetric K E w).det :=
    areal_det_unit ((pole_coords a.1 a.2).1.symm ▸ hk) ((pole_coords a.1 a.2).2.1.symm ▸ hr)
  have hDet : (jacobian ρ w).det * (g (ρ w)).det * (jacobian ρ w).det ≠ 0 := by
    have h : (pullMetric ρ g w).det ≠ 0 := hm.eq_of_nhds.symm ▸ hA.ne_zero
    simpa only [pullMetric,Matrix.det_mul,Matrix.det_transpose] using h
  have hJ : IsUnit (jacobian ρ w).det := isUnit_iff_ne_zero.mpr fun h => by simp [h] at hDet
  have hG : IsUnit (g (ρ w)).det := isUnit_iff_ne_zero.mpr fun h => by simp [h] at hDet
  obtain ⟨W,hW,hρW⟩ := hρ.contDiffOn (m := 2) (by norm_num) (by norm_num)
  obtain ⟨U,hUW,hU,hw⟩ := mem_nhds_iff.mp hW
  rw [← box_congr hm hscalar,box_pullback_on hU hO hw hρO (hρW.mono hUW) hg hf (fun v hv => (hs v hv).eq) hJ hG]
  exact hBox

theorem physical_regular (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {p : Plane} (hp : chart p ∈ stationOpticalSquare ε) :
    (physical e z F).Regular p := by
  let f := physical e z F
  let P := F ∘ chart
  have hDate : (P p).1 ∈ Ioo (-τ) τ := S.date _ (S.image _ hp)
  have hSquare : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hChart : ContDiff ℝ ∞ chart := by unfold chart; fun_prop
  have hF := S.smooth.contDiffAt (hSquare.mem_nhds hp)
  have hP : ContDiffAt ℝ ∞ P p := hF.comp p hChart.contDiffAt
  have hPQ : P p ∈ Ioo (-τ) τ ×ˢ (univ : Set ℝ) := ⟨hDate,mem_univ _⟩
  have hPQn := (isOpen_Ioo.prod isOpen_univ).mem_nhds hPQ
  obtain ⟨hΨ,hL,_,hScalar,_⟩ := seedRaw_regularFields hχ hz hReg
  have hRadius : ContDiffAt ℝ ∞ f.r p :=
    (((hΨ.contDiffAt hPQn).comp p hP).pow 2).mul hP.snd
  have hφ : ContDiffAt ℝ ∞ f.φ p := (hScalar.contDiffAt hPQn).comp p hP
  have hF' (v : Plane) : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ F y v).1) (chart p) :=
    ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).fst
  have hEphys : ContDiffAt ℝ ∞ f.E p := by
    have hLphys := (hL.contDiffAt hPQn).comp p hP
    exact ((hLphys.pow 2).mul ((hF' (1,1)).comp p hChart.contDiffAt)).mul
      ((hF' (1,-1)).comp p hChart.contDiffAt)
  exact ⟨hRadius,hEphys,hφ,physical_B_pos S hp⟩

/-- The physical signed radius, metric and scalar satisfy all three
  characteristic equations on the punctured optical square. -/
theorem physical_equations (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {p : Plane} (hp : chart p ∈ stationOpticalSquare ε) (hOff : p.1 ≠ p.2) :
    (physical e z F).Equations c.gamma p := by
  let f := physical e z F
  let P := F ∘ chart
  let O := Ioo (-τ) τ ×ˢ (univ : Set Space3)
  let g := Canonical.waitMetric e [(z,0)] 0
  let φ := Canonical.waitScalar e [(z,0)] 0
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hSquare : IsOpen (stationOpticalSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have hChart : ContDiff ℝ ∞ chart := by unfold chart; fun_prop
  have hP : ContDiffAt ℝ ∞ P p := (S.smooth.contDiffAt (hSquare.mem_nhds hp)).comp p
    hChart.contDiffAt
  obtain ⟨_,_,_,_,hG,hScalarFull,_,_,_,hField⟩ := seedRaw_regularFields hχ hz hReg
  have h := physical_regular hχ hz hReg S hp
  have hRadius := h.radius
  have hφ := h.scalar
  have hEphys := h.factor
  have hAphys := h.A
  have hBphys := h.B
  have hB : 0 < f.B p := h.incoming
  have hEpos : 0 < f.E p := by
    have hJet := S.jets _ hp
    exact mul_pos (mul_pos (pow_pos (S.pos _ (S.image _ hp)).2.1 2) hJet.1) hJet.2.1
  have hRadiusNe : f.r p ≠ 0 := mul_ne_zero (pow_ne_zero _ (S.pos _ (S.image _ hp)).1.ne')
    (physical_spatialRadius_ne S hp hOff)
  obtain ⟨J,hJp,hJ,hLeft,hRight⟩ := areal_localInverse hRadius hB.ne'
  let a := f.areal p
  let A := f.A ∘ J
  let K := f.k ∘ J
  let E := K * A
  let Φ := f.φ ∘ J
  let q := P ∘ J
  let w := facePastArealPole a.1 a.2
  let ρ := stereoChart q
  have hA : ContDiffAt ℝ ∞ A a := (hJp.symm ▸ hAphys).comp a hJ
  have hKphys : ContDiffAt ℝ ∞ f.k p := hEphys.div hBphys hB.ne'
  have hK : ContDiffAt ℝ ∞ K a := (hJp.symm ▸ hKphys).comp a hJ
  have hΦ : ContDiffAt ℝ ∞ Φ a := (hJp.symm ▸ hφ).comp a hJ
  have hE : ContDiffAt ℝ ∞ E a := hK.mul hA
  have hq : ContDiffAt ℝ ∞ q a := (hJp.symm ▸ hP).comp a hJ
  have hk : K a ≠ 0 := by
    change f.k (J a) ≠ 0
    rw [hJp]
    exact (div_pos hEpos hB).ne'
  have hb : base w = a := (pole_coords a.1 a.2).1
  have hBt : Tendsto base (𝓝 w) (𝓝 a) :=
    hb ▸ (show ContinuousAt base w from ((coordinate 0).prod (coordinate 1)).continuous.continuousAt)
  have hρ : ContDiffAt ℝ 3 ρ w := stereoChart_smooth (hb.symm ▸ hq.of_le (by simp))
  have hρO : ρ w ∈ O := by
    refine ⟨?_,mem_univ _⟩
    change (P (J (base w))).1 ∈ Ioo (-τ) τ
    rw [hb,hJp]
    exact S.date _ (S.image _ hp)
  have hJt : Tendsto J (𝓝 a) (𝓝 p) := hJp ▸ hJ.continuousAt
  have hSquareNear : ∀ᶠ b in 𝓝 a, chart (J b) ∈ stationOpticalSquare ε :=
    hJt.eventually (hChart.continuous.continuousAt.eventually (hSquare.mem_nhds hp))
  have hρNear : ∀ᶠ b in 𝓝 a, (q b).2 ≠ 0 := by
    apply hq.snd.continuousAt.eventually_ne
    change (P (J a)).2 ≠ 0
    rw [hJp]
    exact physical_spatialRadius_ne S hp hOff
  have hm : pullMetric ρ g =ᶠ[𝓝 w] facePastArealMetric K E := by
    filter_upwards [hBt.eventually hSquareNear, hBt.eventually hρNear,
      hBt.eventually ((hJ.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by norm_num)),
      hBt.eventually hRight.eventuallyEq_nhds] with v hv hvr hvJ hvInv
    have hPnear : DifferentiableAt ℝ P (J (base v)) :=
      ((S.smooth.contDiffAt (hSquare.mem_nhds hv)).comp _ hChart.contDiffAt).differentiableAt (by simp)
    apply stereoChart_pullback (hPnear.comp _ (hvJ.differentiableAt (by norm_num)))
    exact physical_arealPolar hχ hz hReg S (hvJ.differentiableAt (by norm_num)) hv hvr hvInv
      (stereo v) (stereo_norm v)
  have hsf : φ ∘ ρ =ᶠ[𝓝 w] Φ ∘ base := by
    filter_upwards [hBt.eventually hSquareNear,hBt.eventually hρNear] with v hv hvr
    exact (physical_signedMetric hχ hz hReg (S.date _ (S.image _ hv)) hvr
      (stereo v) (stereo_norm v)).2
  have hG₂ : ContDiffOn ℝ 2 g O :=
    contDiffOn_metric_of_entries hO (fun i j => (hG i j).of_le (by simp))
  have hSymm (v : Four) (hv : v ∈ O) : (g v)ᵀ = g v := (hField v hv).1.eq
  have hfD : DifferentiableAt ℝ φ (ρ w) :=
    (hScalarFull.contDiffAt (hO.mem_nhds hρO)).differentiableAt (by simp)
  have hAng' := facePast_angularEinstein_of_pullback hO hRadiusNe (hK.of_le (by simp))
    (hE.of_le (by simp)) hk hρ hρO hG₂ hSymm hfD hm (hField _ hρO).2
  have hLine : Tendsto (fun s : ℝ => (a.1,s)) (𝓝 a.2) (𝓝 a) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hAng : HasDerivAt (fun s => s * A (a.1,s)) (K a) a.2 := by
    apply hAng'.congr_of_eventuallyEq
    filter_upwards [hLine.eventually (hK.continuousAt.eventually_ne hk)] with s hs
    change s * A (a.1,s) = s * (K (a.1,s) * A (a.1,s) / K (a.1,s))
    rw [mul_comm (K (a.1,s)),mul_div_cancel_right₀ _ hs]
  have hRad := faceAreal_radialEinstein_of_pullback hO hRadiusNe (hK.of_le (by simp))
    (hE.of_le (by simp)) hk (hΦ.differentiableAt (by simp)) hρ hρO hG₂ hSymm hfD hm hsf
    (hField _ hρO).2
  have hΦd : DifferentiableAt ℝ Φ (p.1,f.r p) := hΦ.differentiableAt (by simp)
  rw [(dv_hasDerivAt hΦd).deriv] at hRad
  have hBox := areal_box_of_pullback hO hRadiusNe hk hρ hρO (fun i j => (hG i j).of_le (by simp))
    (hScalarFull.of_le (by simp)) (fun v hv => (hField v hv).1) hm hsf
    (congrArg Prod.snd (hField _ hρO).2)
  have hWave := areal_wave_reduction hRadiusNe hk (hK.differentiableAt (by simp))
    (hA.differentiableAt (by simp)) (hΦ.of_le (by simp)) hAng hBox
  exact areal_to_null (hRadius.of_le (by simp)) (hEphys.of_le (by simp)) hB.ne'
    hLeft rfl rfl rfl (hΦ.of_le (by simp)) hAng hRad hWave

theorem chart_mem {p : Plane} (hp : p ∈ square ε) : chart p ∈ stationOpticalSquare ε := by
  change (p.1+p.2)/2 ∈ Ioo (-ε) ε ∧ (p.1-p.2)/2 ∈ Ioo (-ε) ε
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hp
  constructor <;> constructor <;> linarith

/-- The local Einstein development solves the regular spherical system
on the full signed square, with both signs taken on the same chart. -/
theorem physical_solution (hχ : Completion χ) (hz : Seed c χ θ z)
    (hReg : ∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)])
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F) :
    (physical e z F).Solution c.gamma ε := by
  refine ⟨fun _ hp => physical_regular hχ hz hReg S (chart_mem hp),?_,
    fun _ hp => physical_equations hχ hz hReg S (chart_mem hp)⟩
  intro p hp
  have ha := chart_mem hp
  have hFlip : chart p.swap = ((chart p).1,-(chart p).2) := by
    simp only [chart,Prod.fst_swap,Prod.snd_swap]
    congr 1 <;> ring
  have hψ := (physical_spatialParity hχ hz
    (hReg _ (S.date _ (S.image _ ha))) (F (chart p)).2).1
  change stationOpticalRadius e z F (chart p.swap) = -stationOpticalRadius e z F (chart p)
  unfold stationOpticalRadius
  rw [hFlip,S.reflect _ ha,hψ]
  ring

end QG.Scalar.Geometry.Optical
