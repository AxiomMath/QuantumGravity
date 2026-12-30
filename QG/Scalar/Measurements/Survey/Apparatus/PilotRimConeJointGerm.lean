import QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
import QG.Scalar.Geometry.Flow.JointFields
import QG.Scalar.Geometry.Dirichlet.TranslationLaw

/-! Joint regularity of the original spherical scalar seed cone speed. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Geometry QG.Scalar.Geometry
open QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.Dirichlet NativePilotAdmission PilotGrazingAmbient
open private radialSquared from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private symbolOperator decaySymbol decaySymbol_moment coordinates_joint_translate
  from QG.Scalar.Geometry.Flow.JointFields

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

private def rimSignedSeedLabel (χ : Test) (p : Param) : Label :=
  p.1 • momentumPulse χ + (-p.2 * p.1) • momentumPulse (radialSquared χ)

private def rimStrengthToAmplitude (κ : Constants) (p : Param) : Param :=
  (Real.sqrt (p.1 / (Real.pi * κ.G)),p.2)

private theorem rimSignedSeedLabel_eq (κ : Constants) (χ : Test) (p : Param) :
    rimSignedSeedLabel χ (rimStrengthToAmplitude κ p) = seedLabel κ χ p := rfl

/-- The literal compact scalar seed has an all-order Fourier input family
in signed scalar amplitude and shape. -/
theorem rimSignedSeed_smoothFamily (κ : Constants) (χ : Test) :
    TangentBuffer.SmoothFamily (fun p : Param => energyData κ (rimSignedSeedLabel χ p)) univ := by
  let z₀ := momentumPulse χ
  let z₁ := momentumPulse (radialSquared χ)
  let u₀ := energyData κ z₀
  let u₁ := energyData κ z₁
  have hu₀ := CarrierLabels.smoothLabels κ z₀
  have hu₁ := CarrierLabels.smoothLabels κ z₁
  refine ⟨fun p _ => CarrierLabels.smoothLabels κ (rimSignedSeedLabel χ p),fun m => ?_⟩
  apply ((contDiffOn_fst.smul contDiffOn_const).add
    ((contDiffOn_snd.neg.mul contDiffOn_fst).smul contDiffOn_const) :
    ContDiffOn ℝ ∞ (fun p : Param =>
      p.1 • coordinates m u₀ + (-p.2 * p.1) • coordinates m u₁) univ).congr
  intro p _
  have h : energyData κ (rimSignedSeedLabel χ p) = p.1 • u₀ + (-p.2 * p.1) • u₁ := by
    funext k
    simp only [rimSignedSeedLabel, energyData, toEnergy, weightedAmp, amplitude_add_label,
      amplitude_smul_label, Pi.add_apply, Pi.smul_apply, smul_add, z₀, z₁, u₀, u₁]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  rw [Function.comp_apply,h, coordinates_add (x_smul _ (hu₀ m)) (x_smul _ (hu₁ m)),
    coordinates_smul _ (hu₀ m), coordinates_smul _ (hu₁ m)]
  rfl

/-- Joint smoothness of an analytic stationary auxiliary slot on the
translated parameter and date family. Two radius derivatives use
weight six of the untruncated state. -/
theorem rimJoint_auxiliarySlot (B : StationaryEnergy κ)
    (y : Param × ℝ → Amp) (V : Set (Param × ℝ))
    (hBall : ∀ p ∈ V, inBall B.radius (y p))
    (hEnergy : ∀ p ∈ V, SmoothEnergy (y p))
    (hReg : ∀ m, ContDiffOn ℝ 2 (coordinates m ∘ y) V)
    (i : AuxiliarySlot) :
    ContDiffOn ℝ 2
      (fun p : (Param × ℝ) × ℝ => auxiliarySlot (B.lift (y p.1)) i (radialPoint p.2))
      (V ×ˢ univ) := by
  let l := 4
  let E (r : ℝ) := symbolOperator (modulateSymbol (decaySymbol l) (radialPoint r))
  let J (p : (Param × ℝ) × ℝ) := E p.2 (coordinates (2+l) (y p.1))
  have hE : ContDiff ℝ 2 E :=
    symbolOperator.contDiff.comp ((modulateSymbol_contDiff 2 _ (fun j hj =>
      ⟨1,zero_le_one,decaySymbol_moment l j (hj.trans (by decide))⟩)).comp
        (contDiff_id.smul contDiff_const))
  have hJ : ContDiffOn ℝ 2 J (V ×ˢ (univ : Set ℝ)) :=
    (hE.comp contDiff_snd).contDiffOn.clm_apply
      ((hReg (2+l)).comp contDiff_fst.contDiffOn (fun _ hp => hp.1))
  let ev := (scalarValue 0).comp (slot i)
  have hRead (p : (Param × ℝ) × ℝ) (hp : p ∈ V ×ˢ (univ : Set ℝ)) :
      J p = coordinates 2 (DS.translate (-radialPoint p.2) (y p.1)) := by
    have hx' : X (2+l) (y p.1) := hEnergy p.1 hp.1 (2+l)
    simpa only [J,E,neg_neg] using (coordinates_joint_translate 2 l hx' (-radialPoint p.2)).symm
  have hDom : MapsTo J (V ×ˢ (univ : Set ℝ)) (Metric.ball (0 : Phase) B.radius) := by
    intro p hp
    rw [hRead p hp,Metric.mem_ball,dist_zero_right]
    exact (coordinates_norm_le_xNorm (X_translate (hBall p.1 hp.1).1 _)).trans_lt
      (by rw [xNorm_translate]; exact (hBall p.1 hp.1).2)
  have hGraph := (B.graph_analytic.contDiffOn (n := 2) Metric.isOpen_ball.uniqueDiffOn).comp hJ hDom
  apply (ev.contDiff.comp_contDiffOn hGraph).congr
  intro p hp
  change auxiliarySlot (B.lift (y p.1)) i (radialPoint p.2) = ev (B.w (J p))
  rw [hRead p hp,B.graph_translate (hBall p.1 hp.1) (radialPoint p.2)]
  have he (a : Auxiliary 2) : ev a = auxiliarySlot (realizeAux a) i 0 := by
    rw [auxiliarySlot_realizeAux]
    rfl
  rw [he,auxiliarySlot_realizeAux_shift,zero_add]
  rfl



private def rimSignedFlowSlot (G : EinsteinFlow κ) (χ : Test) (i : AuxiliarySlot)
    (q : Param × Param) : ℝ :=
  let y := G.flow (energyData κ (rimSignedSeedLabel χ q.1)) q.2.1
  auxiliarySlot (G.base.lift y) i (radialPoint q.2.2)

private def rimSignedFlowSpeed (G : EinsteinFlow κ) (χ : Test) (q : Param × Param) : ℝ :=
  (1 + rimSignedFlowSlot G χ (true,none) q) /
    ((1 + rimSignedFlowSlot G χ (false,none) q) ^ ((4 : ℝ)⁻¹))^2 +
    rimSignedFlowSlot G χ (true,some 0) q

/-- The speed read in the analytic stationary graph is jointly C² in
signed scalar amplitude, shape, signed date and observation radius
at the vacuum datum. -/
theorem rimSignedFlowSpeed_contDiffAt (G : EinsteinFlow κ) (χ : Test) (b c : ℝ) :
    ContDiffAt ℝ 2 (rimSignedFlowSpeed G χ) ((0,c),(0,b)) := by
  let u (p : Param) := energyData κ (rimSignedSeedLabel χ p)
  let p₀ : Param := (0,c)
  have hzero : u p₀ = 0 := by simp [u,p₀,rimSignedSeedLabel]
  obtain ⟨d,hd,_,τ,hτ,_,hReg⟩ := G.family_smooth
  obtain ⟨ρ,hρ,_,T,hT,ε,hε,hData,hC,_⟩ :=
    hReg (x := u) (O := univ) (p := p₀) (δ := d) isOpen_univ (mem_univ _)
      (rimSignedSeed_smoothFamily κ χ) (by rw [hzero,xNorm_zero]; exact hd.le) ⟨hd,le_rfl⟩
  have hT₀ : 0 < T := (div_pos hτ hd).trans hT
  let V := Metric.ball p₀ ρ ×ˢ Ioo (-T) T
  let y (p : Param × ℝ) := G.flow (u p.1) p.2
  have hDomain (p : Param × ℝ) (hp : p ∈ V) :
      inBall G.base.radius (y p) ∧ SmoothEnergy (y p) := by
    obtain ⟨hB,hS,_⟩ := (hData p.1 hp.1).2.2.2 p.2 (Ioo_subset_Icc_self hp.2)
    exact ⟨⟨hB.1,hB.2.trans_le (G.subset.trans G.gradient.subset)⟩,hS⟩
  let reshape (q : Param × Param) := ((q.1,q.2.1),q.2.2)
  let W := reshape ⁻¹' (V ×ˢ (univ : Set ℝ))
  let q₀ : Param × Param := ((0,c),(0,b))
  have hReshape : ContDiff ℝ 2 reshape := by unfold reshape; fun_prop
  have hW : IsOpen W := ((Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_univ).preimage
    hReshape.continuous
  have h₀ : (p₀,(0 : ℝ)) ∈ V :=
    ⟨Metric.mem_ball_self hρ,⟨neg_lt_zero.mpr hT₀,hT₀⟩⟩
  have hIn : q₀ ∈ W := ⟨h₀,mem_univ _⟩
  have hSlot (i : AuxiliarySlot) : ContDiffAt ℝ 2 (rimSignedFlowSlot G χ i) q₀ := by
    have h := rimJoint_auxiliarySlot G.base y V (fun p hp => (hDomain p hp).1)
      (fun p hp => (hDomain p hp).2) (fun m => (hC m).of_le (by simp)) i
    exact (h.comp hReshape.contDiffOn (fun _ hp => hp)).contDiffAt (hW.mem_nhds hIn)
  have hInitial : y (p₀,0) =ᵐ[volume] (0 : Amp) :=
    (hData p₀ h₀.1).2.2.1.trans (EventuallyEq.of_eq hzero)
  have hEq : G.base.lift (y (p₀,0)) = 0 :=
    ((G.base.constrained _ (hDomain _ h₀).1 (hDomain _ h₀).2).2.2.2) hInitial
  have hP₀ : 1 + rimSignedFlowSlot G χ (false,none) q₀ = 1 := by
    change 1 + (G.base.lift (y (p₀,0))).1.1 (radialPoint b) = 1
    rw [hEq]
    change 1 + (0 : ℝ) = 1
    exact add_zero 1
  have hP : ContDiffAt ℝ 2 (fun q => 1 + rimSignedFlowSlot G χ (false,none) q) q₀ :=
    contDiffAt_const.add (hSlot _)
  have hPn : 1 + rimSignedFlowSlot G χ (false,none) q₀ ≠ 0 := by
    rw [hP₀]
    exact one_ne_zero
  have hΨ := hP.rpow_const_of_ne (p := (4 : ℝ)⁻¹) hPn
  have hΨ₀ : (1 + rimSignedFlowSlot G χ (false,none) q₀) ^ ((4 : ℝ)⁻¹) ≠ 0 := by
    rw [hP₀,Real.one_rpow]
    exact one_ne_zero
  exact ((contDiffAt_const.add (hSlot _)).div (hΨ.pow 2) (pow_ne_zero 2 hΨ₀)).add (hSlot _)



/-- The selected spherical charts have one joint C² open domain containing
the marked section for all sufficiently small positive strengths and
nearby shapes. No smoothness of the square-root parameter at zero is used. -/
theorem rimSpherical_seed_cone_jointGerm {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} {b c : ℝ} {z : Param → Label}
    {D : ∀ p, QG.Canonical.Null.Diamond e b (z p)}
    (G : EinsteinFlow κ) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (A : ∀ p, PilotRadialADM (D p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p))
    (hSphere : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S) :
    ∃ O : Set (Param × Param), IsOpen O ∧
      ContDiffOn ℝ 2
        (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), (p,(0,b)) ∈ O := by
  let p₀ : Param := (0,c)
  let q₀ : Param × Param := (p₀,(0,b))
  obtain ⟨η,hη,hData⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hSeed.and hSphere))
  obtain ⟨ε,hε,hSmooth⟩ := Metric.eventually_nhds_iff.mp
    ((rimSignedFlowSpeed_contDiffAt G χ b c).eventually (by simp))
  let P := Metric.ball p₀ η ∩ {p : Param | 0 < p.1}
  let reparam (q : Param × Param) : Param × Param :=
    (rimStrengthToAmplitude κ q.1,q.2)
  let O := (P ×ˢ (univ : Set Param)) ∩ reparam ⁻¹' Metric.ball q₀ ε
  have hP : IsOpen P :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)
  have hRep : ContDiffOn ℝ 2 reparam (P ×ˢ (univ : Set Param)) := by
    have hf : ContDiffOn ℝ 2 (fun q : Param × Param =>
        q.1.1 / (Real.pi * κ.G)) (P ×ˢ (univ : Set Param)) :=
      contDiffOn_fst.fst.div_const _
    have hs := hf.sqrt fun q hq =>
      (div_pos hq.1.2 (mul_pos Real.pi_pos κ.gravity)).ne'
    exact (hs.prodMk contDiffOn_fst.snd).prodMk contDiffOn_snd
  have hO : IsOpen O := hRep.continuousOn.isOpen_inter_preimage
    (hP.prod isOpen_univ) Metric.isOpen_ball
  refine ⟨O,hO,?_,?_⟩
  · have hModel : ContDiffOn ℝ 2 (rimSignedFlowSpeed G χ) (Metric.ball q₀ ε) :=
      fun q hq => (hSmooth hq).contDiffWithinAt
    apply (hModel.comp (hRep.mono inter_subset_left) (fun _ h => h.2)).congr
    intro q hq
    obtain ⟨hz,S,hA⟩ := hData hq.1.1.1 hq.1.1.2
    have hLabel : z q.1 = rimSignedSeedLabel χ (rimStrengthToAmplitude κ q.1) :=
      (eq_seedLabel hz).trans (rimSignedSeedLabel_eq κ χ q.1).symm
    have hSegment : Canonical.segment e [(z q.1,0)] 0 q.2.1 =
        G.flow (energyData κ (rimSignedSeedLabel χ (rimStrengthToAmplitude κ q.1))) q.2.1 := by
      simp [Canonical.segment,Canonical.restart,Canonical.follow,hFlow,hLabel]
    rw [hA]
    change (_ / _^2 + _) = _
    have hAux (i : AuxiliarySlot) :
        auxiliarySlot (e.lift (Canonical.segment e [(z q.1,0)] 0 q.2.1)) i (radialPoint q.2.2) =
        rimSignedFlowSlot G χ i (reparam q) := by
      rw [hSegment,hLift]
      rfl
    change
      (1 + auxiliarySlot (e.lift (Canonical.segment e [(z q.1,0)] 0 q.2.1)) (true,none)
        (radialPoint q.2.2)) /
      ((1 + auxiliarySlot (e.lift (Canonical.segment e [(z q.1,0)] 0 q.2.1)) (false,none)
        (radialPoint q.2.2)) ^ ((4 : ℝ)⁻¹))^2 +
      auxiliarySlot (e.lift (Canonical.segment e [(z q.1,0)] 0 q.2.1)) (true,some 0)
        (radialPoint q.2.2) = rimSignedFlowSpeed G χ (reparam q)
    rw [hAux,hAux,hAux]
    rfl
  · have hCont : Continuous (fun p : Param => reparam (p,(0,b))) :=
      ((Real.continuous_sqrt.comp (continuous_fst.div_const _)).prodMk continuous_snd).prodMk
        continuous_const
    have hVal : reparam (p₀,(0,b)) = q₀ := by
      simp [reparam,rimStrengthToAmplitude,p₀,q₀]
    have hSigned : ∀ᶠ p in 𝓝 p₀, reparam (p,(0,b)) ∈ Metric.ball q₀ ε :=
      hCont.continuousAt.eventually (hVal.symm ▸ Metric.ball_mem_nhds q₀ hε)
    have hNear : ∀ᶠ p in 𝓝 p₀, p ∈ Metric.ball p₀ η := Metric.ball_mem_nhds p₀ hη
    filter_upwards [hSigned.filter_mono nhdsWithin_le_nhds,
      hNear.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with p hs hp hpos
    exact ⟨⟨⟨hp,hpos⟩,mem_univ _⟩,hs⟩


end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
