import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingAreal
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

/-! The literal registered seed supplies the raw all-order ADM profiles. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Geometry QG.Scalar.Geometry
open QG.Canonical.BH.RegularFlow QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry.Dirichlet NativePilotAdmission PilotGrazingAmbient
open private rimSignedSeedLabel rimStrengthToAmplitude rimSignedSeedLabel_eq
  from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private symbolOperator decaySymbol decaySymbol_moment coordinates_joint_translate
  from QG.Scalar.Geometry.Flow.JointFields

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 2048

variable {κ : Constants}

private theorem seedIncoming_auxiliarySlot_smooth (B : StationaryEnergy κ)
    (y : Param × ℝ → Amp) (V : Set (Param × ℝ))
    (hBall : ∀ p ∈ V, inBall B.radius (y p))
    (hEnergy : ∀ p ∈ V, SmoothEnergy (y p))
    (hReg : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) V) (i : AuxiliarySlot) :
    ContDiffOn ℝ ∞
      (fun p : (Param × ℝ) × ℝ => auxiliarySlot (B.lift (y p.1)) i (radialPoint p.2))
      (V ×ˢ univ) := by
  apply contDiffOn_infty.mpr
  intro n
  let l := n+2
  let E (r : ℝ) := symbolOperator (modulateSymbol (decaySymbol l) (radialPoint r))
  let J (p : (Param × ℝ) × ℝ) := E p.2 (coordinates (2+l) (y p.1))
  have hE : ContDiff ℝ n E :=
    symbolOperator.contDiff.comp ((modulateSymbol_contDiff n _ (fun j hj =>
      ⟨1,zero_le_one,decaySymbol_moment l j hj⟩)).comp
        (contDiff_id.smul contDiff_const))
  have hJ : ContDiffOn ℝ n J (V ×ˢ (univ : Set ℝ)) :=
    (hE.comp contDiff_snd).contDiffOn.clm_apply
      (((hReg (2+l)).of_le (by simp)).comp contDiff_fst.contDiffOn (fun _ hp => hp.1))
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
  have hGraph := (B.graph_analytic.contDiffOn (n := n) Metric.isOpen_ball.uniqueDiffOn).comp hJ hDom
  apply (ev.contDiff.comp_contDiffOn hGraph).congr
  intro p hp
  change auxiliarySlot (B.lift (y p.1)) i (radialPoint p.2) = ev (B.w (J p))
  rw [hRead p hp,B.graph_translate (hBall p.1 hp.1) (radialPoint p.2)]
  have he (a : Auxiliary 2) : ev a = auxiliarySlot (realizeAux a) i 0 := by
    rw [auxiliarySlot_realizeAux]
    rfl
  rw [he,auxiliarySlot_realizeAux_shift,zero_add]
  rfl

variable {x : Realized κ}

def seedIncoming_signedAux (e : QG.Canonical.Background x) (χ : Test) (a : Param × ℝ × ℝ) :=
  e.lift (Canonical.segment e [(rimSignedSeedLabel χ a.1,0)] 0 a.2.1)

def seedIncoming_signedConformal (e : QG.Canonical.Background x) (χ : Test)
    (a : Param × ℝ × ℝ) : ℝ :=
  1 + (seedIncoming_signedAux e χ a).1.1 (radialPoint a.2.2)

def seedIncoming_signedPsi (e : QG.Canonical.Background x) (χ : Test)
    (a : Param × ℝ × ℝ) : ℝ := seedIncoming_signedConformal e χ a ^ ((4 : ℝ)⁻¹)

def seedIncoming_signedLapse (e : QG.Canonical.Background x) (χ : Test)
    (a : Param × ℝ × ℝ) : ℝ :=
  1 + (seedIncoming_signedAux e χ a).2.1 (radialPoint a.2.2)

def seedIncoming_signedShift (e : QG.Canonical.Background x) (χ : Test)
    (a : Param × ℝ × ℝ) : ℝ :=
  (seedIncoming_signedAux e χ a).2.2 0 (radialPoint a.2.2)

/-- On strength-labelled inputs the signed parametrization reads the
same singleton restart with the literal prescribed seed label. -/
theorem seedIncoming_signedAux_strength (e : QG.Canonical.Background x) (χ : Test)
    (p : Param) (t r : ℝ) :
    seedIncoming_signedAux e χ (rimStrengthToAmplitude κ p,t,r) =
      e.lift (Canonical.segment e [(seedLabel κ χ p,0)] 0 t) := by
  rw [seedIncoming_signedAux,rimSignedSeedLabel_eq]

/-- Jointly C∞ signed-axis profiles on one open vacuum neighbourhood for
the selected registered flow of the original compact spherical seed. -/
theorem seedIncoming_registeredProfiles (e : QG.Canonical.Background x) (G : EinsteinFlow κ)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) (χ : Test) (c : ℝ) :
    ∃ O : Set (Param × ℝ × ℝ), IsOpen O ∧ ((0,c),0,0) ∈ O ∧
      ContDiffOn ℝ ∞ (seedIncoming_signedPsi e χ) O ∧
      ContDiffOn ℝ ∞ (seedIncoming_signedLapse e χ) O ∧
      ContDiffOn ℝ ∞ (seedIncoming_signedShift e χ) O ∧
      (∀ a ∈ O, 0 < seedIncoming_signedPsi e χ a) ∧
      (∀ a ∈ O, 0 < seedIncoming_signedLapse e χ a) ∧ seedIncoming_signedShift e χ ((0,c),0,0) = 0 := by
  let u (p : Param) := energyData κ (rimSignedSeedLabel χ p)
  let p₀ : Param := (0,c)
  let q₀ : Param × ℝ × ℝ := (p₀,0,0)
  have hzero : u p₀ = 0 := by simp [u,p₀,rimSignedSeedLabel]
  obtain ⟨d,hd,_,τ,hτ,_,hReg⟩ := G.family_smooth
  obtain ⟨ρ,hρ,_,T,hT,_,_,hData,hC,_⟩ :=
    hReg (x := u) (O := univ) (p := p₀) (δ := d) isOpen_univ (mem_univ _)
      (rimSignedSeed_smoothFamily κ χ) (by rw [hzero,xNorm_zero]; exact hd.le) ⟨hd,le_rfl⟩
  have hT₀ : 0 < T := (div_pos hτ hd).trans hT
  let V := Metric.ball p₀ ρ ×ˢ Ioo (-T) T
  let y (p : Param × ℝ) := G.flow (u p.1) p.2
  have hDomain (p : Param × ℝ) (hp : p ∈ V) :
      inBall G.base.radius (y p) ∧ SmoothEnergy (y p) := by
    obtain ⟨hB,hS,_⟩ := (hData p.1 hp.1).2.2.2 p.2 (Ioo_subset_Icc_self hp.2)
    exact ⟨⟨hB.1,hB.2.trans_le (G.subset.trans G.gradient.subset)⟩,hS⟩
  let reshape (q : Param × ℝ × ℝ) := ((q.1,q.2.1),q.2.2)
  let W := reshape ⁻¹' (V ×ˢ (univ : Set ℝ))
  have hReshape : ContDiff ℝ ∞ reshape := by unfold reshape; fun_prop
  have hW : IsOpen W := ((Metric.isOpen_ball.prod isOpen_Ioo).prod isOpen_univ).preimage
    hReshape.continuous
  have h₀ : (p₀,(0 : ℝ)) ∈ V :=
    ⟨Metric.mem_ball_self hρ,⟨neg_lt_zero.mpr hT₀,hT₀⟩⟩
  have hAt : q₀ ∈ W := ⟨h₀,mem_univ _⟩
  have hAux (a : Param × ℝ × ℝ) : seedIncoming_signedAux e χ a = G.base.lift (y (a.1,a.2.1)) := by
    simp [seedIncoming_signedAux,Canonical.segment,Canonical.restart,Canonical.follow,hFlow,hLift,y,u]
  have hSlot (i : AuxiliarySlot) : ContDiffOn ℝ ∞
      (fun a : Param × ℝ × ℝ => auxiliarySlot (seedIncoming_signedAux e χ a) i (radialPoint a.2.2)) W := by
    have h := seedIncoming_auxiliarySlot_smooth G.base y V (fun p hp => (hDomain p hp).1)
      (fun p hp => (hDomain p hp).2) hC i
    exact (h.comp hReshape.contDiffOn (fun _ hp => hp)).congr (fun a _ => by rw [hAux]; rfl)
  have hConf : ContDiffOn ℝ ∞ (seedIncoming_signedConformal e χ) W :=
    contDiffOn_const.add (hSlot (false,none))
  have hLapse : ContDiffOn ℝ ∞ (seedIncoming_signedLapse e χ) W :=
    contDiffOn_const.add (hSlot (true,none))
  have hShift : ContDiffOn ℝ ∞ (seedIncoming_signedShift e χ) W := hSlot (true,some 0)
  have hInitial : y (p₀,0) =ᵐ[volume] (0 : Amp) :=
    (hData p₀ h₀.1).2.2.1.trans (EventuallyEq.of_eq hzero)
  have hEq : G.base.lift (y (p₀,0)) = 0 :=
    ((G.base.constrained _ (hDomain _ h₀).1 (hDomain _ h₀).2).2.2.2) hInitial
  have hVac : seedIncoming_signedAux e χ q₀ = 0 := (hAux q₀).trans hEq
  have hConf₀ : seedIncoming_signedConformal e χ q₀ = 1 := by
    rw [seedIncoming_signedConformal,hVac]
    exact add_zero 1
  have hLapse₀ : seedIncoming_signedLapse e χ q₀ = 1 := by
    rw [seedIncoming_signedLapse,hVac]
    exact add_zero 1
  let P := W ∩ seedIncoming_signedConformal e χ ⁻¹' Ioi (0 : ℝ)
  let O := P ∩ seedIncoming_signedLapse e χ ⁻¹' Ioi (0 : ℝ)
  have hP : IsOpen P := hConf.continuousOn.isOpen_inter_preimage hW isOpen_Ioi
  have hO : IsOpen O := (hLapse.continuousOn.mono inter_subset_left).isOpen_inter_preimage hP isOpen_Ioi
  have hOW : O ⊆ W := inter_subset_left.trans inter_subset_left
  have hOp : q₀ ∈ O := by
    refine ⟨⟨hAt,?_⟩,?_⟩
    · change 0 < seedIncoming_signedConformal e χ q₀
      rw [hConf₀]
      exact zero_lt_one
    · change 0 < seedIncoming_signedLapse e χ q₀
      rw [hLapse₀]
      exact zero_lt_one
  have hPos (a : Param × ℝ × ℝ) (ha : a ∈ O) : 0 < seedIncoming_signedConformal e χ a := ha.1.2
  refine ⟨O,hO,hOp,
    (hConf.mono hOW).rpow_const_of_ne (fun a ha => (hPos a ha).ne'),
    hLapse.mono hOW,hShift.mono hOW,fun a ha => Real.rpow_pos_of_pos ha.1.2 _,fun _ ha => ha.2,?_⟩
  rw [seedIncoming_signedShift,hVac]
  rfl

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
