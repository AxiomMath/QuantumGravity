import QG.Scalar.Fields.Flight.Time.FlightFrameTimeSignedSeed
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEuler
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRayFlow
import QG.Scalar.Fields.Flight.Corrections.FlightFrameConeGerm
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSeparableJet

/-! Launch at any sufficiently early date, including the regular
centre. Use the signed amplitude coordinate near the vacuum and then
return to the actual strength coordinate of the optical pair. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff Matrix InnerProductSpace SchwartzMap

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Measurements.Stations
open Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

local notation "Time" => Param × ℝ
local notation "Phase" => Space3 × Space3
local notation "Width" => Matrix Axis Axis ℂ

open private rimSignedSeedLabel rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

variable {c : Constants}

def FlightFrameTimeRays (F : EinsteinFlow c) (χ : Test) (θ : Param) (T R : ℝ) : Prop :=
  ∀ s : ℝ, |s| ≤ T → ∀ y p : Space3, ‖y‖ ≤ 1 → 3/4 ≤ ‖p‖ → ‖p‖ ≤ 1 →
    ∃ (Y P v w : ℝ → Space3) (A B C Z : ℝ → Width),
      Y 0 = y ∧ P 0 = p ∧ Z 0 = Complex.I • 1 ∧
      (∀ i j, ContinuousOn (fun t => B t i j) (Icc (-T) T) ∧
        ContinuousOn (fun t => C t i j) (Icc (-T) T)) ∧
      ∀ t ∈ Icc (-T) T, 1/2 ≤ ‖P t‖ ∧ ‖P t‖ ≤ 2 ∧
        HasDerivAt Y (v t) t ∧ HasDerivAt P (w t) t ∧
        PilotGrazingHamiltonJets
          (flightFrameWindowAt (flightFrameFrequency F χ (θ,s+t)) (Y t,P t))
          (P t) (v t) (w t) (A t) (B t) (C t) ∧
        (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t ∧
        (∀ i j, ‖B t i j‖ ≤ R ∧ ‖C t i j‖ ≤ R ∧ ‖Z t i j‖ ≤ R) ∧
        (∀ i j, HasDerivAt (fun b => Z b i j)
          (grazingGaussianRate (A t) (B t) (C t) (Z t) i j) t) ∧
        ∀ X : Space3, (1/2:ℝ)*‖X‖^2 ≤ grazingGaussianImag (Z t) X

theorem flight_frame_time_rays (F : EinsteinFlow c) (χ : Test) {τ : ℝ} (hτ : 0 < τ) :
    ∃ T ∈ Ioo (0:ℝ) τ, ∃ R ≥ (1:ℝ), ∀ θ, ‖rimStrengthToAmplitude c θ‖ ≤ T →
      FlightFrameTimeRays F χ θ T R := by
  obtain ⟨I,hI,h₀,hF,hpos⟩ := flight_frame_time_signed_seed F χ
  let y (q : Time) := F.flow (energyData c (rimSignedSeedLabel χ q.1)) q.2
  let H (q : Time) z := baseDensityValues c (y q) (F.base.lift (y q)) z
  let g : Param → Metric4 := fun θ q =>
    let h := H (θ,q.1) q.2
    assemble (1:Mat3) ((1+h.lapseCorrection)/(flightFrameRoot h)^2) h.shift
  have he (θ s) (h : (θ,s) ∈ I) (x p : Space3) :
      (ScalarModel.Stations.coneFrequency (g θ) s x p : ℂ) = flightFrameCone (H (θ,s) x) p :=
    flight_frame_time_metric _ (hpos _ h _) rfl p
  let U : Set PilotRayState := {a | (a.1,a.2.1) ∈ I ∧ ‖a.2.2.2‖ ∈ Ioo (1/2:ℝ) 2}
  have hU : IsOpen U :=
    (hI.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd.snd.norm)
  have hC : ContDiffOn ℝ ∞ (fun a : PilotRayState =>
      ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2) U := by
    let f := fun a : PilotRayState => ((a.1,a.2.1),a.2.2)
    have hf : ContDiff ℝ ∞ f :=
      (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
    have hM : MapsTo f U (I ×ˢ univ ×ˢ {0}ᶜ) :=
      fun a ha => ⟨ha.1,mem_univ _,norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/2).trans ha.2.1)⟩
    refine (Complex.reCLM.contDiff.comp_contDiffOn
      (hF.sep.smooth.1.comp hf.contDiffOn hM)).congr ?_
    intro a ha
    exact (congrArg Complex.re (he _ _ ha.1 a.2.2.1 a.2.2.2))
  have hEuler (a) (ha : a ∈ U) :
      ScalarModel.Stations.coneFrequency (g a.1) a.2.1 a.2.2.1 a.2.2.2 =
        ⟪a.2.2.2,(pilotConeVector (g a.1) a.2.1 a.2.2.1 a.2.2.2).1⟫_ℝ := by
    have hd := (hC.contDiffAt (hU.mem_nhds ha)).differentiableAt (by simp)
    apply flight_frame_time_euler
    have hcomp : DifferentiableAt ℝ
        (fun p : Space3 => (a.1,a.2.1,a.2.2.1,p)) a.2.2.2 := by fun_prop
    exact hd.comp a.2.2.2 hcomp
  obtain ⟨d,hd,hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hI.mem_nhds h₀)
  let K : Set PilotRayState :=
    closedBall (0:Param) d ×ˢ Icc (-d) d ×ˢ closedBall (0:Space3) 1 ×ˢ
      (closedBall (0:Space3) 1 ∩ {p : Space3 | 3/4 ≤ ‖p‖})
  have hK : IsCompact K :=
    (isCompact_closedBall ..).prod (isCompact_Icc.prod ((isCompact_closedBall ..).prod
      ((isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm))))
  have hKU : K ⊆ U := by
    rintro ⟨θ,s,x,p⟩ ⟨hθ,hs,_,hp,hp'⟩
    refine ⟨hBall ?_,?_⟩
    · rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs]
      exact max_le (mem_closedBall_zero_iff.mp hθ) (abs_le.mpr hs)
    · exact ⟨(by norm_num : (1:ℝ)/2 < 3/4).trans_le hp',
        (mem_closedBall_zero_iff.mp hp).trans_lt (by norm_num)⟩
  obtain ⟨δ,hδ,R,hR,ray⟩ := flight_frame_time_ray_flow (g := g) hK hU hKU hC hEuler
  let T := min (min d δ) (τ/2)
  have hT : T ∈ Ioo 0 τ :=
    ⟨lt_min (lt_min hd hδ) (half_pos hτ),(min_le_right ..).trans_lt (half_lt_self hτ)⟩
  have hTd : T ≤ d := (min_le_left ..).trans (min_le_left ..)
  have hTδ : Icc (-T) T ⊆ Icc (-δ) δ := by
    have h : T ≤ δ := (min_le_left ..).trans (min_le_right ..)
    exact Icc_subset_Icc (neg_le_neg h) h
  refine ⟨T,hT,R,hR,?_⟩
  intro θ hθ s hs x p hx hp hp'
  let α := rimStrengthToAmplitude c θ
  have hStart : (α,s,x,p) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr (hθ.trans hTd),abs_le.mp (hs.trans hTd),
      mem_closedBall_zero_iff.mpr hx,mem_closedBall_zero_iff.mpr hp',hp⟩
  obtain ⟨Y,P,v,w,A,B,C,Z,hY,hP,hZ,hBC,flow⟩ := ray _ _ _ _ hStart
  refine ⟨Y,P,v,w,A,B,C,Z,hY,hP,hZ,fun i j =>
    ⟨(hBC i j).1.mono hTδ,(hBC i j).2.mono hTδ⟩,?_⟩
  intro t ht
  obtain ⟨⟨hi,hk,hk'⟩,hy,hp,hsym,hZsym,hBound,hRate,hImag,jets⟩ := flow t (hTδ ht)
  refine ⟨hk.le,hk'.le,hy,hp,jets _ ?_,hsym,hZsym,hBound,hRate,hImag⟩
  have hBand : ∀ᶠ u : Phase in 𝓝 0, ‖u.2‖ < 1/4 :=
    continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hBand] with u hu
  rw [flightFrameWindowAt,flight_frame_window.2.2.2.2.2 (P t) hk.le hk'.le u.2 hu.le,one_mul]
  exact (he α (s+t) hi (Y t+u.1) (P t+u.2)).symm

end QG.Scalar.Fields
