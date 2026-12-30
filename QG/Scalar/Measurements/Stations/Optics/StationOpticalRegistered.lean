import QG.Scalar.Measurements.Stations.Optics.StationOpticalCoordinates
import QG.Scalar.Measurements.NullFaces.Charts.SeedRegisteredRawInputs

/-! One physical optical chart on the positive strengths of the registered seed. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Geometry (EinsteinFlow)
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private singletonPsi singletonConformal singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {τ ε : ℝ}

/-- Joint smoothness on positive strengths is simultaneous with the
uniform choice of the coordinate square at signed amplitude zero. -/
structure StationOpticalDomain (e : Canonical.Background x) (χ : Test) (τ ε : ℝ)
    (O : Set Param) (F : Param × QuotientPoint → QuotientPoint) : Prop where
  width : 0 < ε
  opened : IsOpen O
  smooth : ContDiffOn ℝ ∞ F (O ×ˢ stationOpticalSquare ε)
  conformal : ContDiffOn ℝ ∞ (fun p => singletonPsi e (seedLabel c χ p.1) (F p))
    (O ×ˢ stationOpticalSquare ε)
  lapse : ContDiffOn ℝ ∞ (fun p => singletonLapse e (seedLabel c χ p.1) (F p))
    (O ×ˢ stationOpticalSquare ε)
  slice : ∀ θ ∈ O, let z := seedLabel c χ θ
    Nonempty (StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z))
      (fun p => F (θ,p)))

/-- The registered optical domain retains the joint inverse, clock and areal radius. -/
theorem stationOpticalJointRegistered (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (χ : Test) (a : ℝ) (hτ : 0 < τ) :
    ∃ (ε : ℝ) (O : Set Param) (F : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O F ∧ O ∈ 𝓝[{p : Param | 0 < p.1}] (0,a) ∧
      ∃ (J : Param × QuotientPoint → QuotientPoint) (K : Param × ℝ → ℝ)
        (R : Param × QuotientPoint → ℝ) (V : Set (Param × QuotientPoint)),
        IsOpen V ∧ ((0,a),0,0) ∈ V ∧ ContDiffOn ℝ ∞ J V ∧ J ((0,a),0,0) = (0,0) ∧
        ContDiffAt ℝ ∞ K ((0,a),0) ∧ K ((0,a),0) = 0 ∧
        ContDiffAt ℝ ∞ R ((0,a),0,0) ∧ R ((0,a),0,0) = 0 ∧
        ∀ θ ∈ O, let z := seedLabel c χ θ
          let y := rimStrengthToAmplitude c θ
          ∃ A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
            (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z))
            (fun p => F (θ,p)),
            A.K = (fun s => K (y,s)) ∧ (∀ b p, A.raw b p = J (y,p.1+K (y,b),p.2)) ∧
              ∀ p, singletonPsi e z (F (θ,p))^2*(F (θ,p)).2 = R (y,p) := by
  let ψ := seedIncoming_signedPsi e χ
  let α := seedIncoming_signedLapse e χ
  let β := seedIncoming_signedShift e χ
  let v := fun p => α p / ψ p ^ 2 + β p
  obtain ⟨W,hv,h₀,hψ,hα,hβ,hP,hA,hZ⟩ := seedIncoming_registeredProfiles e G hFlow hLift χ a
  have hV : ContDiffOn ℝ ∞ v W :=
    (hα.div (hψ.pow 2) (fun p hp => pow_ne_zero _ (hP p hp).ne')).add hβ
  have hSpeed : 0 < v ((0,a),0,0) := by
    unfold v β
    rw [hZ,add_zero]
    exact div_pos (hA _ h₀) (pow_pos (hP _ h₀) _)
  obtain ⟨ε,hε,f,hf,hψf,hαf,J,K,V,hOpen,hMem,hSmooth,hOrigin,hK,hK₀,hSlice⟩ :=
    stationOpticalJointCoordinates hτ hv h₀ hψ hα hV (hP _ h₀) (hA _ h₀) hSpeed
  let Y := rimStrengthToAmplitude c
  let O := {p : Param | 0 < p.1} ∩ Y ⁻¹' ball ((0,a) : Param) ε
  let reparam := fun p : Param × QuotientPoint => (Y p.1,p.2)
  let F := f ∘ reparam
  let R (p : Param × QuotientPoint) := ψ (p.1,f p)^2 * (f p).2
  have hball : (0,a) ∈ ball ((0,a) : Param) ε := mem_ball_self hε
  have hzero : (0:ℝ) ∈ stationOpticalInterval ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have hU : ball ((0,a) : Param) ε ×ˢ stationOpticalSquare ε ∈
      𝓝 (((0,a) : Param),((0,0) : QuotientPoint)) :=
    (isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨hball,hzero,hzero⟩
  have hR : ContDiffAt ℝ ∞ R ((0,a),0,0) :=
    ((hψf.contDiffAt hU).pow 2).mul (hf.contDiffAt hU).snd
  have hf₀ : f ((0,a),0,0) = (0,0) := (hSlice (0,a) hball).choose.equator 0 hzero
  have hR₀ : R ((0,a),0,0) = 0 := by simp [R,hf₀]
  have hY : Continuous Y := by unfold Y rimStrengthToAmplitude; fun_prop
  have hY₀ : Y (0,a) = (0,a) := by simp [Y,rimStrengthToAmplitude]
  have ho : IsOpen O := (isOpen_Ioi.preimage continuous_fst).inter (isOpen_ball.preimage hY)
  have hM : O ∈ 𝓝[{p : Param | 0 < p.1}] (0,a) := by
    have hm : Y ⁻¹' ball ((0,a) : Param) ε ∈ 𝓝 ((0,a) : Param) :=
      hY.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hY₀]; exact mem_ball_self hε))
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hm)
  have hYO : ContDiffOn ℝ ∞ Y O := by
    have hp (p : Param) (h : p ∈ O) : 0 < p.1 / (Real.pi*c.G) :=
      div_pos h.1 (mul_pos Real.pi_pos c.gravity)
    exact ((contDiffOn_fst.div_const _).sqrt (fun p h => (hp p h).ne')).prodMk contDiffOn_snd
  have hReparam : ContDiffOn ℝ ∞ reparam (O ×ˢ stationOpticalSquare ε) :=
    (hYO.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_snd
  have hIn : MapsTo reparam (O ×ˢ stationOpticalSquare ε) (ball ((0,a) : Param) ε ×ˢ stationOpticalSquare ε) :=
    fun _ h => ⟨h.1.2,h.2⟩
  have hPsi (θ : Param) (p : QuotientPoint) :
      ψ (Y θ,p) = singletonPsi e (seedLabel c χ θ) p := by
    rcases p with ⟨t,r⟩
    unfold ψ Y seedIncoming_signedPsi seedIncoming_signedConformal singletonPsi singletonConformal
    rw [seedIncoming_signedAux_strength]
  have hAlpha (θ : Param) (p : QuotientPoint) :
      α (Y θ,p) = singletonLapse e (seedLabel c χ θ) p := by
    rcases p with ⟨t,r⟩
    unfold α Y seedIncoming_signedLapse singletonLapse
    rw [seedIncoming_signedAux_strength]
  have hBeta (θ : Param) (p : QuotientPoint) :
      β (Y θ,p) = singletonShift e (seedLabel c χ θ) p := by
    rcases p with ⟨t,r⟩
    unfold β Y seedIncoming_signedShift singletonShift
    rw [seedIncoming_signedAux_strength]
  have hRegistered (θ : Param) (hθ : θ ∈ O) :
      let z := seedLabel c χ θ
      ∃ A : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
        (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z))
        (fun p => F (θ,p)),
        A.K = (fun s => K (Y θ,s)) ∧ ∀ b p, A.raw b p = J (Y θ,p.1+K (Y θ,b),p.2) := by
    have h := hSlice (Y θ) hθ.2
    change (∃ A : StationOpticalSlice τ ε (fun p => ψ (Y θ,p)) (fun p => α (Y θ,p))
      (fun p => α (Y θ,p) / ψ (Y θ,p)^2 + β (Y θ,p)) (fun p => F (θ,p)),
      A.K = (fun s => K (Y θ,s)) ∧ ∀ b p, A.raw b p = J (Y θ,p.1+K (Y θ,b),p.2)) at h
    let z := seedLabel c χ θ
    have hPsiFn : (fun p => ψ (Y θ,p)) = singletonPsi e z := funext (hPsi θ)
    have hAlphaFn : (fun p => α (Y θ,p)) = singletonLapse e z := funext (hAlpha θ)
    have hSpeedFn : (fun p => α (Y θ,p) / ψ (Y θ,p)^2 + β (Y θ,p)) =
        seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z) := by
      funext p
      change α (Y θ,p) / ψ (Y θ,p)^2 + β (Y θ,p) =
        singletonLapse e z p / singletonPsi e z p^2 + singletonShift e z p
      rw [hPsi,hAlpha,hBeta]
    rw [hPsiFn,hAlphaFn,hSpeedFn] at h
    exact h
  have hDomain : StationOpticalDomain e χ τ ε O F := by
    refine ⟨hε,ho,hf.comp hReparam hIn,?_,?_,?_⟩
    · exact (hψf.comp hReparam hIn).congr (fun p _ => (hPsi p.1 (F p)).symm)
    · exact (hαf.comp hReparam hIn).congr (fun p _ => (hAlpha p.1 (F p)).symm)
    · exact fun θ hθ => ⟨(hRegistered θ hθ).choose⟩
  refine ⟨ε,O,F,hDomain,hM,J,K,R,V,hOpen,hMem,hSmooth,hOrigin,hK,hK₀,hR,hR₀,?_⟩
  intro θ hθ
  obtain ⟨A,hAK,hRaw⟩ := hRegistered θ hθ
  refine ⟨A,hAK,hRaw,fun p => ?_⟩
  change singletonPsi e (seedLabel c χ θ) (F (θ,p))^2 * (F (θ,p)).2 =
    ψ (Y θ,F (θ,p))^2 * (F (θ,p)).2
  rw [hPsi]

/-- The background, shape and signed slab are fixed before the radii. -/
theorem stationOpticalRegistered (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (χ : Test) (a : ℝ) (hτ : 0 < τ) :
    ∃ (ε : ℝ) (O : Set Param) (F : Param × QuotientPoint → QuotientPoint),
      StationOpticalDomain e χ τ ε O F ∧ O ∈ 𝓝[{p : Param | 0 < p.1}] (0,a) := by
  obtain ⟨ε,O,F,hDomain,hM,_⟩ := stationOpticalJointRegistered G hFlow hLift χ a hτ
  exact ⟨ε,O,F,hDomain,hM⟩

end QG.Scalar.Measurements.Stations
