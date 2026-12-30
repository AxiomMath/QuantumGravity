import QG.Scalar.Measurements.Stations.Optics.IncomingParity
import QG.Scalar.Measurements.NullFaces.Charts.SeedDipoleJointTaylor
import QG.Scalar.Measurements.NullFaces.Charts.SeedIncomingRegistered

/-! A continuous divided coefficient of the physical incoming speed at zero
strength, jointly with the shape and the two ADM coordinates. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingNewtonMargin
open QG.Scalar.Geometry
open private radialSquared from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private rimSignedSeedLabel rimStrengthToAmplitude
  from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm

set_option autoImplicit false
set_option maxHeartbeats 1400000

private theorem second_coefficient {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {O : Set (X × ℝ)} {f : X × ℝ → ℝ} {x : X}
    (hO : O ∈ 𝓝 (x,0)) (hf : ContDiffOn ℝ ∞ f O) :
    ∃ D : X × ℝ → ℝ, (∀ᶠ p in 𝓝 (x,(0 : ℝ)), ContinuousAt D p) ∧
      ∀ᶠ p in 𝓝 (x,(0 : ℝ)), f p = f (p.1,0) +
        p.2 * seedFibreMean (seedFibreDerivative f) (p.1,0) + p.2^2 * D p := by
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp hO
  let V := ball x d
  let I := Ioo (-d) d
  have hV : IsOpen V := isOpen_ball
  have hI : IsOpen I := isOpen_Ioo
  have h0 : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hd,hd⟩
  have hMem : V ×ˢ I ∈ 𝓝 (x,(0 : ℝ)) :=
    (hV.prod hI).mem_nhds ⟨mem_ball_self hd,h0⟩
  have hs : ContDiffOn ℝ ∞ f (V ×ˢ I) := by
    refine hf.mono (Subset.trans ?_ h)
    intro p hp
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨hp.1,hp.2⟩
  let F := seedFibreMean (seedFibreDerivative f)
  have hF : ContDiffOn ℝ ∞ F (V ×ˢ I) :=
    seedFibreMean_smooth hV hI (convex_Ioo _ _) h0 (seedFibreDerivative_smooth hV hI hs)
  let D := seedFibreMean (seedFibreDerivative F)
  have hD : ContDiffOn ℝ ∞ D (V ×ˢ I) :=
    seedFibreMean_smooth hV hI (convex_Ioo _ _) h0 (seedFibreDerivative_smooth hV hI hF)
  refine ⟨D,?_,?_⟩
  · filter_upwards [hMem] with p hp
    exact hD.continuousOn.continuousAt ((hV.prod hI).mem_nhds hp)
  filter_upwards [hMem] with p hp
  have h1 : f p = f (p.1,0) + p.2 * F p :=
    seedFibreTaylor_one hV hI (convex_Ioo _ _) h0 hs hp.1 hp.2
  have h2 : F p = F (p.1,0) + p.2 * D p :=
    seedFibreTaylor_one hV hI (convex_Ioo _ _) h0 hF hp.1 hp.2
  change f p = f (p.1,0) + p.2 * F (p.1,0) + p.2^2 * D p
  rw [h1,h2]
  ring

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}

private theorem signed_neg (χ : Test) (s a : ℝ) :
    rimSignedSeedLabel χ (-s,a) = -rimSignedSeedLabel χ (s,a) := by
  simp only [rimSignedSeedLabel,mul_neg,neg_add]
  exact congrArg₂ (· + ·) (neg_smul s (momentumPulse χ))
    (neg_smul (-a*s) (momentumPulse (radialSquared χ)))

/-- Symmetrize the second order Taylor formula at opposite signed
amplitudes. Both evaluations give the very same installed velocity. -/
theorem incomingSpeed_strength_extension (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) (χ : Test) (a : ℝ) :
    ∃ D : Param × Param → ℝ, (∀ᶠ p in 𝓝 ((0,a),0), ContinuousAt D p) ∧
      ∀ᶠ q in 𝓝 (((0,a),0) : Param × Param), 0 ≤ q.1.1 →
        incomingSpeed e (seedLabel c χ q.1) q.2 = 1 + q.1.1 * D q := by
  obtain ⟨O,hO,h0,hψ,hα,hβ,hpos,_⟩ := seedIncoming_registeredProfiles e G hFlow hLift χ a
  let reord : (ℝ × Param) × ℝ → Param × Param := fun p => ((p.2,p.1.1),p.1.2)
  let f := fun p => incomingSpeed e (rimSignedSeedLabel χ (reord p).1) (reord p).2
  have hr : ContDiff ℝ ∞ reord := by unfold reord; fun_prop
  have hs : ContDiffOn ℝ ∞ f (reord ⁻¹' O) :=
    ((hα.div (hψ.pow 2) (fun p hp => (pow_pos (hpos p hp) 2).ne')).add hβ).comp
      hr.contDiffOn (mapsTo_preimage reord O)
  obtain ⟨E,hE,hEq⟩ := second_coefficient
    ((hO.preimage hr.continuous).mem_nhds (show ((a,0),0) ∈ reord ⁻¹' O from h0)) hs
  let s (p : Param × Param) := (rimStrengthToAmplitude c p.1).1
  let plus : Param × Param → (ℝ × Param) × ℝ := fun p => ((p.1.2,p.2),s p)
  let minus : Param × Param → (ℝ × Param) × ℝ := fun p => ((p.1.2,p.2),-s p)
  let D := fun p => (E (plus p) + E (minus p)) / (2 * (Real.pi*c.G))
  have hp : Continuous plus := by unfold plus s rimStrengthToAmplitude; fun_prop
  have hm : Continuous minus := by unfold minus s rimStrengthToAmplitude; fun_prop
  have tp : Tendsto plus (𝓝 ((0,a),0)) (𝓝 ((a,0),0)) := by
    simpa [plus,s,rimStrengthToAmplitude] using hp.tendsto ((0,a),0)
  have tm : Tendsto minus (𝓝 ((0,a),0)) (𝓝 ((a,0),0)) := by
    simpa [minus,s,rimStrengthToAmplitude] using hm.tendsto ((0,a),0)
  refine ⟨D,?_,?_⟩
  · filter_upwards [tp.eventually hE,tm.eventually hE] with p h₁ h₂
    exact ((h₁.comp hp.continuousAt).add (h₂.comp hm.continuousAt)).div_const _
  have hReg := rimSeed_eventually_regularSlab e χ a zero_lt_one
  have hT : ∀ᶠ p in 𝓝 (((0,a),0) : Param × Param), p.2.1 ∈ Icc (-1) 1 :=
    (continuous_snd.fst.tendsto _).eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [tp.eventually hEq,tm.eventually hEq,
    (continuous_fst.tendsto _).eventually hReg,hT] with p h₁ h₂ hR ht
  intro hP
  let y := seedLabel c χ p.1
  have hReg0 : Canonical.Regular e [((0 : Label),p.2.1)] := by
    simpa only [seedLabel_zero_strength] using hReg.self_of_nhds _ ht
  have hz : f ((p.1.2,p.2),0) = 1 := by
    change incomingSpeed e (rimSignedSeedLabel χ (0,p.1.2)) p.2 = 1
    rw [show rimSignedSeedLabel χ (0,p.1.2) = 0 by simp [rimSignedSeedLabel]]
    exact incomingSpeed_zero hReg0 _
  have he₁ : f (plus p) = incomingSpeed e y p.2 := rfl
  have he₂ : f (minus p) = incomingSpeed e y p.2 := by
    change incomingSpeed e (rimSignedSeedLabel χ (-(s p),p.1.2)) p.2 = _
    rw [signed_neg]
    exact incomingSpeed_reflect (seedLabel_spec c χ p.1) (hR _ ht) _
  let m := seedFibreMean (seedFibreDerivative f) ((p.1.2,p.2),0)
  change f (plus p) = f ((p.1.2,p.2),0) + s p * m + s p ^ 2 * E (plus p) at h₁
  change f (minus p) = f ((p.1.2,p.2),0) + -s p * m + (-s p)^2 * E (minus p) at h₂
  have hg := mul_pos Real.pi_pos c.gravity
  have hsq : s p ^ 2 = p.1.1 / (Real.pi*c.G) := Real.sq_sqrt (div_nonneg hP hg.le)
  rw [he₁,hz,hsq] at h₁
  rw [he₂,hz,neg_sq,hsq] at h₂
  change incomingSpeed e y p.2 = 1 + p.1.1 * D p
  dsimp only [D]
  linear_combination h₁ / 2 + h₂ / 2

end QG.Scalar.Measurements.Stations
