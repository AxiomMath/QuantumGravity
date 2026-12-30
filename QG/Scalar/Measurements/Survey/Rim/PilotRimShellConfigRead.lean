import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet

/-! Read the compact ADM configuration increment in value and rate coordinates. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow Filter MeasureTheory
open scoped Topology

open private configurationPlane configurationMetric configurationValue configurationRate
  configurationDifference_smooth from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAction
open private RimJet rimPair rimRateForm rimRateForm_apply rimRateForm_smooth rimRateDensity
  rimRateDensity_smooth rimRateDensity_hessian from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigJet
open private compactAux_iff from QG.Scalar.Geometry.Dirichlet.InverseHilbert
open private graph_action_analyticAt from QG.Scalar.Geometry.Dirichlet.ReducedSlope

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

private abbrev RimPlane := (ℝ × ℝ) × Space3

private theorem affinePlane_hessian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {p u v : E} {x : Space3} {G : RimPlane → ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hG : ContDiffAt ℝ 2 G ((0,0),x))
    (hEq : ∀ t s : ℝ, G ((t,s),x) = F (p+t • u+s • v) - F (p+t • u)) :
    fderiv ℝ (fderiv ℝ G) ((0,0),x) ((1,0),0) ((0,1),0) =
      fderiv ℝ (fderiv ℝ F) p u v := by
  let R (t : ℝ) : RimPlane := ((t,0),x)
  let L (t : ℝ) : E := p + t • u
  let a : RimPlane := ((1,0),0)
  let b : RimPlane := ((0,1),0)
  have hR : HasDerivAt R a 0 :=
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0)).prodMk (hasDerivAt_const 0 x)
  have hL : HasDerivAt L u 0 := by
    simpa only [L, one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add p
  have hL₀ : L 0 = p := by simp [L]
  have hF' := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hG' := (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hA := (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp_hasDerivAt 0
    (hG'.hasFDerivAt.comp_hasDerivAt 0 hR)
  have hB := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0
    (hF'.hasFDerivAt.comp_hasDerivAt_of_eq 0 hL hL₀.symm)
  have hNF : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ F (L t) :=
    hL.continuousAt.tendsto.eventually (hL₀.symm ▸
      ((hF.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)))
  have hNG : ∀ᶠ t : ℝ in 𝓝 0, DifferentiableAt ℝ G (R t) :=
    hR.continuousAt.tendsto.eventually
      ((hG.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num))
  have hinner : (fun t => fderiv ℝ G (R t) b) =ᶠ[𝓝 0] fun t => fderiv ℝ F (L t) v := by
    filter_upwards [hNF,hNG] with t htF htG
    have hPlane : HasDerivAt (fun s : ℝ => (((t,s),x) : RimPlane)) b 0 :=
      ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id' 0)).prodMk (hasDerivAt_const 0 x)
    have hLine : HasDerivAt (fun s : ℝ => L t+s • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (L t)
    have hg := htG.hasFDerivAt.comp_hasDerivAt 0 hPlane
    have hf := (htF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)).sub_const (F (L t))
    exact hg.unique (hf.congr_of_eventuallyEq (.of_forall fun s => hEq t s))
  exact (hA.congr_of_eventuallyEq hinner.symm).unique hB

private theorem value_coords_shift (H J : DensityValues) (t : ℝ) :
    (H.shiftBy J t).coords = H.coords + t • J.coords := by
  ext <;> rfl

private theorem rate_entry_shift (D E : DensityRates) (t : ℝ) :
    (D.shiftBy E t).entry = D.entry + t • E.entry :=
  funext (DensityRates.entry_shiftBy D E t)

private def rimConfigBase (c : Constants) (y : Amp) (a : Aux) (x : Space3) : RimJet :=
  ((baseDensityValues c y a x).coords, (baseDensityRates c y a x).entry)

private def rimConfigDirection (c : Constants) (q : TT) (x : Space3) : RimJet :=
  ((configurationValue c q x).coords, (configurationRate c q x).entry)

private def rimAuxDirection (a : Aux) (x : Space3) : RimJet :=
  ((densityValuesDirection a x).coords, (densityRatesDirection a x).entry)

private theorem configurationPlane_read (c : Constants) (y : Amp) (a β : Aux) (q : TT)
    (t s : ℝ) (x : Space3) :
    configurationPlane c y a q β t s x =
      rimRateDensity c
        (rimConfigBase c y a x + t • rimAuxDirection β x + s • rimConfigDirection c q x) := by
  unfold configurationPlane
  dsimp only
  rw [← rimRateForm_apply]
  simp only [rimRateDensity,rimPair,rimConfigBase,rimAuxDirection,rimConfigDirection,
    Prod.fst_add,Prod.snd_add,value_coords_shift,rate_entry_shift]
  rfl

private def rimConfigLocal (c : Constants) (p u v : RimJet) : ℝ :=
  fderiv ℝ (fderiv ℝ (rimRateDensity c)) p u v

private theorem configurationLocal_read {c : Constants} {y : Amp} {a β : Aux} (q : TT)
    (hs : SmoothEnergy y) (hStat : Energy.Stationary c y 0 a) (hβ : ScalarModel.variation β) (l : ℝ)
    (x : Space3) (hPos : 0 < (baseDensityValues c y a x).metric.det) :
    let F := configurationPlane c y a q β
    let G := fun z : RimPlane => F z.1.1 (l*z.1.1+z.1.2) z.2 - F z.1.1 (l*z.1.1) z.2
    fderiv ℝ (fderiv ℝ G) ((0,0),x) ((1,0),0) ((0,1),0) =
      rimConfigLocal c (rimConfigBase c y a x)
        (rimAuxDirection β x + l • rimConfigDirection c q x) (rimConfigDirection c q x) := by
  intro F G
  let p := rimConfigBase c y a x
  have hP : 0 < (DensityValues.ofCoords p.1).metric.det := by
    have hh : DensityValues.ofCoords (baseDensityValues c y a x).coords = baseDensityValues c y a x := by
      cases baseDensityValues c y a x
      rfl
    simpa only [p,rimConfigBase,hh] using hPos
  have hM : 0 < (configurationMetric c y a q β 0 0 x).metric.det := by
    simpa [configurationMetric,DensityValues.shiftBy] using hPos
  have hG : ContDiffAt ℝ 2 G ((0,0),x) := by
    exact @configurationDifference_smooth c y a β q hs hStat hβ l 0 0 x
      (by simpa only [mul_zero,add_zero] using hM) (by simpa only [mul_zero] using hM)
  apply affinePlane_hessian (rimRateDensity_smooth c hP) hG
  intro t s
  simp only [G,F,configurationPlane_read,smul_add,smul_smul,add_smul,mul_comm l t,add_assoc,p]

/-- On the actual stationary action the mixed compact TT block is the integral
of the finite-dimensional ADM Hessian in the value and rate directions. -/
theorem StationaryEnergy.rimShell_configurationMixedJet {c : Constants} :
    ∃ d > (0:ℝ), ∀ (B : StationaryEnergy c) {y : Amp}
      (_hy : inBall B.radius y) (_hs : SmoothEnergy y) (q : TT)
      {K : Set Space3} (_hK : IsCompact K) (_hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ K)
      (b : TestAux) (_hb : compactAux b), xNorm 2 y + ‖B.w (coordinates 2 y)‖ < d →
      let p := coordinates 2 y
      let v := coordinates 2 (energyData c ((q,0),(0,0)))
      fderiv ℝ (fderiv ℝ B.A) (p,B.w p) (v,0) (0,includeAux 2 b) =
        ∫ x, rimConfigLocal c (rimConfigBase c y (B.lift y) x)
          (rimAuxDirection (testAux b) x) (rimConfigDirection c q x) := by
  obtain ⟨d,hd,hA⟩ := StationaryEnergy.rimShell_configurationAction (c := c)
  refine ⟨d,hd,?_⟩
  intro B y hy hs q K hK hq b hb hsize p v
  have hS : Energy.Stationary c y 0 (B.lift y) := (B.constrained y hy hs).1
  have h := hA B hy hs q hK hq b hb 0 hsize
  simp only [zero_smul] at h
  rw [((graph_action_analyticAt B hy).contDiffAt : ContDiffAt ℝ 2 B.A (p,B.w p))
    |>.isSymmSndFDerivAt (by norm_num) (v,0) (0,includeAux 2 b),h]
  apply integral_congr_ae
  exact .of_forall fun x => by
    have hPos : 0 < (baseDensityValues c y (B.lift y) x).metric.det :=
      (hS.margins x).1.det_pos
    simpa only [zero_smul,add_zero,zero_add,zero_mul] using
      configurationLocal_read q hs hS hb 0 x hPos

/-- The fixed-auxiliary TT diagonal uses the same exact finite-dimensional
Hessian, with the configuration direction in both slots. -/
theorem StationaryEnergy.rimShell_configurationDiagonalJet {c : Constants} :
    ∃ d > (0:ℝ), ∀ (B : StationaryEnergy c) {y : Amp}
      (_hy : inBall B.radius y) (_hs : SmoothEnergy y) (q : TT)
      {K : Set Space3} (_hK : IsCompact K) (_hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ K),
      xNorm 2 y + ‖B.w (coordinates 2 y)‖ < d →
      let p := coordinates 2 y
      let v := coordinates 2 (energyData c ((q,0),(0,0)))
      fderiv ℝ (fderiv ℝ B.A) (p,B.w p) (v,0) (v,0) =
        ∫ x, rimConfigLocal c (rimConfigBase c y (B.lift y) x)
          (rimConfigDirection c q x) (rimConfigDirection c q x) := by
  obtain ⟨d,hd,hA⟩ := StationaryEnergy.rimShell_configurationAction (c := c)
  refine ⟨d,hd,?_⟩
  intro B y hy hs q K hK hq hsize p v
  have hS : Energy.Stationary c y 0 (B.lift y) := (B.constrained y hy hs).1
  have hzero : compactAux (0 : TestAux) :=
    (compactAux_iff _).mpr ⟨HasCompactSupport.zero, HasCompactSupport.zero,
      fun _ => HasCompactSupport.zero, fun _ => HasCompactSupport.zero⟩
  have h := hA B hy hs q hK hq 0 hzero 1 hsize
  simp only [one_smul,map_zero] at h
  rw [h]
  apply integral_congr_ae
  exact .of_forall fun x => by
    have hPos : 0 < (baseDensityValues c y (B.lift y) x).metric.det :=
      (hS.margins x).1.det_pos
    have hD : rimAuxDirection (testAux (0 : TestAux)) x = 0 := by
      apply Prod.ext
      · ext <;> simp [rimAuxDirection,testAux,densityValuesDirection,DensityValues.coords]
      · funext i
        rcases i with (_ | _ | _ | _ | _ | _) <;>
          simp [rimAuxDirection,testAux,densityRatesDirection,DensityRates.entry,
            longitudinal,divergence,partialD]
    simpa only [hD,one_smul,zero_add] using configurationLocal_read q hs hS hzero 1 x hPos


end QG.Scalar.Geometry.Dirichlet
