import QG.Scalar.Geometry.Optical.ArealEquations
import QG.Scalar.Geometry.Optical.Continuation
import QG.Scalar.Geometry.Optical.EquatorPsi
import QG.Scalar.Geometry.Optical.InitialJets
import QG.Scalar.Geometry.Optical.Traces

/-! Analytic continuation of the metric, signed area and Hawking mass of
the registered Einstein–scalar evolution in optical null coordinates. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations QG.Canonical.BH.FractionSymbol
open scoped Topology

namespace QG.Scalar.Geometry.Optical

open PilotGrazingNewtonMargin PilotGrazingAmbient
open private singletonConformal singletonPsi singletonLapse singletonShift
  from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private rimStrengthToAmplitude from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private chart_directions from QG.Scalar.Geometry.Optical.ArealMetric

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {θ : Param} {z : Label} {τ ε : ℝ} {F : Plane → Plane}

private theorem restrict_square {f : Fields} {γ ε δ : ℝ} (h : f.Solution γ ε) (hd : δ ≤ ε) :
    f.Solution γ δ := by
  have hi : square δ ⊆ square ε :=
    fun _ hp => square_iff.mpr ((square_iff.mp hp).trans_le hd)
  exact ⟨fun _ hp => h.regular _ (hi hp),fun _ hp => h.reflect _ (hi hp),
    fun _ hp => h.equations _ (hi hp)⟩

private theorem signed_initial (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) :
    ∃ (d : Initial) (δ : ℝ), 0 < δ ∧ ∀ {θ : Param} {z : Label} {τ ε : ℝ} {F : Plane → Plane},
      ‖rimStrengthToAmplitude c θ‖ < δ → Seed c χ θ z →
      (∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)]) →
      StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
        (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F →
      d.agrees (rimStrengthToAmplitude c θ) (physical e z F) (min ε δ) := by
  obtain ⟨ψ,hψ,hψ₀,hRead⟩ := analytic_equatorial_psi hχ G hFlow hLift
  let ψ₀ (w : Plane × ℝ) := ψ (w.1,-w.2)
  have hRef : AnalyticAt ℝ ψ₀ 0 :=
    hψ.fun_comp_of_eq (f := fun w : Plane × ℝ => (w.1,-w.2))
      (analyticAt_fst.prod analyticAt_snd.neg) (by simp)
  have h0 : ψ₀ 0 = 1 := by
    simp only [ψ₀,Prod.fst_zero,Prod.snd_zero,neg_zero]
    exact hψ₀
  obtain ⟨d,hB,hj⟩ := Equator.traces hRef h0
  obtain ⟨δ,hδ,hR⟩ := Metric.eventually_nhds_iff.mp hRead
  obtain ⟨R,hR',hCore⟩ := completionProfile_core hχ
  refine ⟨d,min δ R,lt_min hδ hR',?_⟩
  intro θ z τ ε F hθ hz hReg S
  let a := rimStrengthToAmplitude c θ
  have hf := physical_solution hχ hz hReg S
  apply Equator.agrees hB hj (restrict_square hf (min_le_left _ _))
  intro v hv
  have hAbs : |v| < min ε (min δ R) := abs_lt.mpr hv
  have hvε := abs_lt.mp (lt_min_iff.mp hAbs).1
  have hr : |v| < δ ∧ |v| < R := lt_min_iff.mp (lt_min_iff.mp hAbs).2
  have hv' : -v ∈ Ioo (-ε) ε := abs_lt.mp (by rw [abs_neg]; exact (lt_min_iff.mp hAbs).1)
  have hDist : dist (a,-v) (0 : Param × ℝ) < δ := by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_neg]
    exact max_lt (lt_min_iff.mp hθ).1 hr.1
  have hΨ : ψ₀ (a,v) = singletonPsi e z (0,-v) := by
    change ψ (a,-v) = _
    rw [hR hDist (Real.sqrt_nonneg _),eq_seedLabel hz]
    unfold seedIncoming_signedPsi seedIncoming_signedConformal singletonPsi singletonConformal a
    rw [seedIncoming_signedAux_strength]
  have hπ : z.2.2 (radialPoint (-v)) = a.1 * (1 - a.2 * v^2) := by
    have hχ' : χ (radialPoint (-v)) = 1 :=
      hCore _ (abs_lt.mp (by rw [abs_neg]; exact hr.2))
    have hn : ‖radialPoint (-v)‖ = |v| := by
      simp [radialPoint,norm_smul,axis,Real.norm_eq_abs]
    rw [hz.2.2,hχ',hn,sq_abs,mul_one]
    rfl
  obtain ⟨hAB,hE,hφ,hvφ⟩ := physical_equator hχ hz hReg S hvε
  refine ⟨hAB,?_,hE.trans (congrArg (· ^ 4) hΨ.symm),hφ,?_⟩
  · have hc : chart (-v,v) = (0,-v) := by
      unfold chart
      ext <;> dsimp <;> ring
    change stationOpticalRadius e z F (chart (-v,v)) = _
    rw [stationOpticalRadius,hc,S.equator _ hv',Equator.radius,hΨ]
  · rw [hΨ,hvφ,hπ]

/-- One germ works for every optical slice at the corresponding marked
strength. The optical width may be chosen after the shape. -/
theorem physical_germs (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) :
    ∃ U : Germs, ∀ᶠ q in 𝓝 (0 : Argument), ∀ {θ : Param} {z : Label} {τ ε : ℝ}
      {F : Plane → Plane}, q.1 = (Real.sqrt (θ.1 / (Real.pi * c.G)),θ.2) →
      Seed c χ θ z → (∀ t ∈ Ioo (-τ) τ, Canonical.Regular e [(z,t)]) →
      StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
        (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F →
      q.2 ∈ square ε → U.reads q (physical e z F) := by
  obtain ⟨d,δ,hδ,hEq⟩ := signed_initial hχ G hFlow hLift
  obtain ⟨U,hU⟩ := d.germs c.gamma
  refine ⟨U,?_⟩
  filter_upwards [hU,ball_mem_nhds (0 : Argument) hδ] with q hq hδq θ z τ ε F ha hz hReg S hp
  rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hδq
  have ha' : q.1 = rimStrengthToAmplitude c θ := ha
  have hp' : q.2 ∈ square (min ε δ) := square_iff.mpr (lt_min (square_iff.mp hp) hδq.2)
  refine hq hp' (restrict_square (physical_solution hχ hz hReg S) (min_le_left _ _)) ?_
  rw [ha']
  exact hEq (ha' ▸ hδq.1) hz hReg S

/-- The signed null expansions give the mass with the normalization
used by the station potential. -/
theorem physical_mass
    (S : StationOpticalSlice τ ε (singletonPsi e z) (singletonLapse e z)
      (seedUpper_speed (singletonPsi e z) (singletonLapse e z) (singletonShift e z)) F)
    {p : Plane} (hp : p ∈ square ε) :
    let f := physical e z F
    f.r p * (1 - f.A p * f.B p / f.E p) / 2 = stationOpticalMass e z F (chart p) := by
  intro f
  let r := stationOpticalRadius e z F
  have hc := chart_mem hp
  have hF := (S.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hc)).differentiableAt
    (by simp)
  have hr : DifferentiableAt ℝ r (chart p) :=
    ((((S.slope _ (S.image _ hc)).2.1).comp _ hF).pow 2).mul hF.snd
  have hd : DifferentiableAt ℝ f.r p := hr.comp p (by unfold chart; fun_prop)
  have hA : f.A p = fderiv ℝ r (chart p) (1,1) := by
    have hu := (du_hasDerivAt hd).unique
      (hr.hasFDerivAt.comp_hasDerivAt (f := fun u => chart (u,p.2)) p.1 (chart_directions p).1)
    rw [Fields.A,hu,map_smul,smul_eq_mul]
    ring
  have hB : f.B p = -fderiv ℝ r (chart p) (1,-1) := physical_B hr
  rw [hA,hB]
  change _ = f.r p * (1 + fderiv ℝ r (chart p) (1,1)*fderiv ℝ r (chart p) (1,-1) / f.E p) / 2
  ring

end QG.Scalar.Geometry.Optical
