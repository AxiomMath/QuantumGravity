import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSphericalShiftRate
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimStrainInverse

/-! The signed chronological rim row from the normalized original
shift on the spherical singleton. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical NativePilotAdmission PilotGrazingSelectedRimJet
open QG.Scalar.Geometry (EinsteinFlow)
open private rimSensitivityError rimSensitivityError_continuousAt from QG.Scalar.Measurements.Survey.Apparatus.PilotRimRadialJet

variable {κ : Constants} {x : Realized κ} {e : QG.Canonical.Background x}
  {χ : Test} {b c : ℝ} {z : Param → Label} {D : ∀ p, QG.Canonical.Null.Diamond e b (z p)}

/-- On the registered Einstein flow the chosen spherical chart inherits
the spatial end of the actual first shift derivative. The smallness cap
comes from the same background selection as the singleton. -/
theorem rimSpherical_registered_shiftRate_end (G : EinsteinFlow κ)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift) (hSmall : e.small ≤ G.size)
    (A : ∀ p, PilotRadialADM (D p))
    (hSphere : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S) :
    ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Tendsto (fun r => deriv (fun t => (A p).shift (t,r)) 0 / r) atTop (𝓝 0) := by
  filter_upwards [hSphere] with p hp
  obtain ⟨S,hA⟩ := hp
  rw [hA]
  exact (rimRegistered_seedSegment_shiftRate_end (D p) G hFlow hLift hSmall).2

/-- The whole positive spherical equator supplies the original scalar
strain. The end-normalized rate then has the literal coefficient `6 A′`
and a quadratic remainder jointly C¹ in strength and shape. -/
theorem rimSpherical_seed_shiftRateExpansion (hχ : Completion χ) (hb : 0 < b)
    (A : ∀ p, PilotRadialADM (D p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p))
    (hSphere : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S)
    (hEnd : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Tendsto (fun r => deriv (fun t => (A p).shift (t,r)) 0 / r) atTop (𝓝 0)) :
    ∃ E : Param → ℝ, ContDiffAt ℝ 1 E (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
        deriv (fun t => (A p).shift (t,b)) 0 =
          6 * p.1 * deriv (radialNewton χ p.2) b + p.1^2 * E p := by
  apply rimDiamond_seed_shiftRateExpansion hχ hb z D hSeed
    (fun p r => deriv (fun t => (A p).shift (t,r)) 0)
  filter_upwards [hSeed,hSphere,hEnd,self_mem_nhdsWithin] with p hz hS hEndp hp
  obtain ⟨S,hA⟩ := hS
  have hp₀ : 0 < p.1 := hp
  refine ⟨hEndp,fun r hr => ?_⟩
  rw [hA]
  refine ⟨rimSpherical_shiftRate_differentiable S r,?_⟩
  simpa only [neg_div] using rimSpherical_shiftRate_stationary S hχ hz hp₀.le (hb.trans_le hr)

/-- The fixed-coordinate date row has the original strength and shape
column orders on a positive neighbourhood. Its error is bounded in the
max norm uniformly over that neighbourhood. -/
theorem rimSpherical_seed_timeSensitivity (hχ : Completion χ)
    {Rcore : ℝ} (hb : b ∈ Ioo (0 : ℝ) Rcore)
    (hCore : ∀ r ∈ Ioo (-Rcore) Rcore, completionProfile χ r = 1)
    (A : ∀ p, PilotRadialADM (D p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p))
    (hSphere : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S)
    (hEnd : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Tendsto (fun r => deriv (fun t => (A p).shift (t,r)) 0 / r) atTop (𝓝 0))
    {O : Set (Param × Param)} (hO : IsOpen O)
    (hSmooth : ContDiffOn ℝ 2
      (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O)
    (hMem : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), (p,(0,b)) ∈ O) :
    let S := fun (p q : Param) => (A p).lightSpeed q + (A p).shift q
    ∃ C ≥ (0 : ℝ), ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      ∃ et : Param, ‖et‖ ≤ C ∧ fixedSensitivityTime S (p,(0,b)) =
        weightShape p.1 ((6 : ℝ) • rimNewtonRadial p.2 b + p.1 • et) := by
  intro S
  obtain ⟨E,hE,hExp⟩ := rimSpherical_seed_shiftRateExpansion hχ hb.1 A hSeed hSphere hEnd
  let C := ‖rimSensitivityError E (0,c)‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  have hBound : ∀ᶠ p in 𝓝 ((0,c) : Param), ‖rimSensitivityError E p‖ < C :=
    (rimSensitivityError_continuousAt hE).norm.tendsto.eventually_lt_const (by unfold C; linarith)
  have hLoc := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hExp)
  have hLocSeed := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hSeed)
  have hId : Tendsto (fun p : Param => p) (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 (0,c)) :=
    nhdsWithin_le_nhds
  refine ⟨C,hC,?_⟩
  filter_upwards [hMem,self_mem_nhdsWithin,hId.eventually hLoc,hId.eventually hLocSeed,
    hId.eventually hBound,hId.eventually (hE.eventually (by simp))]
    with p hq hp hLocP hSeedP hBoundP hEp
  have hp₀ : 0 < p.1 := hp
  have hNear : ∀ᶠ θ : Param in 𝓝 p, 0 < θ.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hp₀)
  have hSeedNear : ∀ᶠ θ in 𝓝 p, Seed κ χ θ (z θ) ∧ (0,b) ∈ (A θ).region :=
    (hSeedP.and hNear).mono fun θ h => ⟨h.1 h.2,(A θ).rim_mem⟩
  have hTime : ∀ᶠ θ in 𝓝 p, deriv (fun t => (A θ).shift (t,b)) 0 =
      0 + 6 * θ.1 * deriv (radialNewton χ θ.2) b + θ.1^2 * E θ := by
    filter_upwards [hLocP,hNear] with θ hθ hθ₀
    rw [zero_add,hθ hθ₀]
  refine ⟨rimSensitivityError E p,hBoundP.le,?_⟩
  rw [rimSeed_fixedSensitivityTime_eq_shift A hb.1 hSeedNear hO hq hSmooth]
  change fixedSensitivity (fun θ _ => deriv (fun t => (A θ).shift (t,b)) 0) (p,(0,b)) = _
  obtain ⟨_,_,hW,hWc⟩ := radialNewton_core_jet hχ hb hCore p.2
  simpa only [hW.deriv,rimSensitivityError,rimNewtonRadial] using
    (fixedSensitivity_of_strengthExpansion (p := (0,b)) hTime hWc
      (hEp.differentiableAt one_ne_zero))

/-- All three signed rows use one constant and the same matched spherical
ADM chart on the registered Einstein flow. -/
theorem rimSpherical_registered_rimSensitivity (hχ : Completion χ)
    {R Rcore : ℝ} (hb : b ∈ Ioo (0 : ℝ) R) (hbcore : b ∈ Ioo (0 : ℝ) Rcore)
    (hSupp : ∀ s > R, completionProfile χ s = 0)
    (hCore : ∀ r ∈ Ioo (-Rcore) Rcore, completionProfile χ r = 1)
    (G : EinsteinFlow κ) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSmall : e.small ≤ G.size) (A : ∀ p, PilotRadialADM (D p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p))
    (hSphere : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      ∃ S : FacePastSphericalFields (D p), A p = facePast_sphericalADM S)
    {O : Set (Param × Param)} (hO : IsOpen O)
    (hSmooth : ContDiffOn ℝ 2
      (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O)
    (hMem : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), (p,(0,b)) ∈ O) :
    let S := fun (p q : Param) => (A p).lightSpeed q + (A p).shift q
    ∃ C ≥ (0 : ℝ), ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      let q := (p,(0,b))
      let U := rimNewtonValue (newtonCentre χ p.2) (newtonCentreShape χ p.2) p.2 b
      let W := rimNewtonRadial p.2 b
      DifferentiableAt ℝ (fixedSensitivity S) q ∧ |S p q.2 - 1| ≤ C * p.1 ∧
      ∃ e₀ et er : Param, ‖e₀‖ ≤ C ∧ ‖et‖ ≤ C ∧ ‖er‖ ≤ C ∧
        fixedSensitivity S q = weightShape p.1 ((-10 : ℝ) • U + p.1 • e₀) ∧
        fixedSensitivityTime S q = weightShape p.1 ((6 : ℝ) • W + p.1 • et) ∧
        fixedSensitivityRadius S q = weightShape p.1 ((-10 : ℝ) • W + p.1 • er) := by
  intro S
  obtain ⟨C₀,hC₀,hRows⟩ :=
    rimDiamond_seed_valueRadialSensitivity hχ hb hbcore hSupp hCore z D A hSeed hO hSmooth hMem
  obtain ⟨Ct,hCt,hDate⟩ := rimSpherical_seed_timeSensitivity hχ hbcore hCore A hSeed hSphere
    (rimSpherical_registered_shiftRate_end G hFlow hLift hSmall A hSphere) hO hSmooth hMem
  let C := max C₀ Ct
  have h₀ : C₀ ≤ C := le_max_left _ _
  have ht : Ct ≤ C := le_max_right _ _
  refine ⟨C,hC₀.trans h₀,?_⟩
  filter_upwards [hRows,hDate,self_mem_nhdsWithin] with p hRowp hDatep hp
  obtain ⟨hd,hs,e₀,er,he₀,her,hValue,hRadius⟩ := hRowp
  obtain ⟨et,het,hTime⟩ := hDatep
  have hp₀ : 0 < p.1 := hp
  exact ⟨hd,hs.trans (mul_le_mul_of_nonneg_right h₀ hp₀.le),e₀,et,er,
    he₀.trans h₀,het.trans ht,her.trans h₀,hValue,hTime,hRadius⟩

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
