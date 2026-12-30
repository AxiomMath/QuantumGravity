import QG.Scalar.Fields.Flight.Grazing.FlightFrameGrazing
import QG.Scalar.Fields.Flight.Grazing.FlightFrameFirst
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameInverse
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchBand
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingExactPath

/-! Odd sector and homogeneous trajectories of the actual two frame launches. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Geometry
open scoped SchwartzMap ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
    {B : SeedBox e hχ b τ center}

/-- The compact TT launch may be multiplied by either phase before
normalization. Only the first member of each correction pair needs a
rotation test. The two annular truncations have exactly the same radii. -/
theorem pilotGrazingFrameLaunch {θ : Param} {D V R : ℝ} {Y : FrameOp}
    (hY : FlightFrameSlice B θ D Y)
    {q : List (Factor)} (hShift : ∀ d ∈ q, FlightFrameShift b V d)
    (covariant : ∀ d ∈ q, ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) (u v : amplitudeSpace),
      frameRep v.val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep u.val) →
      frameRep (d.1 v).val =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (frameRep (d.1 u).val))
    {T : Tangent} (hT : FlightFrameAt b R Y q T)
    (cut : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hAnn : ∀ x ∈ tsupport a, cut.rOut < ‖x‖)
    (A : ℂ) (l : ℝ) (y p : Space3) (m : ℝ)
    (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp)
    (hg : ∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * pilotGrazingLaunchTensor cut a A l y p i j x)
    (hz : ∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = QG.Scalar.Laboratory.faceFlatComplexFourier (g (i,j)) k)
    (hAmp : Amplitude z) (phase : ℂ) :
    PilotGrazingOddLaunch c (flightFrameSeed c T l (phase • z)) := by
  have rot := pilotGrazingFrameInverse hY (fun d hd => (hShift d hd).1) covariant (T := T)
    (fun hf => (hT.2.2 hf).2)
  exact pilotGrazingLaunchBand rot hAmp (fun j hj v hv =>
    pilotGrazingModePair_zero j hv hAmp.1 fun _ hr =>
      pilotGrazingLaunchAngular cut a ha hc hAnn A l y p m g z hg hz j hj hr) l phase

/-- A single price works at the four high frequencies before selecting
the time, launch, phase and tangent interval. -/
theorem pilotGrazingFramePath (c : Constants) {b R M H : ℝ}
    (hb : 0 < b) (hR : 1 ≤ R) (hM : 1 ≤ M) (hH : 1 ≤ H)
    (κ : Fin 6 → ℝ) (hκ : ∀ i, 1 ≤ κ i) :
    ∃ A₀ ≥ (1:ℝ), ∀ {A : ℝ}, A₀ ≤ A →
    ∀ {N : ℕ}, 0 < N → ∀ i : Fin 6, 2 ≤ i.val →
    let l := Real.sqrt (κ i * ScalarModel.Stations.frequency N i)
    1 ≤ l → ∀ {T : Tangent} {ε lam : ℝ} {z : Amp}, FlightFrameAxis c T N l R M H ε lam z →
    let f := flightFrameSeed c T l z
    ∀ {F : EinsteinFlow c} {Z : Amp} {C τ t₀ : ℝ}, F.TangentInterval C Z τ → t₀ ≤ τ →
      PilotGrazingForcedPath F Z N b t₀ R A f (F.tangent Z f) 0 := by
  obtain ⟨C,hC,first⟩ := flight_frame_first c hb hR hM
  let L := ∑ i, κ i
  have hL (i) : κ i ≤ L :=
    Finset.single_le_sum (fun j _ => zero_le_one.trans (hκ j)) (Finset.mem_univ i)
  refine ⟨max H (C*L),hH.trans (le_max_left ..),?_⟩
  intro A hA N hN i hi l hl T ε lam z axis f F Z C₀ τ t₀ window ht
  obtain ⟨hf,cost,cap,inv,invCost,hX,_⟩ := axis
  obtain ⟨weight,bound⟩ := first hl hf cap hX
  have hHA : H ≤ A := (le_max_left ..).trans hA
  have hCost := mul_le_mul_of_nonneg_right hHA (pilotDecay_pos hN (-(9/8))).le
  refine pilotGrazingExactPath window (hH.trans hHA) ht hf (cost.trans hCost) cap inv
    (invCost.trans hCost) weight (bound.trans ?_)
  have heq : l^2 = κ i * pilotDecay N (-(9/4)) := by
    have h := Real.one_le_sqrt.mp hl
    rw [show l^2 = κ i * ScalarModel.Stations.frequency N i from Real.sq_sqrt (zero_le_one.trans h)]
    simp only [ScalarModel.Stations.frequency,ite_eq_right (not_lt.mpr hi),pilotDecay,neg_neg]
  rw [heq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (hL i) (zero_le_one.trans hC)).trans
      ((le_max_right ..).trans hA)) (pilotDecay_pos hN _).le

end QG.Scalar.Measurements.Stations
