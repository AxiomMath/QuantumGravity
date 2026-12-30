import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
import QG.Scalar.Geometry.Flow.FlowDirection
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Geometry.Flow.TangentStability

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow Set
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory.PilotGrazingFlightInsertions

set_option autoImplicit false

open Filter
open scoped ContDiff Topology
open private gradientRate_coordinates smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048

variable {c : Constants}

theorem stationGradientTime (F : EinsteinFlow c) {z q : Amp} {K T t : ℝ}
    (I : F.TangentInterval K z T) (ht : t ∈ Ioo (-T) T) (hq : SmoothEnergy q) :
    let y := F.flow z
    let v (s : ℝ) := vectorField (F.gradient.grad (y s))
    let A (s : ℝ) (u : Amp) := F.gradient.linearization (y s) u
    let D₁ (s : ℝ) (u : Amp) := gradientRate F (y s) (v s) u
    let D₂ := gradientSecondRate F (y t) (v t) (v t) (vectorField (A t (v t))) q
    let B (s : ℝ) := A s (vectorField (A s q))
    let B₁ := D₁ t (vectorField (A t q)) + A t (vectorField (D₁ t q))
    SmoothEnergy (A t q) ∧ SmoothEnergy (D₁ t q) ∧ SmoothEnergy D₂ ∧
      SmoothEnergy (B t) ∧ SmoothEnergy B₁ ∧
    HasDerivAt (coordinates 2 ∘ fun s => A s q) (coordinates 2 (D₁ t q)) t ∧
    HasDerivAt (coordinates 2 ∘ fun s => D₁ s q) (coordinates 2 D₂) t ∧
    HasDerivAt (coordinates 2 ∘ B) (coordinates 2 B₁) t := by
  intro y v A D₁ D₂ B B₁
  have hy : ∀ᶠ s in 𝓝 t, inBall F.gradient.radius (y s) ∧ SmoothEnergy (y s) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    obtain ⟨hb, hS, _⟩ := I.solved.2 s (Ioo_subset_Icc_self hs)
    exact ⟨⟨hb.1, hb.2.trans_le F.subset⟩, hS⟩
  have hyt := hy.self_of_nhds
  have hv : SmoothEnergy (v t) :=
    fun m => ((I.solved.2 t (Ioo_subset_Icc_self ht)).2.2 m).1
  have dy (m : ℕ) : HasDerivAt (coordinates m ∘ y) (coordinates m (v t)) t :=
    solves_coordinates_hasDerivAt I.solved m t (Ioo_subset_Icc_self ht)
  let a := vectorField (A t (v t))
  have dv : HasDerivAt (coordinates 2 ∘ v) (coordinates 2 a) t :=
    F.gradient.velocity_direction hy hv dy 2

  have hA (u : Amp) (hu : SmoothEnergy u) : SmoothEnergy (A t u) :=
    F.gradient.linearization_smoothEnergy hyt.1 hyt.2 hu
  have hRate (r u : Amp) (hr : SmoothEnergy r) (hu : SmoothEnergy u) :
      SmoothEnergy (gradientRate F (y t) r u) := by
    let inputs : Fin 2 → Amp := ![r, u]
    have hInputs (i : Fin 2) : SmoothEnergy (inputs i) := by
      fin_cases i <;> assumption
    exact F.gradient.jet_smoothEnergy hyt.1 hyt.2 hInputs
  have hD₁ : SmoothEnergy (D₁ t q) := hRate (v t) q hv hq
  let inputs : Fin 3 → Amp := ![v t, v t, q]
  have hInputs (i : Fin 3) : SmoothEnergy (inputs i) := by
    fin_cases i <;> assumption
  have hJet := F.gradient.jet_smoothEnergy hyt.1 hyt.2 hInputs
  have hAccelerationRate := hRate a q (smooth_velocity (hA (v t) hv)) hq
  have hD₂ : SmoothEnergy D₂ := fun m => x_add (hJet m) (hAccelerationRate m)
  have hInner := smooth_velocity (hA q hq)
  have hB : SmoothEnergy (B t) := hA _ hInner
  have hBleft := hRate (v t) (vectorField (A t q)) hv hInner
  have hBright := hA (vectorField (D₁ t q)) (smooth_velocity hD₁)
  have hB₁ : SmoothEnergy B₁ := fun m => x_add (hBleft m) (hBright m)

  let P := physicalRiesz ∘ F.gradient.load
  let D := fderiv ℝ (fderiv ℝ P)
  have hP : AnalyticAt ℝ P (coordinates 2 (y t)) :=
    (physicalRiesz.analyticAt _).comp (F.gradient.analytic _ (F.gradient.coordinates_mem hyt.1))
  have dA : HasDerivAt (fun s => fderiv ℝ P (coordinates 2 (y s)))
      (D (coordinates 2 (y t)) (coordinates 2 (v t))) t :=
    hP.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t (dy 2)
  have dAq : HasDerivAt (coordinates 2 ∘ fun s => A s q) (coordinates 2 (D₁ t q)) t := by
    have h := dA.clm_apply (hasDerivAt_const t (coordinates 2 q))
    change HasDerivAt _ (coordinates 2 (gradientRate F (y t) (v t) q)) t
    rw [gradientRate_coordinates F hyt.1]
    simp only [map_zero, add_zero] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hy] with s hs
    exact F.gradient.coordinates_linearization hs.1 q

  -- Differentiate the represented Hessian with the moving velocity in its first slot.
  have dD : HasDerivAt (D ∘ coordinates 2 ∘ y)
      (fderiv ℝ D (coordinates 2 (y t)) (coordinates 2 (v t))) t :=
    hP.fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt t (dy 2)
  have hJetCoord : coordinates 2 (F.gradient.jet (y t) inputs) =
      fderiv ℝ D (coordinates 2 (y t)) (coordinates 2 (v t)) (coordinates 2 (v t))
        (coordinates 2 q) := by
    have hP₂ := hP.contDiffAt.differentiableAt_iteratedFDeriv (by decide : (2 : ℕ∞ω) < ∞)
    have htail : Fin.tail (coordinates 2 ∘ inputs) = ![coordinates 2 (v t), coordinates 2 q] := by
      funext i
      fin_cases i <;> rfl
    rw [F.gradient.coordinates_jet hyt.1, hP₂.iteratedFDeriv_succ_apply_left', htail]
    change (fderiv ℝ (fun p => iteratedFDeriv ℝ 2 P p ![coordinates 2 (v t), coordinates 2 q])
      (coordinates 2 (y t))) (coordinates 2 (v t)) = _
    have hp : ∀ᶠ p in 𝓝 (coordinates 2 (y t)), AnalyticAt ℝ P p := hP.eventually_analyticAt
    have he : (fun p => iteratedFDeriv ℝ 2 P p ![coordinates 2 (v t), coordinates 2 q])
        =ᶠ[𝓝 (coordinates 2 (y t))] (fun p => D p (coordinates 2 (v t)) (coordinates 2 q)) := by
      filter_upwards [hp] with p hp
      have h := hp.contDiffAt.differentiableAt_iteratedFDeriv (by decide : (1 : ℕ∞ω) < ∞)
      rw [h.iteratedFDeriv_succ_apply_left']
      simp only [iteratedFDeriv_one_apply]
      change (fderiv ℝ (fun p => fderiv ℝ P p (coordinates 2 q)) p) (coordinates 2 (v t)) = _
      rw [fderiv_clm_apply hp.fderiv.differentiableAt (differentiableAt_const _)]
      simp [D]
    rw [he.fderiv_eq, fderiv_clm_apply
      (hP.fderiv.fderiv.differentiableAt.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
      fderiv_clm_apply hP.fderiv.fderiv.differentiableAt (differentiableAt_const _)]
    simp [D]
  have dD₁q : HasDerivAt (coordinates 2 ∘ fun s => D₁ s q) (coordinates 2 D₂) t := by
    have h := (dD.clm_apply dv).clm_apply (hasDerivAt_const t (coordinates 2 q))
    change HasDerivAt _ (coordinates 2 (F.gradient.jet (y t) inputs + gradientRate F (y t) a q)) t
    rw [coordinates_add (hJet 2) (hAccelerationRate 2), hJetCoord,
      gradientRate_coordinates F hyt.1]
    simp only [Function.comp_apply, add_apply, map_zero, add_zero] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [hy] with s hs
    exact gradientRate_coordinates F hs.1

  -- Translate the first velocity rate from zero to the chosen interior time.
  let yShift (s : ℝ) := y (t + s)
  have hShift : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id' 0).const_add t
  have hShiftLim : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
    simpa only [add_zero] using hShift.continuousAt.tendsto
  have hyShift : ∀ᶠ s in 𝓝 (0 : ℝ),
      inBall F.gradient.radius (yShift s) ∧ SmoothEnergy (yShift s) := hShiftLim.eventually hy
  have dyShift (m : ℕ) : HasDerivAt (coordinates m ∘ yShift) (coordinates m (v t)) 0 := by
    simpa only [one_smul, Function.comp_def, yShift] using
      (dy m).scomp_of_eq 0 hShift (add_zero t).symm
  have dInnerShift := (velocity_first_rate F hyShift hv hq dyShift).2 2
  have dInner : HasDerivAt (fun s => coordinates 2 (vectorField (A s q)))
      (coordinates 2 (vectorField (D₁ t q))) t := by
    have hBack : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
    have hCancel (s : ℝ) : t + (s - t) = s := by ring
    simpa only [one_smul, Function.comp_def, yShift, add_zero, hCancel, A, D₁] using
      dInnerShift.scomp_of_eq t hBack (sub_self t).symm
  have dB : HasDerivAt (coordinates 2 ∘ B) (coordinates 2 B₁) t := by
    change HasDerivAt _ (coordinates 2
      (D₁ t (vectorField (A t q)) + A t (vectorField (D₁ t q)))) t
    rw [coordinates_add (hBleft 2) (hBright 2)]
    change HasDerivAt _ (coordinates 2 (gradientRate F (y t) (v t) (vectorField (A t q))) +
      coordinates 2 (F.gradient.linearization (y t) (vectorField (D₁ t q)))) t
    rw [gradientRate_coordinates F hyt.1, F.gradient.coordinates_linearization hyt.1]
    apply (dA.clm_apply dInner).congr_of_eventuallyEq
    filter_upwards [hy] with s hs
    exact F.gradient.coordinates_linearization hs.1 (vectorField (A s q))
  exact ⟨hA q hq, hD₁, hD₂, hB, hB₁, dAq, dD₁q, dB⟩

end QG.Scalar.Measurements.Stations
