import QG.Scalar.Measurements.Survey.Apparatus.PilotReachedGrazingJets
import QG.Scalar.Geometry.Flow.JetUniform
import QG.Scalar.Geometry.Flow.ReadingWeighted
import QG.Scalar.Geometry.Dirichlet.SymplecticPair
import QG.Scalar.Geometry.Flow.HessianRate

/-! Tested parameter insertions on the two literal grazing energy graphs. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Classical Topology ContDiff

namespace QG.Scalar.Laboratory.PilotGrazingFlightInsertions

open ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations Canonical.StationSources
  Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
  QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel.Stations (Record)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingSynthesisLabel grazingSynthesis_amplitude grazingSynthesis_energy
  from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

variable {c : Constants}

/-- The first parameter derivative of the reduced gradient Hessian,
before the Hamiltonian multiplier is applied. -/
def gradientRate (F : EinsteinFlow c) (y a v : Amp) : Amp :=
  F.gradient.jet y ![a, v]

/-- The mixed parameter derivative includes the acceleration of the
candidate base. The differentiated flight input is held fixed here. -/
def gradientSecondRate (F : EinsteinFlow c) (y a b d v : Amp) : Amp :=
  F.gradient.jet y ![a, b, v] + gradientRate F y d v

private theorem velocity_coordinate_zero {g : Amp} (hg : X 2 g) :
    coordinates 0 (vectorField g) = (scaleHamiltonian ∘L scaleBase) (coordinates 2 g) := by
  rw [coordinates_vectorField (lower_X (by decide) hg).1]
  change scaleHamiltonian (coordinates 1 g) = scaleHamiltonian (scaleBase (coordinates 2 g))
  rw [coordinates_lower (m := 1) hg]

private theorem smooth_velocity {g : Amp} (hg : SmoothEnergy g) :
    SmoothEnergy (vectorField g) :=
  fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hg (m + 1))).1)).1

private theorem gradientRate_coordinates (F : EinsteinFlow c) {y a v : Amp}
    (hy : inBall F.gradient.radius y) :
    let P := physicalRiesz ∘ F.gradient.load
    coordinates 2 (gradientRate F y a v) =
      fderiv ℝ (fderiv ℝ P) (coordinates 2 y) (coordinates 2 a) (coordinates 2 v) := by
  let G := F.gradient
  let P := physicalRiesz ∘ G.load
  have hP : AnalyticAt ℝ P (coordinates 2 y) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  change coordinates 2 (G.jet y ![a,v]) = _
  have hP₁ := hP.contDiffAt.differentiableAt_iteratedFDeriv (by decide : (1 : ℕ∞ω) < ∞)
  rw [G.coordinates_jet hy, hP₁.iteratedFDeriv_succ_apply_left']
  simp only [iteratedFDeriv_one_apply]
  change (fderiv ℝ (fun p => fderiv ℝ P p (coordinates 2 v)) (coordinates 2 y))
    (coordinates 2 a) = _
  rw [fderiv_clm_apply hP.fderiv.differentiableAt (differentiableAt_const _)]
  simp [P, G]

/-- Identify the derivative of the actual tangent generator with its
free gradient jet, in every weighted coordinate. -/
theorem velocity_first_rate (F : EinsteinFlow c) {y : ℝ → Amp} {a v : Amp}
    (hy : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (y h) ∧ SmoothEnergy (y h))
    (ha : SmoothEnergy a) (hv : SmoothEnergy v)
    (dy : ∀ m, HasDerivAt (coordinates m ∘ y) (coordinates m a) 0) :
    SmoothEnergy (vectorField (gradientRate F (y 0) a v)) ∧
      ∀ m, HasDerivAt (fun h => coordinates m (vectorField (F.gradient.linearization (y h) v)))
        (coordinates m (vectorField (gradientRate F (y 0) a v))) 0 := by
  let G := F.gradient
  let P := physicalRiesz ∘ G.load
  have hy₀ := mem_of_mem_nhds hy
  have hP : AnalyticAt ℝ P (coordinates 2 (y 0)) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy₀.1))
  let u : Fin 2 → Amp := ![a, v]
  have hu (j : Fin 2) : SmoothEnergy (u j) := by fin_cases j <;> assumption
  have hj := G.jet_smoothEnergy hy₀.1 hy₀.2 hu
  have hJ := smooth_velocity hj
  have hy' : HasDerivAt (fun h => fderiv ℝ P (coordinates 2 (y h)) (coordinates 2 v))
      (fderiv ℝ (fderiv ℝ P) (coordinates 2 (y 0)) (coordinates 2 a) (coordinates 2 v)) 0 := by
    have h := hP.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (dy 2)
    simpa only [Function.comp_apply, map_zero, add_zero] using
      h.clm_apply (hasDerivAt_const 0 (coordinates 2 v))
  have he := gradientRate_coordinates F (a := a) (v := v) hy₀.1
  let L := scaleHamiltonian ∘L scaleBase
  have h0 := L.hasFDerivAt.comp_hasDerivAt 0 hy'
  rw [← he] at h0
  have hc := velocity_coordinate_zero (show X 2 (gradientRate F (y 0) a v) from hj 2)
  have hd₀ : HasDerivAt (fun h => coordinates 0 (vectorField (G.linearization (y h) v)))
      (coordinates 0 (vectorField (gradientRate F (y 0) a v))) 0 := by
    apply (h0.congr_deriv hc.symm).congr_of_eventuallyEq
    filter_upwards [hy] with h hh
    simp only [Function.comp_apply, L, P, velocity_coordinate_zero (G.linearization_X _ _),
      G.coordinates_linearization hh.1]
  obtain ⟨b, hb, _, hd⟩ := G.velocity_rate (O := ({0} : Set ℝ)) (n := 0)
    (y := fun _ => y 0) (a := fun _ => a) (v := fun _ => v)
    (fun _ _ => hy₀) (fun _ _ => ha) (fun _ _ => hv)
    (fun _ => contDiffOn_const) (fun _ => contDiffOn_const) (fun _ => contDiffOn_const)
  have hmem : (0 : ℝ) ∈ ({0} : Set ℝ) := rfl
  have hderiv := hd 0 hmem y rfl hy dy
  have hEq := SmallBranch.ae_eq_of_coordinates_eq (hb 0 hmem 0) (hJ 0) ((hderiv 0).unique hd₀)
  exact ⟨hJ, fun m => (hderiv m).congr_deriv
    (SmallBranch.coordinates_congr (hb 0 hmem m) (hJ m) hEq)⟩

/-- Identify the mixed generator rate among the weighted derivatives of
the first generator rate. The flight input `v` is fixed. -/
theorem velocity_mixed_rate (F : EinsteinFlow c) {y b : ℝ → Amp} {a d v : Amp}
    (hy : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (y h) ∧ SmoothEnergy (y h) ∧
      SmoothEnergy (b h))
    (ha : SmoothEnergy a) (hd : SmoothEnergy d) (hv : SmoothEnergy v)
    (dy : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 a) 0)
    (db : HasDerivAt (coordinates 2 ∘ b) (coordinates 2 d) 0)
    (reg : ∀ m, DifferentiableAt ℝ
      (fun h => coordinates m (vectorField (gradientRate F (y h) (b h) v))) 0) :
    SmoothEnergy (vectorField (gradientSecondRate F (y 0) a (b 0) d v)) ∧
      ∀ m, HasDerivAt (fun h => coordinates m (vectorField (gradientRate F (y h) (b h) v)))
        (coordinates m (vectorField (gradientSecondRate F (y 0) a (b 0) d v))) 0 := by
  let G := F.gradient
  let P := physicalRiesz ∘ G.load
  let D := fderiv ℝ (fderiv ℝ P)
  let J (h : ℝ) := vectorField (gradientRate F (y h) (b h) v)
  let g := gradientSecondRate F (y 0) a (b 0) d v
  have hy₀ := mem_of_mem_nhds hy
  have hP : AnalyticAt ℝ P (coordinates 2 (y 0)) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy₀.1))
  have hS : ∀ᶠ h in 𝓝 (0 : ℝ), SmoothEnergy (J h) := by
    filter_upwards [hy] with h hh
    let u : Fin 2 → Amp := ![b h, v]
    have hu (i : Fin 2) : SmoothEnergy (u i) := by
      fin_cases i
      · exact hh.2.2
      · exact hv
    exact smooth_velocity (G.jet_smoothEnergy hh.1 hh.2.1 hu)
  let u : Fin 3 → Amp := ![a, b 0, v]
  let w : Fin 2 → Amp := ![d, v]
  have hu (i : Fin 3) : SmoothEnergy (u i) := by
    fin_cases i
    · exact ha
    · exact hy₀.2.2
    · exact hv
  have hw (i : Fin 2) : SmoothEnergy (w i) := by
    fin_cases i
    · exact hd
    · exact hv
  have hg₁ := G.jet_smoothEnergy hy₀.1 hy₀.2.1 hu
  have hg₂ := G.jet_smoothEnergy hy₀.1 hy₀.2.1 hw
  have hg : SmoothEnergy g := fun m => x_add (hg₁ m) (hg₂ m)
  have hD : HasDerivAt (D ∘ coordinates 2 ∘ y)
      (fderiv ℝ D (coordinates 2 (y 0)) (coordinates 2 a)) 0 :=
    hP.fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dy
  have hD' := (hD.clm_apply db).clm_apply (hasDerivAt_const 0 (coordinates 2 v))
  have he₂ : coordinates 2 (G.jet (y 0) u) =
      fderiv ℝ D (coordinates 2 (y 0)) (coordinates 2 a) (coordinates 2 (b 0)) (coordinates 2 v) := by
    have hP₂ := hP.contDiffAt.differentiableAt_iteratedFDeriv (by decide : (2 : ℕ∞ω) < ∞)
    have htail : Fin.tail (coordinates 2 ∘ u) = ![coordinates 2 (b 0), coordinates 2 v] := by
      funext i
      fin_cases i <;> rfl
    rw [G.coordinates_jet hy₀.1, hP₂.iteratedFDeriv_succ_apply_left', htail]
    change (fderiv ℝ (fun p => iteratedFDeriv ℝ 2 P p ![coordinates 2 (b 0), coordinates 2 v])
      (coordinates 2 (y 0))) (coordinates 2 a) = _
    have hp : ∀ᶠ p in 𝓝 (coordinates 2 (y 0)), AnalyticAt ℝ P p := hP.eventually_analyticAt
    have he : (fun p => iteratedFDeriv ℝ 2 P p ![coordinates 2 (b 0), coordinates 2 v])
        =ᶠ[𝓝 (coordinates 2 (y 0))] (fun p => D p (coordinates 2 (b 0)) (coordinates 2 v)) := by
      filter_upwards [hp] with p hp
      have h := hp.contDiffAt.differentiableAt_iteratedFDeriv (by decide : (1 : ℕ∞ω) < ∞)
      rw [h.iteratedFDeriv_succ_apply_left']
      simp only [iteratedFDeriv_one_apply]
      change (fderiv ℝ (fun p => fderiv ℝ P p (coordinates 2 v)) p) (coordinates 2 (b 0)) = _
      rw [fderiv_clm_apply hp.fderiv.differentiableAt (differentiableAt_const _)]
      simp [D]
    rw [he.fderiv_eq, fderiv_clm_apply
      (hP.fderiv.fderiv.differentiableAt.clm_apply (differentiableAt_const _)) (differentiableAt_const _),
      fderiv_clm_apply hP.fderiv.fderiv.differentiableAt (differentiableAt_const _)]
    simp [D]
  have h'g : HasDerivAt (fun h => D (coordinates 2 (y h)) (coordinates 2 (b h)) (coordinates 2 v))
      (coordinates 2 g) 0 := by
    have hg₂' : X 2 (gradientRate F (y 0) d v) := hg₂ 2
    rw [show g = G.jet (y 0) u + gradientRate F (y 0) d v from rfl, coordinates_add (hg₁ 2) hg₂',
      he₂, gradientRate_coordinates F hy₀.1]
    simpa only [Function.comp_apply, add_apply, map_zero, add_zero, D, P, G] using hD'
  let L := scaleHamiltonian ∘L scaleBase
  have h₀ : HasDerivAt (coordinates 0 ∘ J) (coordinates 0 (vectorField g)) 0 := by
    apply ((L.hasFDerivAt.comp_hasDerivAt 0 h'g).congr_deriv (velocity_coordinate_zero (hg 2)).symm).congr_of_eventuallyEq
    filter_upwards [hy] with h hh
    have hG : X 2 (gradientRate F (y h) (b h) v) := G.jet_X _ _
    simp only [Function.comp_apply, J, velocity_coordinate_zero hG, L,
      gradientRate_coordinates F hh.1, D, P, G]
  obtain ⟨g', hg', he⟩ := smooth_derivative hS (fun m => (reg m).hasDerivAt)
  have hvg := smooth_velocity hg
  have hEq := SmallBranch.ae_eq_of_coordinates_eq (hg' 0) (hvg 0)
    ((he 0).trans (((reg 0).hasDerivAt).unique h₀))
  exact ⟨hvg, fun m => (reg m).hasDerivAt.congr_deriv
    ((he m).symm.trans (SmallBranch.coordinates_congr (hg' m) (hvg m) hEq))⟩

/-- The first generator rate retains the joint chart regularity of its
base and two input directions in every weighted coordinate. -/
theorem velocity_rate_contDiffOn (F : EinsteinFlow c)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {O : Set P} {n : ℕ}
    {y b v : P → Amp}
    (hy : ∀ p ∈ O, inBall F.gradient.radius (y p) ∧ SmoothEnergy (y p))
    (hb : ∀ p ∈ O, SmoothEnergy (b p)) (hv : ∀ p ∈ O, SmoothEnergy (v p))
    (cy : ∀ m, ContDiffOn ℝ n (coordinates m ∘ y) O)
    (cb : ∀ m, ContDiffOn ℝ n (coordinates m ∘ b) O)
    (cv : ∀ m, ContDiffOn ℝ n (coordinates m ∘ v) O) (m : ℕ) :
    ContDiffOn ℝ n (fun p => coordinates m (vectorField (gradientRate F (y p) (b p) (v p)))) O := by
  obtain ⟨g, hg, cg, dg⟩ := F.gradient.velocity_rate hy hb hv cy cb cv
  apply (cg m).congr
  intro p hp
  let z (h : ℝ) := y p + h • b p
  have hz : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (z h) ∧ SmoothEnergy (z h) :=
    (energy_ray_ball (hy p hp).1 (hb p hp 2)).mono fun h hh =>
      ⟨hh, fun j => x_add ((hy p hp).2 j) (x_smul h (hb p hp j))⟩
  have hz₀ : z 0 = y p := by simp [z]
  have dz (j : ℕ) : HasDerivAt (coordinates j ∘ z) (coordinates j (b p)) 0 := by
    have hd := ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinates j (b p))).const_add (coordinates j (y p))
    simp only [one_smul] at hd
    apply hd.congr_of_eventuallyEq
    exact Eventually.of_forall fun h => by
      change coordinates j (y p + h • b p) = coordinates j (y p) + h • coordinates j (b p)
      rw [coordinates_add ((hy p hp).2 j) (x_smul h (hb p hp j)),
        coordinates_smul h (hb p hp j)]
  have he := ((velocity_first_rate F hz (hb p hp) (hv p hp) dz).2 m).unique
    (dg p hp z hz₀ hz dz m)
  simpa only [hz₀, Function.comp_apply] using he

/-- The weak-slot estimates price the actual Hessian jets. Only the first insertion
followed by another insertion needs an order-one input. -/
theorem gradient_rate_bounds (F : EinsteinFlow c) {M : ℝ} (hM : 0 ≤ M) :
    ∃ r > 0, r ≤ F.gradient.radius ∧ ∃ B ≥ 0, ∃ D ≥ 0,
      ∀ {y a b d v : Amp}, inBall r y → SmoothEnergy y → xNorm 4 y ≤ M →
        SmoothEnergy a → xNorm 3 a ≤ M → SmoothEnergy b → xNorm 3 b ≤ M →
        SmoothEnergy d → xNorm 3 d ≤ M → SmoothEnergy v →
        SmoothEnergy (gradientRate F y a v) ∧
        SmoothEnergy (gradientSecondRate F y a b d v) ∧
        normAmp (gradientRate F y a v) ≤ B * normAmp v ∧
        normAmp (gradientSecondRate F y a b d v) ≤ 2 * B * normAmp v ∧
        SmoothEnergy (vectorField (gradientRate F y a v)) ∧
        normAmp (vectorField (gradientRate F y a v)) ≤ D * xNorm 1 v := by
  let G := F.gradient
  obtain ⟨r, hr, hrG, hUniform⟩ := G.jet_uniform
  obtain ⟨A, hA, hUniform⟩ := hUniform 3
  obtain ⟨B, hB, hZero⟩ := G.jet_word_weak_bound (N := 3) hM hA.le 0
  obtain ⟨D, hD, hOne⟩ := G.jet_word_weak_bound (N := 3) hM hA.le 1
  refine ⟨r, hr, hrG, B, hB, (Fintype.card Axis : ℝ) * D, by positivity, ?_⟩
  intro y a b d v hy hys hy4 ha ha3 hb hb3 hd hd3 hv
  have hyG : inBall G.radius y := ⟨hy.1, hy.2.trans_le hrG⟩
  have hy3 : xNorm 3 y ≤ M := ((lower_X (by decide) (hys 4)).2).trans hy4
  have h2b {u : Amp} (hu : SmoothEnergy u) (hb : xNorm 3 u ≤ M) :
      xNorm 2 u ≤ M := (lower_X (by decide) (hu 3)).2.trans hb
  have hrate (a : Amp) (ha : SmoothEnergy a) (ha3 : xNorm 3 a ≤ M) :
      SmoothEnergy (gradientRate F y a v) ∧ normAmp (gradientRate F y a v) ≤ B * normAmp v := by
    let u : Fin 2 → Amp := ![a,v]
    have hu (i : Fin 2) : SmoothEnergy (u i) := by fin_cases i <;> assumption
    have hu2 (i : Fin 2) (hi : i ≠ 1) : xNorm 2 (u i) ≤ M := by
      fin_cases i
      · exact h2b ha ha3
      · exact (hi rfl).elim
    refine ⟨G.jet_smoothEnergy hyG hys hu, ?_⟩
    have h := hZero (by decide : 2 + 0 ≤ 3) hyG hys hy3 (hUniform y hy) hu 1 hu2 Fin.elim0
    simpa only [gradientRate, u, spatialWord_zero, xNorm_zero_eq_normAmp, Matrix.cons_val_one,
      Matrix.cons_val_zero] using h
  obtain ⟨haSmooth, haBound⟩ := hrate a ha ha3
  obtain ⟨hdSmooth, hdBound⟩ := hrate d hd hd3
  let u : Fin 3 → Amp := ![a,b,v]
  have hu (i : Fin 3) : SmoothEnergy (u i) := by fin_cases i <;> assumption
  have hu2 (i : Fin 3) (hi : i ≠ 2) : xNorm 2 (u i) ≤ M := by
    fin_cases i
    · exact h2b ha ha3
    · exact h2b hb hb3
    · exact (hi rfl).elim
  have habSmooth := G.jet_smoothEnergy hyG hys hu
  have habBound : normAmp (G.jet y u) ≤ B * normAmp v := by
    have h := hZero (by decide : 3 + 0 ≤ 3) hyG hys hy3 (hUniform y hy) hu 2 hu2 Fin.elim0
    have huv : u 2 = v := rfl
    simpa only [huv, spatialWord_zero, xNorm_zero_eq_normAmp] using h
  have hvSmooth := smooth_velocity haSmooth
  refine ⟨haSmooth, fun m => x_add (habSmooth m) (hdSmooth m), haBound, ?_, hvSmooth, ?_⟩
  · calc
      _ ≤ normAmp (G.jet y u) + normAmp (gradientRate F y d v) := by
        simpa only [gradientSecondRate, u, xNorm_zero_eq_normAmp] using
          xNorm_add_le (habSmooth 0) (hdSmooth 0)
      _ ≤ B * normAmp v + B * normAmp v := add_le_add habBound hdBound
      _ = _ := by ring
  · let U : Fin 2 → Amp := ![a,v]
    have hU (i : Fin 2) : SmoothEnergy (U i) := by fin_cases i <;> assumption
    have hU3 (i : Fin 2) (hi : i ≠ 1) : xNorm 3 (U i) ≤ M := by
      fin_cases i
      · exact ha3
      · exact (hi rfl).elim
    have hsp (j : Axis) : xNorm 0 (spatialAxis j (gradientRate F y a v)) ≤ D * xNorm 1 v := by
      have h := hOne (by decide : 2 + 1 ≤ 3) hyG hys hy4 (hUniform y hy) hU 1 hU3
        (Fin.cons j Fin.elim0)
      simpa only [gradientRate, U, spatialWord_cons, spatialWord_zero, Fin.cons_zero,
        xNorm_zero_eq_normAmp, Matrix.cons_val_one, Matrix.cons_val_zero] using h
    rw [← xNorm_zero_eq_normAmp]
    calc
      _ ≤ ∑ j : Axis, xNorm 0 (spatialAxis j (gradientRate F y a v)) :=
        (vectorField_bound_of_spatial 0 (fun j => (spatialAxis_bound 0 j (haSmooth 1)).1)).2
      _ ≤ ∑ _j : Axis, D * xNorm 1 v := Finset.sum_le_sum fun j _ => hsp j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- The outer Hamiltonian multiplier cancels identically in the
physical skew pairing. The bound is only in order-zero energy norms. -/
theorem tested_velocity_bound {v g : Amp} (hv : SmoothEnergy v) (hg : SmoothEnergy g) :
    |(pairAmp (toAmp c v) (toAmp c (vectorField g))).im| ≤
      c.hbar⁻¹ * (normAmp v * normAmp g) := by
  rw [toAmp_pair_vectorField_im, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr c.quantum.le)]
  have hh := pair_bound (amplitude_norm_of_X (hg 2)).1 (amplitude_norm_of_X (hv 2)).1
  rw [mul_comm (normAmp v)]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hh)
    (inv_nonneg.mpr c.quantum.le)

/-- The original endpoint synthesis has precisely the two energy
orders needed for the tested insertions. -/
theorem grazing_powered_endpoint_energy
    {x : Realized c} {w : Field x} {L : ℝ}
    {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
    {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
    (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) (side : Bool)
    {t M R V : ℝ} (ht : t ∈ bumpDates u (date side))
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (high : GrazingTensorHigh (E side) (T.K i) M)
    (infrared : GrazingTensorInfrared (E side) (T.K i) R)
    (coeff : ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ V) :
    let g := grazingEnergySynthesis (E side) (T.K i) ((E side).coefficients t)
    let J := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
    AmpCore c g ∧ toAmp c g =ᵐ[volume] (T.arms i r).axis t ∧
      normAmp g ≤ J * (M + 1) * V * Real.sqrt (T.K i) ∧
      xNorm 1 g ≤ J * (M^2 + M) * V * (T.K i * Real.sqrt (T.K i)) := by
  let Q := (E side).coefficients t
  let z := grazingSynthesisLabel (E side) (T.K i) Q
  let g := grazingEnergySynthesis (E side) (T.K i) Q
  let J := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
  have hK := grazingCarrier_positive site
  have hWindow := (grazingWindow_data T i r site).1 side
  have hAxes := hWindow.2.2.2.2.1
  have hLiteral := (hWindow.2.2.2.2.2.1 t ht).2.2.1
  have hg : g = energyData c z := grazingSynthesis_energy _ _ _
  have htest := (rayDerivative_label c z).core
  have hto : toAmp c g =ᵐ[volume] (T.arms i r).axis t := by
    rw [hg, hLiteral, grazingSynthesis_amplitude]
    exact QG.Scalar.Fields.energy_toAmp_ae c z
  have h := grazingSynthesis_of_tensorBounds (E side) hL hK hM hR hAxes high infrared Q
  change AmpCore c g ∧ toAmp c g =ᵐ[volume] (T.arms i r).axis t ∧ _ ∧ _
  refine ⟨hg ▸ htest, hto, ?_, ?_⟩
  · apply h.2.1.trans
    calc
      J * (M + 1) * Real.sqrt (T.K i) * ‖grazingQuadratureVector Q‖ ≤
        J * (M + 1) * Real.sqrt (T.K i) * V := mul_le_mul_of_nonneg_left coeff (by positivity)
      _ = _ := by ring
  · apply h.2.2.trans
    calc
      J * (M ^ 2 + M) * (T.K i * Real.sqrt (T.K i)) * ‖grazingQuadratureVector Q‖ ≤
        J * (M ^ 2 + M) * (T.K i * Real.sqrt (T.K i)) * V := mul_le_mul_of_nonneg_left coeff (by positivity)
      _ = _ := by ring

/-- The same two-date homogeneous tangent as the signed kernel. The source energy
represents the original fixed laboratory command. -/
def energyFlight (F : EinsteinFlow c) (x : Amp) (s t : ℝ) (v : Amp) : Amp :=
  F.tangent (F.flow x s) v (t - s)

/-- Exact symplectic relocation of a fixed later command across one
actual signed tangent. The inserted energy stays in the original fiber. -/
theorem einstein_pair_relocate (F : EinsteinFlow c)
    {y z v w : Amp} {K K' T T' dt : ℝ}
    (forward : F.TangentInterval K y T) (backward : F.TangentInterval K' z T')
    (ht : 2 * |dt| ≤ T) (ht' : |dt| ≤ T') (hz : F.flow y dt =ᵐ[volume] z)
    (hv : AmpCore c v) (hw : AmpCore c w) :
    (pairAmp (toAmp c v) (toAmp c (F.tangent y w dt))).im =
      (pairAmp (toAmp c (F.tangent z v (-dt))) (toAmp c w)).im := by
  have ht₀ : |dt| ≤ T := by linarith [abs_nonneg dt]
  have hf := ((forward.physical hw).1 dt ht₀).1
  have hs := backward.symplectic (by rwa [abs_neg]) hv hf
  have he := forward.inverse backward ht ht' hz hw.1
  have he' : toAmp c (F.tangent z (F.tangent y w dt) (-dt)) =ᵐ[volume] toAmp c w :=
    he.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
  rw [realFrame_pair_congr EventuallyEq.rfl he'] at hs
  exact hs.symm

/-- Match the direct/inverse product from the two registered singleton
tangents to one physical signed restart on the original earlier input. -/
theorem relativeFlight_eq_energyFlight (F : EinsteinFlow c) (S : History → Tangent)
    {z : Label} {s t K K' T T' : ℝ} {v : Amp}
    (initial : F.TangentInterval K (energyData c z) T)
    (restart : F.TangentInterval K' (F.flow (energyData c z) s) T')
    (hst : |s| + |t - s| ≤ T) (hts : |t - s| ≤ T') (h₂s : 2 * |s| ≤ T')
    (hv : AmpCore c v)
    (matched : ∀ q ∈ ({s, t} : Set ℝ), ∀ a, AmpCore c a →
      (S [(z, q)]).direct (toAmp c a) =ᵐ[volume] toAmp c (F.tangent (energyData c z) a q)) :
    (S [(z, t)]).direct ((S [(z, s)]).inverse (toAmp c v)) =ᵐ[volume]
      toAmp c (energyFlight F (energyData c z) s t v) := by
  have hs : |s| ≤ T := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hst
  have hbackTime : |-s| ≤ T' := by rw [abs_neg]; linarith [abs_nonneg s]
  let u := F.tangent (F.flow (energyData c z) s) v (-s)
  have hu : AmpCore c u := by
    exact ((restart.physical hv).1 (-s) hbackTime).1
  have hreturn : F.tangent (energyData c z) u s =ᵐ[volume] v := by
    have hbase := F.solves_autonomy initial.solved restart.solved hs restart.solved.1.symm
      (b := -s) (by simpa only [add_neg_cancel, abs_zero] using (abs_nonneg s).trans hs) hbackTime
    have hback : F.flow (F.flow (energyData c z) s) (-s) =ᵐ[volume] energyData c z := by
      rw [add_neg_cancel] at hbase
      exact hbase.symm.trans initial.solved.1
    simpa only [neg_neg, u] using restart.inverse initial (t := -s)
      (by rwa [abs_neg]) (by rwa [abs_neg]) hback hv.1
  have hmₛ := matched s (by simp) u hu
  have hmₜ := matched t (by simp) u hu
  have hto {a b : Amp} (h : a =ᵐ[volume] b) : toAmp c a =ᵐ[volume] toAmp c b :=
    h.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
  have hforward := hmₛ.trans (hto hreturn)
  have hinverse := boundedReal_congr (S [(z, s)]).continuous.2
    (((S [(z, s)]).continuous.1.choose_spec _ hu.2).1) hv.2 hforward
  have hinput := hinverse.symm.trans ((S [(z, s)]).onto _ hu.2).2
  have hTransport := boundedReal_congr (S [(z, t)]).continuous.1
    (((S [(z, s)]).continuous.2.choose_spec _ hv.2).1) hu.2 hinput
  have hcomp := initial.compose (a := s) (b := t - s) restart hst hts EventuallyEq.rfl
    hu.1 hreturn hv.1
  rw [show s + (t - s) = t by ring] at hcomp
  exact hTransport.trans (hmₜ.trans (hto hcomp))

/-- Actual signed restarts have both graph bounds on a slab with room
for the signed interval of radius `J` about each used source date. -/
theorem energyFlight_bounds (F : EinsteinFlow c) {d A δ T J : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hJ : 0 < J) (hT : 4 * T < F.time / δ) :
    ∃ r > 0, ∃ A₁ ≥ 0, δ < r → ∀ {x : Amp} {S : Set ℝ},
      SmoothEnergy x → xNorm 6 x ≤ δ →
      (∀ q, |q| ≤ T → xNorm 6 (F.flow x q) ≤ δ) →
      (∀ s ∈ S, |s| + J ≤ T) →
      (∀ s ∈ S, ∀ t ∈ S, |t - s| < J) →
      ∀ s ∈ S, ∀ t ∈ S, ∀ a, SmoothEnergy a →
        SmoothEnergy (energyFlight F x s t a) ∧
        normAmp (energyFlight F x s t a) ≤ A * normAmp a ∧
        xNorm 1 (energyFlight F x s t a) ≤ A₁ * xNorm 1 a := by
  obtain ⟨r, hr, hrG, hUniform⟩ := F.gradient.jet_uniform
  obtain ⟨B, hB, hU⟩ := hUniform 3
  obtain ⟨C, hC, hComm⟩ := F.gradient.linearizedVelocityCommutator_bound 2 hδ.1.le hB.le
  refine ⟨r, hr, EinsteinFlow.TangentWindow.weightedGrowth 1 A C J, ?_, ?_⟩
  · unfold EinsteinFlow.TangentWindow.weightedGrowth
    have := zero_le_one.trans W.bound
    positivity
  intro hδr x S hx hb hg hroom hdist s hs t ht a ha
  let H := W.interval hδ hx hb
  have hsT : |s| ≤ T := by linarith [hroom s hs]
  have htime : T < F.time / δ := by linarith [abs_nonneg s]
  have hJT : 4 * J < F.time / δ := by linarith [hroom s hs, abs_nonneg s]
  have hJtime : J < F.time / δ := by linarith
  have hS := W.at_date hδ hx hb hT hg hsT
  have hxs := (H.solved.2 s (abs_le.mp (hsT.trans htime.le))).2.1
  have hgs (q : ℝ) (hq : |q| ≤ J) : xNorm 6 (F.flow (F.flow x s) q) ≤ δ := by
    have hsq : |s + q| ≤ T := (abs_add_le s q).trans ((add_le_add le_rfl hq).trans (hroom s hs))
    have he := F.solves_autonomy H.solved hS.solved (hsT.trans htime.le) hS.solved.1.symm
      (hsq.trans htime.le) (hq.trans hJtime.le)
    rw [← xNorm_eq_of_ae 6 he]
    exact hg (s + q) hsq
  have hdt := (hdist s hs t ht).trans hJtime
  refine ⟨(hS.equation a ha _ hdt.le).1, hS.bound a ha _ hdt.le, ?_⟩
  apply W.weighted_bound_of_commutator hδ hxs (hg s hsT) hJT hgs hC _ ha _ (hdist s hs t ht)
  intro q hq u hu n hn word
  let y := F.flow (F.flow x s) q
  have hy := (hS.solved.2 q (abs_le.mp (hq.trans hJtime).le)).2.1
  have hy4 := (lower_X (by decide : 4 ≤ 6) (hy 6)).2.trans (hgs q hq.le)
  have hyR : inBall r y := ⟨hy 2, ((lower_X (by decide : 2 ≤ 4) (hy 4)).2.trans hy4).trans_lt hδr⟩
  exact hComm ⟨hyR.1, hyR.2.trans_le hrG⟩ hy hu hy4 (hU y hyR) (by omega) word

/-- Contract one or two actual gradient-jet insertions. Homogeneous
propagation uses order zero except before the inner insertion. -/
theorem grazing_tested_insertions (F : EinsteinFlow c)
    {x earlier later : Amp} {v w vw : ℝ → Amp} {S : Set ℝ}
    {s q₁ q₂ t K E₀ E₁ E₂ A A₁ B D : ℝ}
    (hs : s ∈ S) (h₁ : q₁ ∈ S) (h₂ : q₂ ∈ S) (ht : t ∈ S)
    (hK : 0 ≤ K) (hE₂ : 0 ≤ E₂)
    (hA : 0 ≤ A) (hA₁ : 0 ≤ A₁) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (early : SmoothEnergy earlier) (late : SmoothEnergy later)
    (early₀ : normAmp earlier ≤ E₀ * Real.sqrt K)
    (early₁ : xNorm 1 earlier ≤ E₁ * (K * Real.sqrt K))
    (late₀ : normAmp later ≤ E₂ * Real.sqrt K)
    (flight : ∀ s t, s ∈ S → t ∈ S → ∀ a, SmoothEnergy a →
      SmoothEnergy (energyFlight F x s t a) ∧
      normAmp (energyFlight F x s t a) ≤ A * normAmp a ∧
      xNorm 1 (energyFlight F x s t a) ≤ A₁ * xNorm 1 a)
    (rates : ∀ q ∈ S, ∀ a, SmoothEnergy a →
      let Y := F.flow x q
      let g := gradientRate F Y (v q) a
      let g' := gradientRate F Y (w q) a
      let g₂ := gradientSecondRate F Y (v q) (w q) (vw q) a
      SmoothEnergy g ∧ SmoothEnergy g₂ ∧ normAmp g ≤ B * normAmp a ∧
      normAmp g₂ ≤ 2 * B * normAmp a ∧ SmoothEnergy (vectorField g') ∧
      normAmp (vectorField g') ≤ D * xNorm 1 a) :
    let Z₁ := energyFlight F x s q₁ earlier
    let Z₂ := energyFlight F x s q₂ earlier
    let W₂ := energyFlight F x t q₂ later
    let g := gradientRate F (F.flow x q₂) (v q₂)
    let g₂ := gradientSecondRate F (F.flow x q₂) (v q₂) (w q₂) (vw q₂)
    let Z₁' := energyFlight F x q₁ q₂ (vectorField (gradientRate F (F.flow x q₁) (w q₁) Z₁))
    |(pairAmp (toAmp c W₂) (toAmp c (vectorField (g Z₂)))).im| ≤
        (c.hbar⁻¹ * (A * E₂) * (B * A * E₀)) * K ∧
      |(pairAmp (toAmp c W₂) (toAmp c (vectorField (g₂ Z₂)))).im| ≤
        (c.hbar⁻¹ * (A * E₂) * (2 * B * A * E₀)) * K ∧
      |(pairAmp (toAmp c W₂) (toAmp c (vectorField (g Z₁')))).im| ≤
        (c.hbar⁻¹ * (A * E₂) * (B * A * D * A₁ * E₁)) * K^2 := by
  let R := Real.sqrt K
  let Z₁ := energyFlight F x s q₁ earlier
  let Z₂ := energyFlight F x s q₂ earlier
  let W₂ := energyFlight F x t q₂ later
  let G := gradientRate F (F.flow x q₂) (v q₂)
  let G₂ := gradientSecondRate F (F.flow x q₂) (v q₂) (w q₂) (vw q₂)
  let V₁ := vectorField (gradientRate F (F.flow x q₁) (w q₁) Z₁)
  let Z₁' := energyFlight F x q₁ q₂ V₁
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hℏ : 0 ≤ c.hbar⁻¹ := inv_nonneg.mpr c.quantum.le
  have hZ₁ := flight s q₁ hs h₁ earlier early
  have hZ₂ := flight s q₂ hs h₂ earlier early
  have hW₂ := flight t q₂ ht h₂ later late
  have hRate₁ := rates q₁ h₁ Z₁ hZ₁.1
  have hRate₂ := rates q₂ h₂ Z₂ hZ₂.1
  have hPre := flight q₁ q₂ h₁ h₂ V₁ hRate₁.2.2.2.2.1
  have hRatePre := rates q₂ h₂ Z₁' hPre.1
  have hW : normAmp W₂ ≤ A * E₂ * R := by
    calc
      _ ≤ A * normAmp later := hW₂.2.1
      _ ≤ A * (E₂ * R) := mul_le_mul_of_nonneg_left late₀ hA
      _ = _ := by ring
  have hZ : normAmp Z₂ ≤ A * E₀ * R := by
    calc
      _ ≤ A * normAmp earlier := hZ₂.2.1
      _ ≤ A * (E₀ * R) := mul_le_mul_of_nonneg_left early₀ hA
      _ = _ := by ring
  have hInner : normAmp V₁ ≤ D * (A₁ * (E₁ * (K * R))) :=
    hRate₁.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left
      (hZ₁.2.2.trans (mul_le_mul_of_nonneg_left early₁ hA₁)) hD)
  have hPre' : normAmp Z₁' ≤ A * (D * (A₁ * (E₁ * (K * R)))) :=
    hPre.2.1.trans (mul_le_mul_of_nonneg_left hInner hA)
  have hSq : R^2 = K := Real.sq_sqrt hK
  change |(pairAmp (toAmp c W₂) (toAmp c (vectorField (G Z₂)))).im| ≤ _ ∧
    |(pairAmp (toAmp c W₂) (toAmp c (vectorField (G₂ Z₂)))).im| ≤ _ ∧
    |(pairAmp (toAmp c W₂) (toAmp c (vectorField (G Z₁')))).im| ≤ _
  refine ⟨?_, ?_, ?_⟩
  · apply (tested_velocity_bound hW₂.1 hRate₂.1).trans
    calc
      _ ≤ c.hbar⁻¹ * ((A * E₂ * R) * (B * (A * E₀ * R))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hW (hRate₂.2.2.1.trans (mul_le_mul_of_nonneg_left hZ hB))
            (Real.sqrt_nonneg _) (by positivity)) hℏ
      _ = _ := by linear_combination (c.hbar⁻¹ * (A * E₂) * (B * A * E₀)) * hSq
  · apply (tested_velocity_bound hW₂.1 hRate₂.2.1).trans
    calc
      _ ≤ c.hbar⁻¹ * ((A * E₂ * R) * (2 * B * (A * E₀ * R))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hW (hRate₂.2.2.2.1.trans (mul_le_mul_of_nonneg_left hZ (by positivity)))
            (Real.sqrt_nonneg _) (by positivity)) hℏ
      _ = _ := by linear_combination (c.hbar⁻¹ * (A * E₂) * (2 * B * A * E₀)) * hSq
  · apply (tested_velocity_bound hW₂.1 hRatePre.1).trans
    calc
      _ ≤ c.hbar⁻¹ * ((A * E₂ * R) * (B * (A * (D * (A₁ * (E₁ * (K * R))))))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hW (hRatePre.2.2.1.trans (mul_le_mul_of_nonneg_left hPre' hB))
            (Real.sqrt_nonneg _) (by positivity)) hℏ
      _ = _ := by linear_combination (c.hbar⁻¹ * (A * E₂) * (B * A * D * A₁ * E₁) * K) * hSq

end QG.Scalar.Laboratory.PilotGrazingFlightInsertions
