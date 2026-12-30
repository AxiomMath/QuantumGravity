import QG.Scalar.Geometry.Radial.Evolution.RadialLinearPhaseTime

/-! Supply the selected stationary direction uniformly from the actual graph,
and use the resulting variation on a separately constructed signed path. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.Composite QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

/-- The native Hamiltonian generator on the literal affine ray of the
selected stationary solve at the fixed date. -/
def radialAffineGenerator (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (z : ℝ) (x : Space3) :=
  let y := A.y t + z • w
  let a := A.solve t y
  Hamiltonian.generator units (Energy.data y) (Energy.potentials a) (1 + a.2.1) a.2.2 x

def radialAffineScalarRate (A : Canonical.BH.Continuation g J) (t : ℝ) (w : Amp)
    (a : Option Axis) (z : ℝ) : Function3 :=
  match a with
  | none => fun x => (radialAffineGenerator A t w z x).pi
  | some k => partialD (fun x => (radialAffineGenerator A t w z x).phi) k

/-- The ordinary spatial L² readouts of the phase rate against the affine
native generator. Tensor slots use the physical TT projection. -/
structure RadialAffinePhaseRate (A : Canonical.BH.Continuation g J) (t : ℝ)
    (w : Amp) (F : Phase) : Prop where
  scalar : ∀ (a : Option Axis) (N : Function3) (hN : MemLp N 2 volume),
    (∀ x, HasDerivAt (fun z => radialAffineScalarRate A t w a z x) (N x) 0) →
    radialLinearWord F sc a [] (by simp) = hN.toLp N
  momentum : ∀ (N : Axis → Axis → Function3) (hN : ∀ p q, SpatialLpJets 2 6 (N p q)),
    (∀ p q x, HasDerivAt (fun z => units.kappa * (radialAffineGenerator A t w z x).momentum p q)
      (N p q x) 0) →
    radialTensorMomentumCLM [] (by simp) F = spatialTT.starProjection
      (spatialTensorL2 (fun x => Matrix.of fun p q => N p q x) (fun p q => (hN p q).value))
  gradient : ∀ (a : Axis) (N : Metric3) (hN : ∀ i j, MemLp (fun x => N x i j) 2 volume),
    (∀ i j x, HasDerivAt (fun z =>
      partialD (fun y => units.kappa⁻¹ * (radialAffineGenerator A t w z y).metric i j) a x)
      (N x i j) 0) →
    ∀ p q, radialLinearWord F (tt p q) (some a) [] (by simp) =
      (spatialTT.starProjection (spatialTensorL2 N hN)) (p,q)

/-- The physical rate depends on the date and free direction alone. -/
theorem radial_selected_phase_rate_iff_affine
    {A : Canonical.BH.Continuation g J} {K : Set ℝ} {C : ℝ}
    (r : SelectedScalarDirection A K C) (F : Phase) :
    RadialSelectedPhaseRate r F ↔ RadialAffinePhaseRate A r.t r.w F := by
  constructor <;> intro h <;> exact ⟨h.scalar, h.momentum, h.gradient⟩

/-- A single compact-date bound supplies the actual stationary direction
for every spatially smooth free direction. -/
theorem radial_selected_direction_on_compact (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ (w : Amp), SmoothEnergy w →
      ∃ r : SelectedScalarDirection A K C, r.t = t ∧ r.w = w := by
  obtain ⟨C, hC, hRay⟩ := continuation_selected_constraint_ray A hK
  refine ⟨C, hC, fun t ht w hw => ?_⟩
  obtain ⟨v, hv, hJet, _⟩ := hRay t ht w hw
  exact ⟨⟨t, ht, w, hw, v, hv, hJet⟩, rfl, rfl⟩

/-- On a fixed signed slab the order-six variation constants work for
every smooth signed path that solves the affine phase equation. -/
theorem radial_variation_on_of_affine_phase_rates (A : Canonical.BH.Continuation g J)
    (d T : ℝ) :
    ∃ m > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∀ (w : ℝ → Amp) (F : ℝ → Phase),
      (∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
        HasDerivAt (fun t => coordinates 6 (toEnergy units (w t))) (F s) s ∧
        RadialAffinePhaseRate A (d+s) (toEnergy units (w s)) (F s)) →
      Nonempty (RadialVariationOn A d T m M L w) := by
  obtain ⟨C, hC, hDirections⟩ := radial_selected_direction_on_compact A
    (K := Icc (d-T) (d+T)) isCompact_Icc
  obtain ⟨E, hE, hTime⟩ := radial_centre_sqrt_weight_time_coefficient_on_compact A
    (K := Icc (d-T) (d+T)) isCompact_Icc
  obtain ⟨m, hm, M, hM, L, hL, hVariation⟩ :=
    radial_variation_on_of_selected_rates A d T hC hE
      (fun t ht i => hTime t ht i.1.2 i.2)
  refine ⟨m, hm, M, hM, L, hL, fun w F hRate => ?_⟩
  apply hVariation w F (radial_linear_profile_time_of_phase A d T w F
    (fun s hs => (hRate s hs).1) (fun s hs => (hRate s hs).2.1))
  intro s hs
  have ht : d+s ∈ Icc (d-T) (d+T) :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨r, hr, hw⟩ := hDirections (d+s) ht _ (hRate s hs).1
  refine ⟨r, hr, hw, (radial_selected_phase_rate_iff_affine r (F s)).mpr ?_⟩
  rw [hr, hw]
  exact (hRate s hs).2.2

/-- A separately constructed smooth signed solution and the original
forward annular pairing identify and bound both installed quadratures. -/
theorem compact_inverse_prior_orderSix_of_affine_backward_solution
    (A : Canonical.BH.Continuation g J) (p : Prior) (n : ℕ) {K : Set ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hCover : ∀ a ∈ K, |a-p.date| ≤ T)
    (forward : ℝ → Amp → Amp)
    (hForward : ∀ a ∈ K, ∀ b, Annular b → Amplitude (forward a b) ∧
      ∀ c, Annular c → HasDerivAt
        (fun z => ell units c (A.flow a p.date (ray (A.y a) b z)))
        (2 * (pairAmp (forward a b) c).im) 0)
    (hBackward : ∀ a ∈ K, ∀ j : Fin (p.count n),
      ∀ f ∈ ({p.e j, Complex.I • p.e j} : Set Amp),
        ∃ (w : ℝ → Amp) (F : ℝ → Phase),
          (∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy units (w s)) ∧
            HasDerivAt (fun t => coordinates 6 (toEnergy units (w t))) (F s) s ∧
            RadialAffinePhaseRate A (p.date+s) (toEnergy units (w s)) (F s)) ∧
          w 0 =ᵐ[volume] f ∧ Amplitude (w (a-p.date)) ∧
          ∀ b, Annular b → (pairAmp (w (a-p.date)) b).im = (pairAmp f (forward a b)).im) :
    ∃ B ≥ (0 : ℝ), ∀ a ∈ K, ∀ j : Fin (p.count n),
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ∧
      SmoothEnergy (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (p.e j))) ≤ B ∧
      xNorm 6 (toEnergy units ((A.tangent a p.date).inverse (Complex.I • p.e j))) ≤ B := by
  obtain ⟨m, hm, M, hM, L, hL, hVariation⟩ :=
    radial_variation_on_of_affine_phase_rates A p.date T
  apply compact_inverse_prior_orderSix_of_radial_equation A p n hT hm hM hL hCover
    forward hForward
  intro a ha j f hf
  obtain ⟨w, F, hRate, hInitial, hAmplitude, hPair⟩ := hBackward a ha j f hf
  exact ⟨w, hVariation w F hRate, hInitial, hAmplitude,
    (hRate (a-p.date) (abs_le.mp (hCover a ha))).1, hPair⟩

end QG.Scalar.Geometry.Dirichlet
