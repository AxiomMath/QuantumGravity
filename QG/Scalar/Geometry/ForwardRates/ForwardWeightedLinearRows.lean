import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePairAtOrder
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedSignedPath

/-! Conjugate the spatial commutator bound into the forward energy rows. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private rawPrincipal rawPrincipal_row symmetricPrincipal symmetricPrincipal_coefficients
  weighted_profile_spatial weighted_equation_at_order from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedRatePairAtOrder
open private radial_toEnergy_toAmp from QG.Scalar.Geometry.Radial.Regularity.RadialHighPhaseLimit
open private smoothEnergy_congr from QG.Scalar.Geometry.Spacetime.Restart
open private radial_spatial_sqrt_weight from QG.Scalar.Geometry.Radial.Evolution.RadialLinearWeighted

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

private abbrev weight (A : Canonical.BH.Continuation g J) (t : ℝ) {m : ℕ}
    (i : RadialEnergySlot m) (x : Space3) :=
  Real.sqrt (radialPrincipalWeight A t x i.1.2 i.2)

private theorem raw_profile_energy_congr {u w : Amp} (h : u =ᵐ[volume] w)
    {m : ℕ} (i : RadialEnergySlot m) : rawRadialProfile u i = rawRadialProfile w i := by
  obtain ⟨hq,hp⟩ := RegularSlices.fields_congr h
  rcases i with ⟨⟨l,c⟩,q⟩
  cases q <;> simp only [rawRadialProfile,hq,hp]

private theorem raw_profile_field {m : ℕ} (u : Amp) (i : RadialEnergySlot m) :
    rawRadialProfile u i = spatialDerivative (radialPhysicalField u i.1.2 i.2) (List.ofFn i.1.1.2) := by
  rcases i with ⟨⟨l,c⟩,q⟩
  cases q <;> rfl

/-- The physical symmetrizer preserves the linear remainder at the supplied order
budget. This is the spatial contribution to the forced row equation.
The time derivative of the symmetrizer enters separately. -/
theorem radial_forward_weighted_linear_remainder_at_order
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {m : ℕ} {B : ℝ} (hB : 0 ≤ B) : ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ u, SmoothEnergy u →
      (∀ c q (l : List Axis), l.length ≤ m → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm m u ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField (radialSignedGenerator A t u) c q) l -
          radialFrozenPhysicalRow A t u c q l) →
      ∀ M : RadialEnergySlot m → PhysicalL2 →L[ℝ] PhysicalL2,
      (∀ i f, ⇑(M i f) =ᵐ[volume] fun x => weight A t i x * f x) →
      let U (i : RadialEnergySlot m) (x : Space3) := weight A t i x * rawRadialProfile u i x
      (∀ i, ContDiff ℝ 1 (U i) ∧ ∀ k, MemLp (partialD (U i) k) 2 volume) ∧
      ∃ Q : RadialEnergySlot m → PhysicalL2,
        (∀ i, ‖Q i‖ ≤ C * xNorm m u) ∧
        ∀ i, ⇑(M i (radialRawProfileCLM i (coordinates m (radialSignedGenerator A t u)))) =ᵐ[volume]
          fun x => Q i x + ∑ k, ∑ j, symmetricPrincipal A t k x i j * partialD (U j) k x := by
  obtain ⟨μ,hμ,H,_,hWeights⟩ := radial_principal_weight_margins_on_compact A hK
  obtain ⟨D₀,hD₀,hJets⟩ := radial_principal_coefficient_jets_on_compact A hK
  obtain ⟨D₁,hD₁,_,_,hCoeff⟩ := symmetricPrincipal_coefficients A hK m
  let D := max D₁ (max (Real.sqrt H) (D₀ / (2 * Real.sqrt μ)))
  have hD : 0 ≤ D := hD₁.trans (le_max_left _ _)
  let C := D * B + (Fintype.card Axis : ℝ) * (Fintype.card (RadialEnergySlot m) : ℝ) * D ^ 2 * 2
  refine ⟨C,by dsimp only [C]; positivity,fun t ht u hu hLow M hM => ?_⟩
  intro U
  let v := toAmp units u
  have hv₀ : toEnergy units v =ᵐ[volume] u := radial_toEnergy_toAmp u
  have hv : SmoothEnergy (toEnergy units v) := (smoothEnergy_congr hv₀).mpr hu
  have hN : xNorm m (toEnergy units v) = xNorm m u := xNorm_eq_of_ae _ hv₀
  have hU (i : RadialEnergySlot m) : radialSymmetrizedProfile A t v i = U i := by
    change (fun x => weight A t i x * rawRadialProfile (toEnergy units v) i x) = U i
    rw [raw_profile_energy_congr hv₀]
  have hH (i : RadialEnergySlot m) : ContDiff ℝ 1 (weight A t i) ∧
      (∀ x, ‖weight A t i x‖ ≤ D) ∧ ∀ k x, ‖partialD (weight A t i) k x‖ ≤ D := by
    obtain ⟨hS,hB₁,hB₂⟩ := radial_spatial_sqrt_weight hμ hD₀
      ((hJets t ht).2 i.1.2 i.2) (fun x => hWeights t ht x i.1.2 i.2)
    exact ⟨hS,fun x => (hB₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun k x => (hB₂ k x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  refine ⟨fun i => by simpa only [hU] using weighted_profile_spatial A t v hv hH i, ?_⟩
  have hG := (radial_signed_generator_spec A t hu).1
  let V (i : RadialEnergySlot m) := M i (radialRawProfileCLM i (coordinates m (radialSignedGenerator A t u)))
  choose R hR hEq using fun i : RadialEnergySlot m =>
    hLow i.1.2 i.2 (List.ofFn i.1.1.2) (by
      simpa only [List.length_ofFn] using Nat.le_of_lt_succ i.1.1.1.isLt)
  have hP (i : RadialEnergySlot m) (x : Space3) :
      (∑ k, ∑ j, rawPrincipal A t k x i j *
        partialD (rawRadialProfile (toEnergy units v) j) k x) =
        radialFrozenPhysicalRow A t u i.1.2 i.2 (List.ofFn i.1.1.2) x := by
    rw [show rawRadialProfile (toEnergy units v) = (fun j : RadialEnergySlot m =>
      spatialDerivative (radialPhysicalField u j.1.2 j.2) (List.ofFn j.1.1.2)) from
      funext fun j => (raw_profile_energy_congr hv₀ j).trans (raw_profile_field u j)]
    rcases i with ⟨⟨l,c⟩,q⟩
    rw [rawPrincipal_row]
    cases q <;> rfl
  have hV (i : RadialEnergySlot m) : ⇑(V i) =ᵐ[volume] fun x =>
      weight A t i x * (R i x + ∑ k, ∑ j, rawPrincipal A t k x i j *
        partialD (rawRadialProfile (toEnergy units v) j) k x) := by
    filter_upwards [hM i (radialRawProfileCLM i (coordinates m (radialSignedGenerator A t u))),
      radial_raw_profile_clm_ae hG i, hEq i] with x h₁ h₂ h₃
    rw [show V i x = _ from h₁, h₂, raw_profile_field, hP]
    rw [show R i x = _ from h₃]
    simp only [Pi.sub_apply,sub_add_cancel]
  obtain ⟨Q,hEqQ,hBound⟩ := weighted_equation_at_order A t v hv R V hD
    (fun i => by simpa only [hN] using hR i) hV (fun x c q => hμ.le.trans (hWeights t ht x c q).1) hH
    (fun k i j => ⟨(hCoeff t ht k i j).1.continuous,fun x =>
      ((hCoeff t ht k i j).2.1 x).trans (le_max_left _ _)⟩)
  exact ⟨Q,fun i => by simpa only [hN] using hBound i,fun i => by simpa only [hU] using hEqQ i⟩

/-- The physical symmetrizer preserves the order-three linear remainder
budget. This is the spatial contribution to the forced row equation.
The time derivative of the symmetrizer enters separately. -/
theorem radial_forward_weighted_linear_remainder
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {B : ℝ} (hB : 0 ≤ B)
    (hLow : ∀ t ∈ K, ∀ u, SmoothEnergy u →
      ∀ c q (l : List Axis), l.length ≤ 3 → ∃ R : PhysicalL2, ‖R‖ ≤ B * xNorm 3 u ∧
        ⇑R =ᵐ[volume] spatialDerivative (radialPhysicalField (radialSignedGenerator A t u) c q) l -
          radialFrozenPhysicalRow A t u c q l) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ K, ∀ u, SmoothEnergy u →
      ∀ M : RadialEnergySlot 3 → PhysicalL2 →L[ℝ] PhysicalL2,
      (∀ i f, ⇑(M i f) =ᵐ[volume] fun x => weight A t i x * f x) →
      let U (i : RadialEnergySlot 3) (x : Space3) := weight A t i x * rawRadialProfile u i x
      (∀ i, ContDiff ℝ 1 (U i) ∧ ∀ k, MemLp (partialD (U i) k) 2 volume) ∧
      ∃ Q : RadialEnergySlot 3 → PhysicalL2,
        (∀ i, ‖Q i‖ ≤ C * xNorm 3 u) ∧
        ∀ i, ⇑(M i (radialRawProfileCLM i (coordinates 3 (radialSignedGenerator A t u)))) =ᵐ[volume]
          fun x => Q i x + ∑ k, ∑ j, symmetricPrincipal A t k x i j * partialD (U j) k x := by
  obtain ⟨C,hC,hLinear⟩ := radial_forward_weighted_linear_remainder_at_order A hK (m := 3) hB
  exact ⟨C,hC,fun t ht u hu => hLinear t ht u hu (hLow t ht u hu)⟩

end QG.Scalar.Geometry.Dirichlet
