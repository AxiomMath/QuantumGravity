import QG.Scalar.Fields.Transfers.MovingOrderedWaitTaylorExterior
import QG.Scalar.Fields.Transfers.MovingOrderedWaitMeasuredGates

/-! The exact mass subtraction for the selected physical Taylor exterior. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Scattering Canonical.CellRegion QG.Spectral QG.Recognition
open private fockCoordinates from QG.Scalar.Scattering.Radial.OccupationRadialPhase
open private chi_low chi_high from QG.Scalar.Scattering.AnnularFrames.CellAnnularDyadic

/-- The selected height-one hard cap, flat through one and zero from two. -/
def movingOrderedWaitHardCapProfile (s : ℝ) : ℝ := Real.smoothTransition (2-s)

private theorem movingOrderedWaitHardCapProfile_measurable : Measurable movingOrderedWaitHardCapProfile :=
  Real.smoothTransition.continuous.measurable.comp (measurable_id.const_sub 2)

private theorem movingOrderedWaitHardCapProfile_bounds (s : ℝ) :
    movingOrderedWaitHardCapProfile s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private theorem movingOrderedWaitHardCapProfile_zero (s : ℝ) (hs : 2 ≤ s) :
    movingOrderedWaitHardCapProfile s = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hs)

/-- The selected mass profile has the literal `5/8` and `7/4` inner
collar in physical energy, relative to the dyadic scale. -/
theorem movingOrderedWaitTaylorMassProfile_support (c : Constants) {a : ℝ} (ha : 0 < a) {s : ℝ}
    (hs : movingOrderedWaitTaylorMassProfile c a s ≠ 0) : s ∈ Ioo (5/8*(c.mass*a)) (7/4*(c.mass*a)) := by
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hχ : AnnularFrame.chi (s/c.mass/a) ≠ 0 := by
    intro h
    exact hs (by rw [movingOrderedWaitTaylorMassProfile,h,zero_div])
  have hlo : 5/8 < s/c.mass/a := lt_of_not_ge fun h => hχ (chi_low h)
  have hhi : s/c.mass/a < 7/4 := lt_of_not_ge fun h => hχ (chi_high h)
  rw [div_div] at hlo hhi
  exact ⟨(lt_div_iff₀ (mul_pos hc ha)).mp hlo, (div_lt_iff₀ (mul_pos hc ha)).mp hhi⟩

/-- The measured upper subtraction is supported in the original dyad
for each sufficiently small physical active fraction. Both sides have
zero transfer and the gate height is uniform across all occupations. -/
theorem movingOrderedWaitTaylorMassGate_spec {c : Constants} (x : Realized c) (i : ℕ) {a σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hστ : σ ≤ c.mass*a/16)
    {cut : Space3 → ℝ} (hcut : Measurable cut) :
    let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
      movingOrderedWaitHardCapProfile
    let P := trialSoftEnergyProjection x a i
    IsSelfAdjoint D ∧ ‖D‖ ≤ 2/a ∧ P*D = D ∧ D*P = D ∧ TrialTransferUp x.F.energy D 0 := by
  intro D P
  have hscale : 0 < scale i := by unfold scale; positivity
  have hc : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  refine movingOrderedWaitMassGate_spec x i σ hcut (movingOrderedWaitTaylorMassProfile_measurable c a)
    movingOrderedWaitHardCapProfile_measurable (movingOrderedWaitTaylorMassProfile_bound c ha)
    movingOrderedWaitHardCapProfile_bounds hσ (fun _ => movingOrderedWaitTaylorMassProfile_support c ha)
    movingOrderedWaitHardCapProfile_zero ?_
  intro s hs
  obtain ⟨hlo,hhi⟩ := hs
  change s ∈ Icc (c.mass*a*(scale i)/2) (2*(c.mass*a)*(scale i))
  have hpositive : 0 < c.mass*a*scale i := mul_pos (mul_pos hc ha) hscale
  have hσ' := mul_le_mul_of_nonneg_left hστ hscale.le
  constructor <;> nlinarith

/-- The literal absent-upper-leg projection. It constrains measured
upper hard energy and acts on the otherwise unchanged Fock carrier. -/
def movingOrderedWaitAbsentUpper {c : Constants} (x : Realized c) {cut : Space3 → ℝ}
    (hcut : Measurable cut) : Op x.H :=
  ((sharpAdditiveObservable (movingUpperEnergyWeight c.hbar cut)
    (movingUpperEnergyWeight_measurable c.hbar hcut)).spectral (fockCoordinates x.F)).P {0}

/-- Suppressing measured upper energy recovers exactly the unsubtracted
mass profile. This is a strong operator equality, without restricting
the number of complementary spectators. -/
theorem movingOrderedWaitTaylorMassGate_absentUpper {c : Constants} (x : Realized c) (i : ℕ) {a σ : ℝ}
    (ha : 0 < a) {cut : Space3 → ℝ} (hcut : Measurable cut) :
    let P := movingOrderedWaitAbsentUpper x hcut
    let D := movingOrderedWaitMassGate x i σ hcut (movingOrderedWaitTaylorMassProfile c a)
      movingOrderedWaitHardCapProfile
    D * P = x.F.energy.bounded (fun t => (movingOrderedWaitTaylorMassProfile c a (t/scale i) : ℂ)) * P := by
  intro P D
  let f (t : ℝ) := (movingOrderedWaitTaylorMassProfile c a (t/scale i) : ℂ)
  have hf : IsBoundedBorel f := ⟨((movingOrderedWaitTaylorMassProfile_measurable c a).comp
    (measurable_id.div_const _)).complex_ofReal,2/a,fun t => by
      rw [show f t = (_ : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
      exact movingOrderedWaitTaylorMassProfile_bound c ha _⟩
  let S := fockCoordinates x.F
  let W := sharpAdditiveObservable (movingUpperEnergyWeight c.hbar cut)
    (movingUpperEnergyWeight_measurable c.hbar hcut)
  have hP : P = (W.spectral S).bounded (ind ({0} : Set ℝ)) :=
    (boundedInd _ (measurableSet_singleton 0)).symm
  apply ContinuousLinearMap.ext
  intro v
  change D (P v) = x.F.energy.bounded f (P v)
  apply S.ext
  intro n
  filter_upwards [movingMassGate_wave S c.hbar (scale i) σ hcut
    (movingOrderedWaitTaylorMassProfile_measurable c a) movingOrderedWaitHardCapProfile_measurable
    (movingOrderedWaitTaylorMassProfile_bound c ha) movingOrderedWaitHardCapProfile_bounds n (P v),
    W.spectral_bounded S (indBB (measurableSet_singleton 0)) n v,
    fock_energy_bounded_wave x.F hf n (P v)] with p hD h₁ hE
  change x.F.wave n (D (P v)) p = _ at hD
  change x.F.wave n (D (P v)) p = x.F.wave n (x.F.energy.bounded f (P v)) p
  rw [hD,hE]
  rw [← hP] at h₁
  change x.F.wave n (P v) p = _ at h₁
  change _ • x.F.wave n (P v) p = _
  rw [h₁]
  by_cases hp : W.value n p = 0
  · change (∑ j, movingUpperEnergyWeight c.hbar cut (p j)) = 0 at hp
    rw [hp, movingMassGateSymbol, sub_zero, sub_self, mul_zero, add_zero]
  · have hz : W.value n p ∉ ({0} : Set ℝ) := hp
    simp only [ind, indicator_of_notMem hz, zero_smul, smul_zero]

end QG.Scalar.Fields
