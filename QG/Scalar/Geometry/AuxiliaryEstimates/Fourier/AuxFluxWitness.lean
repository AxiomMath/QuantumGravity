import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxLinearWitness

/-! The eight-slot divergence-source inverse and its canonical price. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal ComplexConjugate

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

abbrev FluxModes := Axis → AuxiliarySlot → ℤ → Space3 → ℂ

def divergenceModes (Q : ℝ) (F : FluxModes) (j : AuxiliarySlot) (l : ℤ) (k : Space3) : ℂ :=
  ∑ i, auxModeMultiplier Q i l k * F i j l k

def fluxSourceMass (F : FluxModes) (l : ℤ) (k : Space3) : ℂ :=
  ∑ i, tupleSourceMass (F i) l k

theorem divergenceModes_measurable (Q : ℝ) {F : FluxModes}
    (hF : ∀ i j l, Measurable (F i j l)) (j : AuxiliarySlot) (l : ℤ) :
    Measurable (divergenceModes Q F j l) := by
  unfold divergenceModes auxModeMultiplier
  fun_prop

private theorem auxModeMultiplier_neg_conj (Q : ℝ) (i : Axis) (l : ℤ) (k : Space3) :
    auxModeMultiplier Q i (-l) (-k) = conj (auxModeMultiplier Q i l k) := by
  simp only [auxModeMultiplier, PiLp.neg_apply, Int.cast_neg, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  ring

theorem divergenceModes_conj (Q : ℝ) {F : FluxModes}
    (hF : ∀ i j l, ∀ᵐ k ∂volume, F i j (-l) (-k) = star (F i j l k))
    (j : AuxiliarySlot) (l : ℤ) :
    ∀ᵐ k ∂volume, divergenceModes Q F j (-l) (-k) = star (divergenceModes Q F j l k) := by
  filter_upwards [ae_all_iff.mpr (fun i => hF i j l)] with k hk
  simp only [divergenceModes, auxModeMultiplier_neg_conj, Complex.star_def, map_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hk i]; rfl

theorem fluxSourceMass_measurable {F : FluxModes} (hF : ∀ i j l, Measurable (F i j l))
    (l : ℤ) : Measurable (fluxSourceMass F l) := by
  unfold fluxSourceMass
  exact Finset.measurable_sum _ fun i _ => tupleSourceMass_measurable (hF i) l

private theorem norm_fluxSourceMass (F : FluxModes) (l : ℤ) (k : Space3) :
    ‖fluxSourceMass F l k‖ = ∑ i, ‖tupleSourceMass (F i) l k‖ := by
  have hm (i : Axis) : 0 ≤ ‖F i (false, none) l k‖ + (∑ a : Axis, ‖F i (false, some a) l k‖) +
      ‖F i (true, none) l k‖ + (∑ a : Axis, ‖F i (true, some a) l k‖) := by positivity
  unfold fluxSourceMass tupleSourceMass
  simp only [symbolTupleOf, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hm i)]
  exact Finset.sum_congr rfl fun i _ => (abs_of_nonneg (hm i)).symm

theorem divergenceModes_mass_bound (Q : ℝ) (F : FluxModes) (l : ℤ) (k : Space3) :
    ‖tupleSourceMass (divergenceModes Q F) l k‖ ≤
      ‖shiftedFrequency Q l k‖ * ‖fluxSourceMass F l k‖ := by
  have hd (j : AuxiliarySlot) : ‖divergenceModes Q F j l k‖ ≤
      ∑ i, ‖shiftedFrequency Q l k‖ * ‖F i j l k‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_auxModeMultiplier_le _ _ _ _) (norm_nonneg _)
  rw [norm_fluxSourceMass, Finset.mul_sum]
  simp only [tupleSourceMass, symbolTupleOf, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  have he (i : Axis) :
      |‖F i (false, none) l k‖ + (∑ a : Axis, ‖F i (false, some a) l k‖) +
      ‖F i (true, none) l k‖ + (∑ a : Axis, ‖F i (true, some a) l k‖)| =
      ‖F i (false, none) l k‖ + (∑ a : Axis, ‖F i (false, some a) l k‖) +
      ‖F i (true, none) l k‖ + (∑ a : Axis, ‖F i (true, some a) l k‖) := abs_of_nonneg (by positivity)
  simp_rw [he, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i a => ‖shiftedFrequency Q l k‖ * ‖F i (false, some a) l k‖),
    Finset.sum_comm (f := fun i a => ‖shiftedFrequency Q l k‖ * ‖F i (true, some a) l k‖)]
  gcongr
  all_goals exact hd _

theorem divergenceSolveModes_bound (c : Constants) (Q : ℝ) (F : FluxModes)
    (j : AuxiliarySlot) (l : ℤ) (k : Space3) :
    ‖valueSolveModes c Q (divergenceModes Q F) j l k‖ ≤ vacuumInverseConstant c *
      (‖shiftedFrequency Q l k‖⁻¹ * ‖fluxSourceMass F l k‖) := by
  have hC : 0 ≤ vacuumInverseConstant c := by unfold vacuumInverseConstant; positivity
  let r := ‖shiftedFrequency Q l k‖
  have hmul : (r^2)⁻¹ * r = r⁻¹ := by
    by_cases hr : r = 0
    · simp [hr]
    · field_simp
  refine (valueSolveModes_bound c Q (divergenceModes Q F) j l k).trans ?_
  calc
    _ ≤ vacuumInverseConstant c * ((r^2)⁻¹ * (r * ‖fluxSourceMass F l k‖)) := by
      gcongr
      exact divergenceModes_mass_bound Q F l k
    _ = _ := by rw [← mul_assoc (r^2)⁻¹, hmul]

/-- A divergence flux with a weighted L¹+L² budget gives the canonical
price for the actual flat inverse densities. -/
theorem divergenceSolveModes_auxPrice {c : Constants} {s : ℕ} {Q δ : ℝ} {F : FluxModes}
    (hF : ∀ i j l, Measurable (F i j l))
    (hsym : ∀ i j l, ∀ᵐ k ∂volume, F i j (-l) (-k) = star (F i j l k))
    (hbudget :
      let M₂ := eLpNorm (nearInverse 1) 2 volume
      let A₁ := modeSourceNorm s 1 (fluxSourceMass F)
      let A₂ := modeSourceNorm s 2 (fluxSourceMass F)
      ENNReal.ofReal (vacuumInverseConstant c) * ((A₁ + M₂ * A₂) + 3 * (A₁ + A₂)) ≤ ENNReal.ofReal δ) :
    auxPrice Q s (reconstructedAux Q (valueSolveModes c Q (divergenceModes Q F))) δ := by
  have hmeas := divergenceModes_measurable Q hF
  have hb (j : AuxiliarySlot) (l : ℤ) :
      AEStronglyMeasurable (valueSolveModes c Q (divergenceModes Q F) j l) volume :=
    (valueSolveModes_measurable c Q hmeas j l).aestronglyMeasurable
  have hC : 0 ≤ vacuumInverseConstant c := by unfold vacuumInverseConstant; positivity
  refine auxPrice_reconstructedAux hb (valueSolveModes_conj (divergenceModes_conj Q hsym)) (fun j => ?_)
  exact (mode_divergence_source_inverse (hb j)
    (fun l => (fluxSourceMass_measurable hF l).aestronglyMeasurable) hC
    (fun l => Eventually.of_forall (divergenceSolveModes_bound c Q F j l))).trans hbudget

end QG.Scalar.Geometry.AuxiliaryPrice
