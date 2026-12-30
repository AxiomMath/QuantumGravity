import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSignedSum
import QG.Scalar.Scattering.Radial.OccupationRadialPhase

/-! The free energy difference on an original seven-leg occupation row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition Scattering

/-- The first leg on each side is the outside-pair leg. The unchanged
occupation is the same measured momentum and spin list on both sides. -/
abbrev ResponseCalibrationRowModes (k l m : ℕ) :=
  (Modes (1+l) × Modes (1+k)) × Modes m

def responseCalibrationRowMeasure (k l m : ℕ) : Measure (ResponseCalibrationRowModes k l m) :=
  ((dm (1+l)).prod (dm (1+k))).prod (dm m)

/-- Free energy after the conjugation from unit momenta. The radius divides
all the momenta, including the common spectators. -/
def responseCalibrationRowEnergySymbol (D : ℝ) : ℝ → ℂ :=
  (Icc 0 D).indicator fun e => (e : ℂ)

theorem responseCalibration_rowEnergySymbol_borel {D : ℝ} (hD : 0 ≤ D) :
    IsBoundedBorel (responseCalibrationRowEnergySymbol D) := by
  refine ⟨Complex.continuous_ofReal.measurable.indicator measurableSet_Icc, D, fun e => ?_⟩
  by_cases he : e ∈ Icc 0 D
  · rw [responseCalibrationRowEnergySymbol, indicator_of_mem he,
      Complex.norm_real, Real.norm_of_nonneg he.1]
    exact he.2
  · rw [responseCalibrationRowEnergySymbol, indicator_of_notMem he, norm_zero]
    exact hD

def responseCalibrationRowEnergy {H : Hilbert} (S : Sectors H) (c : Constants) (r D : ℝ) : Op H :=
  (S.fock (c.hbar/r)).energy.bounded (responseCalibrationRowEnergySymbol D)

/-- The free spectral projection onto the same full energy cut at either end. -/
def responseCalibrationRowCut {H : Hilbert} (S : Sectors H) (c : Constants) (r D : ℝ) : Op H :=
  (S.fock (c.hbar/r)).energy.P (Icc 0 D)

theorem responseCalibration_rowEnergy_adjoint {H : Hilbert} (S : Sectors H) (c : Constants)
    (r : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    (responseCalibrationRowEnergy S c r D).adjoint = responseCalibrationRowEnergy S c r D := by
  rw [responseCalibrationRowEnergy, boundedAdj _ (responseCalibration_rowEnergySymbol_borel hD)]
  congr 1
  funext e
  by_cases he : e ∈ Icc 0 D <;> simp [responseCalibrationRowEnergySymbol, he]

theorem responseCalibration_rowEnergy_raw {H : Hilbert} (S : Sectors H) (c : Constants)
    (r : ℝ) {D : ℝ} (hD : 0 ≤ D) (a m : ℕ) (v : H.E) :
    ∀ᵐ p : Modes a × Modes m ∂(dm a).prod (dm m),
      raw (S.wave (a+m) (responseCalibrationRowEnergy S c r D v)) p.1 p.2 =
        responseCalibrationRowEnergySymbol D ((freeTotal (c.hbar/r) (Removal.join p.1 p.2).1).1) *
          raw (S.wave (a+m) v) p.1 p.2 := by
  have hw := fock_energy_bounded_wave (S.fock (c.hbar/r))
    (responseCalibration_rowEnergySymbol_borel hD) (a+m) v
  have hp := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (a+m))))
      (ν := (Measure.count : Measure (Spins (a+m))))).ae hw
  filter_upwards [(join_preserving a m).quasiMeasurePreserving.ae hp] with p hp
  change S.wave (a+m) (responseCalibrationRowEnergy S c r D v) (Removal.join p.1 p.2).1 =
    responseCalibrationRowEnergySymbol D ((freeTotal (c.hbar/r) (Removal.join p.1 p.2).1).1) •
      S.wave (a+m) v (Removal.join p.1 p.2).1 at hp
  simp only [raw, congrFun hp, Pi.smul_apply, smul_eq_mul]
  ring

/-- Energy of the full original column after separating its active legs. -/
def responseCalibrationEndpointEnergy {a m : ℕ} (c : Constants) (r : ℝ)
    (p : Modes a) (z : Modes m) : ℝ :=
  (freeTotal (c.hbar/r) (Removal.join p z).1).1

theorem responseCalibration_rowCut_raw {H : Hilbert} (S : Sectors H) (c : Constants)
    (r D : ℝ) (a m : ℕ) (v : H.E) :
    ∀ᵐ p : Modes a × Modes m ∂(dm a).prod (dm m),
      raw (S.wave (a+m) (responseCalibrationRowCut S c r D v)) p.1 p.2 =
        if responseCalibrationEndpointEnergy c r p.1 p.2 ∈ Icc 0 D then raw (S.wave (a+m) v) p.1 p.2 else 0 := by
  let F := S.fock (c.hbar/r)
  have hw := F.particles (Prod.fst ⁻¹' Icc (0 : ℝ) D) (measurable_fst measurableSet_Icc) (a+m) v
  rw [← F.totalEnergy (Icc (0 : ℝ) D) measurableSet_Icc] at hw
  have hp := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Shell (a+m))))
    (ν := (Measure.count : Measure (Spins (a+m))))).ae hw
  filter_upwards [(join_preserving a m).quasiMeasurePreserving.ae hp] with p hp
  change S.wave (a+m) (responseCalibrationRowCut S c r D v) (Removal.join p.1 p.2).1 =
    @ite _ (responseCalibrationEndpointEnergy c r p.1 p.2 ∈ Icc 0 D) (Classical.propDecidable _)
      (S.wave (a+m) v (Removal.join p.1 p.2).1) 0 at hp
  by_cases h : responseCalibrationEndpointEnergy c r p.1 p.2 ∈ Icc 0 D
  · simp only [ite_eq_left h] at hp ⊢
    simp only [raw, congrFun hp]
  · simp only [ite_eq_right h] at hp ⊢
    simp [raw, congrFun hp]

/-- Sort the five middle slots by their original outgoing and incoming
occupations, keeping the two outside slots in front of their endpoints. -/
def responseCalibrationRowMomentums {k l m : ℕ}
    (ω : Fin l ⊕ Fin k ≃ Fin 5) (p : ResponseCalibrationRowModes k l m) :
    ResponseCalibrationSevenSlots → Space3
  | .inl j => if j = 0 then p.1.1.1 0 else p.1.2.1 0
  | .inr i => Sum.elim (fun u => p.1.1.1 (Fin.natAdd 1 u)) (fun v => p.1.2.1 (Fin.natAdd 1 v)) (ω.symm i)

def responseCalibrationRowSigns {k l : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) :
    ResponseCalibrationSevenSlots → Bool
  | .inl j => decide (j = 0)
  | .inr i => Sum.elim (fun _ => true) (fun _ => false) (ω.symm i)

private theorem responseCalibration_endpointEnergy_add {a m : ℕ} (c : Constants) (r : ℝ)
    (p : Modes a) (z : Modes m) :
    responseCalibrationEndpointEnergy c r p z =
      (∑ i, c.hbar/r * ‖p.1 i‖) + ∑ i, c.hbar/r * ‖z.1 i‖ := by
  simp only [responseCalibrationEndpointEnergy, freeTotal_time, Removal.join, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]

/-- The common spectator contribution drops from the actual full free energy
on each end. Its cancellation leaves exactly the seven signed incident marks. -/
theorem responseCalibration_rowEnergy_difference (c : Constants) {r : ℝ} (hr : r ≠ 0)
    {k l m : ℕ} (ω : Fin l ⊕ Fin k ≃ Fin 5) (p : ResponseCalibrationRowModes k l m) :
    r * (responseCalibrationEndpointEnergy c r p.1.1 p.2 -
      responseCalibrationEndpointEnergy c r p.1.2 p.2) =
      ∑ place : ResponseCalibrationSevenSlots, ∏ i : ResponseCalibrationSevenSlots,
        responseCalibrationEnergyMark c
          (responseCalibrationSevenMark (responseCalibrationRowSigns ω) place i)
          (responseCalibrationRowMomentums ω p i) := by
  rw [responseCalibration_sevenMarks_sum, responseCalibration_endpointEnergy_add,
    responseCalibration_endpointEnergy_add, add_sub_add_right_eq_sub, mul_sub,
    Finset.mul_sum, Finset.mul_sum, Fintype.sum_sum_type]
  have hscale (q : Space3) : r * (c.hbar / r * ‖q‖) = c.hbar * ‖q‖ := by field_simp
  simp_rw [hscale]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_two]
  have hmiddle : (∑ i : Fin 5, if responseCalibrationRowSigns ω (.inr i) then
      c.hbar * ‖responseCalibrationRowMomentums ω p (.inr i)‖ else
      -(c.hbar * ‖responseCalibrationRowMomentums ω p (.inr i)‖)) =
        (∑ j : Fin l, c.hbar * ‖p.1.1.1 (Fin.natAdd 1 j)‖) - ∑ j : Fin k, c.hbar * ‖p.1.2.1 (Fin.natAdd 1 j)‖ := by
    rw [← Fintype.sum_equiv ω (fun j => if responseCalibrationRowSigns ω (.inr (ω j)) then
      c.hbar * ‖responseCalibrationRowMomentums ω p (.inr (ω j))‖ else
      -(c.hbar * ‖responseCalibrationRowMomentums ω p (.inr (ω j))‖)) _ (fun _ => rfl),
      Fintype.sum_sum_type]
    simp [responseCalibrationRowSigns, responseCalibrationRowMomentums, sub_eq_add_neg]
  rw [hmiddle]
  norm_num [responseCalibrationRowSigns, responseCalibrationRowMomentums]
  have hzero (a : ℕ) : Fin.castAdd a (0 : Fin 1) = 0 := Fin.ext rfl
  simp only [hzero]
  ring

end QG.Scalar.Fields
