import QG.Scalar.Geometry.Dirichlet.FieldResidual
import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigAuxNorm

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open Matrix QG.Geometry.Hamiltonian

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

open scoped ENNReal

open private jetRateEntry from QG.Scalar.Geometry.Dirichlet.RateContraction
open private baseDensityRates_zero_free from QG.Scalar.Geometry.Dirichlet.FlatRate
open private vacuumValues flatMetric from QG.Scalar.Geometry.Dirichlet.PerturbNearby
open private value_coords_shift from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigRead
open private rimShell_sum_norm from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfigTestNorm

def flightFrameAuxJet : AuxiliaryJetSpace →L[ℝ] Jet := by
  let F (u : AuxiliaryJetSpace) := (valuesOfJet u).coords
  have hZero : F 0 = 0 := by
    ext <;> simp [F, valuesOfJet, DensityValues.coords, Matrix.of_apply]
  have hAffine (u v : AuxiliaryJetSpace) (t : ℝ) :
      F (u + t • v) = F u + t • F v := by
    let H₀ : DensityValues := ⟨0, 0, 0⟩
    have hH₀ : H₀.coords = 0 := rfl
    have h := congrArg DensityValues.coords (valuesOfJet_shiftBy (H := H₀) u v 1 t)
    simpa only [F, one_smul, value_coords_shift, hH₀, zero_add] using h
  let L : AuxiliaryJetSpace →ₗ[ℝ] ValueCoordinates := by
    refine ⟨⟨F, ?_⟩, ?_⟩
    · intro u v
      simpa only [one_smul] using hAffine u v 1
    · intro t u
      simpa only [zero_add, hZero, RingHom.id_apply] using hAffine 0 u t
  exact L.toContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun i => (jetRateEntry i).toContinuousLinearMap)

theorem flight_frame_aux_jet (u : AuxiliaryJetSpace) :
    flightFrameAuxJet u = ((valuesOfJet u).coords,(ratesOfJet u).entry) := by
  rfl

theorem flight_frame_aux_direction (c : Constants) (w : Aux) (x : Space3) :
    ((baseDensityValues c 0 w x).coords - flatValues.coords,
      (baseDensityRates c 0 w x).entry) = flightFrameAuxJet (auxiliaryJetAt w x) := by
  have hFlat : baseDensityValues c 0 0 x = flatValues := by
    rw [vacuumValues]
    change DensityValues.mk _ 0 0 = DensityValues.mk _ 0 0
    exact congrArg (fun G => DensityValues.mk G 0 0) flatMetric
  have hShift : baseDensityValues c 0 w x =
      (baseDensityValues c 0 0 x).shiftBy (densityValuesDirection w x) 1 := by
    simpa only [baseDensityValues, one_smul, zero_add] using
      densityValues_affine c (Energy.data (0 : Amp)) 0 w 1 x
  rw [flight_frame_aux_jet, valuesOfJet_at, ratesOfJet_at, hShift, hFlat,
    value_coords_shift, one_smul, add_sub_cancel_left, baseDensityRates_zero_free]

theorem flight_frame_aux_slots :
    ∃ C ≥ (1:ℝ), ∀ (d : TestAux), compactAux d →
    let a := testAux d
    let q := fun x => ∑ i : AuxiliarySlot, ‖auxiliarySlot a i x‖
    let r := fun x => ∑ i : AuxiliarySlot, ∑ k, ‖partialD (auxiliarySlot a i) k x‖
    MemLp q 6 volume ∧ lpNorm q 6 volume ≤ C * dirichlet a ∧
    MemLp r 2 volume ∧ lpNorm r 2 volume ≤ C * dirichlet a := by
  let C₁ : ℝ := (Fintype.card AuxiliarySlot : ℝ) * (3 * compactSobolevConstant)
  let C₂ : ℝ := Fintype.card (AuxiliarySlot × Axis)
  let C := max 1 (max C₁ C₂)
  have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro d hd a q r
  have ha : QG.ScalarModel.variation a := hd
  let V (i : AuxiliarySlot) := auxiliarySlot a i
  let D (i : AuxiliarySlot × Axis) := partialD (V i.1) i.2
  have hV (i : AuxiliarySlot) := auxField_sobolev ha (auxiliarySlot_mem a i)
  have hD (i : AuxiliarySlot × Axis) :=
    auxField_partialD_le_dirichlet ha (auxiliarySlot_mem a i.1) i.2
  obtain ⟨hVM, hVB⟩ := rimShell_sum_norm (f := V) (by norm_num : (1 : ℝ≥0∞) ≤ 6)
    (fun i => (hV i).1)
  obtain ⟨hDM, hDB⟩ := rimShell_sum_norm (f := D) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (fun i => compact_partialD_memLp ((ha _ (auxiliarySlot_mem a i.1)).2 1)
      (ha _ (auxiliarySlot_mem a i.1)).1 2 i.2)
  have hr : (fun x => ∑ i : AuxiliarySlot × Axis, ‖D i x‖) = r := by
    funext x
    exact Fintype.sum_prod_type _
  rw [hr] at hDM hDB
  have hDir : 0 ≤ dirichlet a := Real.sqrt_nonneg _
  refine ⟨hVM, hVB.trans ?_, hDM, hDB.trans ?_⟩
  · calc
      _ ≤ ∑ _i : AuxiliarySlot, (3 * compactSobolevConstant) * dirichlet a :=
        Finset.sum_le_sum fun i _ => (hV i).2
      _ = C₁ * dirichlet a := by simp [C₁, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hDir
  · calc
      _ ≤ ∑ _i : AuxiliarySlot × Axis, dirichlet a := Finset.sum_le_sum fun i _ => hD i
      _ = C₂ * dirichlet a := by simp [C₂]
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₂ hDir

end QG.Scalar.Fields
