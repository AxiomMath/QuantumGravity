import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionNorm
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionCapped

/-! Uniform slab and boundary prices and their transfer through count capping. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries QG.Scalar.Integration.RegisteredConversionGate
open QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesBlocks
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
  {a : ℝ} {ha : 0 < a} {B : ℝ} {first : ℕ}

/-- The exact installed-block norm premise of the signed conversion shell. -/
def SharpSpeciesBlockNorm (D : PairDyads) (c : Constants) (s : Schedule) (stage : ℕ → ℕ)
    {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert) (B : ℝ) (first : ℕ) (C₀ M : ℝ) : Prop :=
  ∀ᶠ d : ℝ in atTop, ∀ j,
    ((rareReturn_outerDyadicSlab B j ∩ Iic (2 * (M*d))).Nonempty →
      ‖Kslab D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ)) ∧
    ((rareReturn_outerDyadicBoundaryWindow B j ∩ Iic (2 * (M*d))).Nonempty →
      ‖Kfull D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ) ∧
      ‖Kdiag D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ))

/-- A single price works for every occupied slab and boundary window, with
the same first dyad, slab indices, cutoff, schedule and conversion scale. -/
theorem sharp_position_block_norm (L : ℕ → Op completedHilbert) (hB : 0 < B)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hGate : SharpSpeciesGateNorm D c stage ha L first C) :
    ∃ C₀ ≥ 0, SharpSpeciesBlockNorm D c s stage ha L B first C₀ M := by
  let R := max B (4*M)
  let F := C * (4*R/c.mass) ^ (1 / 16 : ℝ)
  have hR : 0 < R := hB.trans_le (le_max_left B (4*M))
  have hMass := mass_pos c
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  refine ⟨8*F, by positivity, ?_⟩
  unfold SharpSpeciesBlockNorm
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with d hd
  have hd₀ : 0 ≤ d := zero_le_one.trans hd
  have hU : 0 ≤ R*d := mul_nonneg hR.le hd₀
  have hPow : 0 ≤ d ^ (1 / 16 : ℝ) := Real.rpow_nonneg hd₀ _
  have hBound {A : Set ℝ} (hA : MeasurableSet A) (hAu : A ⊆ Iic (R*d)) (stop : ℕ) :
      ‖compression D c s stage ha L A first stop‖ ≤ 4 * F * d ^ (1 / 16 : ℝ) := by
    have hScale : 4 * (R*d) / c.mass = (4*R/c.mass) * d := by ring
    have h := sharp_position_compression_norm D c s stage ha L first stop hC hU hGate hA hAu
    rw [hScale, Real.mul_rpow (by positivity) hd₀] at h
    simpa only [F, mul_assoc] using h
  have hOnce : 4 * F * d ^ (1 / 16 : ℝ) ≤ 8 * F * d ^ (1 / 16 : ℝ) := by
    gcongr
    norm_num
  have hSlab := rareReturn_outerDyadicSlab_laws hB
  have hWindow := rareReturn_outerDyadicBoundaryWindow_laws hB
  intro j
  refine ⟨?_, ?_⟩
  · intro hMeet
    have hSub : rareReturn_outerDyadicSlab B j ⊆ Iic (R*d) := by
      by_cases hj : j = 0
      · subst j
        intro e he
        exact he.le.trans ((le_max_left B (4*M)).trans (le_mul_of_one_le_right hR.le hd))
      · apply (hSlab.2.2.2 j hj hMeet).trans
        apply Iic_subset_Iic.mpr
        calc
          2 * (2 * (M*d)) = (4*M)*d := by ring
          _ ≤ R*d := mul_le_mul_of_nonneg_right (le_max_right B (4*M)) hd₀
    exact (hBound (hSlab.1 j) hSub (last c B first j)).trans hOnce
  · intro hMeet
    have hSub : rareReturn_outerDyadicBoundaryWindow B j ⊆ Iic (R*d) := by
      apply (hWindow.2.2.2 j hMeet).trans
      apply Iic_subset_Iic.mpr
      have hPrice : (3/2) * (2 * (M*d)) ≤ (4*M)*d := by
        nlinarith only [mul_nonneg hM.le hd₀]
      exact hPrice.trans (mul_le_mul_of_nonneg_right (le_max_right B (4*M)) hd₀)
    have hLeft := hBound ((hWindow.1 j).inter (hSlab.1 j))
      (inter_subset_left.trans hSub) (last c B first j)
    have hRight := hBound ((hWindow.1 j).inter (hSlab.1 (j+1)))
      (inter_subset_left.trans hSub) (last c B first j)
    refine ⟨(hBound (hWindow.1 j) hSub (last c B first j)).trans hOnce, ?_⟩
    unfold Kdiag
    exact (norm_add_le _ _).trans ((add_le_add hLeft hRight).trans_eq (by ring))

/-- The original position family and any self-adjoint replacement agreeing
after the gate have identical shell norm premises. -/
theorem sharp_position_block_norm_gate_congr
    (A C : ∀ j, Op (bandSpace c (speciesBand c j)))
    (hA : ∀ j, IsSelfAdjoint (A j)) (hC : ∀ j, IsSelfAdjoint (C j))
    (hGate : ∀ j ≥ first, let P := gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
      speciesLift c A j * P = speciesLift c C j * P) (C₀ M : ℝ) :
    SharpSpeciesBlockNorm D c s stage ha (speciesLift c A) B first C₀ M ↔
      SharpSpeciesBlockNorm D c s stage ha (speciesLift c C) B first C₀ M := by
  obtain ⟨_, hEq⟩ := sharp_position_installed_gate_congr (D := D) (s := s) (ha := ha)
    (B := B) (V := 1) A C hA hC hGate
  unfold SharpSpeciesBlockNorm
  simp only [(hEq _).1, (hEq _).2.1, (hEq _).2.2]

/-- The finite-count position supplier and the original gated cost produce
an installation on the same signed unitary with both shell premises. -/
theorem sharp_position_capped_block_supplier {V : Unitary completedHilbert completedHilbert}
    (A : ∀ j, Op (bandSpace c (speciesBand c j))) (hA : ∀ j, IsSelfAdjoint (A j))
    (hInstalled : Installed D c s stage ha (speciesLift c A) B first V) (hB : 0 < B)
    {bPos C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hNorm : SharpSpeciesGateNorm D c stage ha (speciesLift c A) first C)
    (hCount : ∀ j ≥ first, ∀ v : completedHilbert.E, InRegion (base c) (speciesBand c j) v →
      finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ v →
        finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ (speciesLift c A j v))
    (hEnergy : ∀ j ≥ first, ∀ t (v : completedHilbert.E), InRegion (base c) (speciesBand c j) v →
      finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ v →
      (base c).F.energy.P (Iic t) v = v →
        (base c).F.energy.P (Iic (t+bPos)) (speciesLift c A j v) = speciesLift c A j v) :
    ∃ A' : ∀ j, Op (bandSpace c (speciesBand c j)), ∃ C₀ ≥ 0,
      (∀ j, IsSelfAdjoint (A' j)) ∧
      Installed D c s stage ha (speciesLift c A') B first V ∧
      SharpSpeciesPositionEnergy A' first bPos ∧
      SharpSpeciesBlockNorm D c s stage ha (speciesLift c A') B first C₀ M := by
  obtain ⟨A', hA', hEnergy', hGate⟩ := sharp_position_capped_supplier A hA hCount hEnergy
  have hSame (j : ℕ) (hj : first ≤ j) :=
    hGate j hj ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
  have hInstalled' :=
    (sharp_position_installed_gate_congr A A' hA hA' hSame).1.mp hInstalled
  obtain ⟨C₀, hC₀, hBlocks⟩ := sharp_position_block_norm
    (D := D) (s := s) (ha := ha) (stage := stage) (speciesLift c A) hB hC hM hNorm
  have hBlocks' := (sharp_position_block_norm_gate_congr A A' hA hA' hSame C₀ M).mp hBlocks
  exact ⟨A', C₀, hC₀, hA', hInstalled', hEnergy', hBlocks'⟩

end QG.Scalar.Dynamics.Radiation
