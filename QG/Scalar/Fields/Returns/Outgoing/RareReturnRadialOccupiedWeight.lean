import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
import QG.Scalar.Fields.Occupation.LocalizerSum

/-! Relative bounds on each occupied slice of the installed radial commutator. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering QG.Spectral Recognition Canonical LogMass

open private rareReturn_countSlice rareReturn_countSlice_sq rareReturn_countSlice_wave
  rareReturn_countSlice_norm from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialCountSmoothing
open private rareReturn_bandSymbol rareReturn_bandSymbol_bb from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialLowerWeight
open private energy_wave gate_apply_energy from QG.Scalar.Scattering.LowerClock.LowerClockGate

variable {c : Constants} {x : Realized c} {ϑ : Cutoff}
variable {B q : ℝ}

private theorem rareReturn_weight_commutes_cut (hq : 0 ≤ q) {S : Set ℝ} (hS : MeasurableSet S)
    (u : x.H.E) :
    rareReturn_lowerWeight x B q (x.F.energy.P S u) = x.F.energy.P S (rareReturn_lowerWeight x B q u) := by
  rw [rareReturn_lowerWeight, ← boundedInd x.F.energy hS,
    boundedMul x.F.energy (rareReturn_bandSymbol_bb B hq) (indBB hS),
    boundedMul x.F.energy (indBB hS) (rareReturn_bandSymbol_bb B hq), mul_comm]

private theorem rareReturn_slice_commutes_cut {S : Set ℝ} (hS : MeasurableSet S)
    (n : ℕ) (u : x.H.E) :
    rareReturn_countSlice n (x.F.energy.P S u) = x.F.energy.P S (rareReturn_countSlice n u) := by
  apply wave_extensionality x.F
  intro m
  filter_upwards [rareReturn_countSlice_wave n m (x.F.energy.P S u),
    energy_wave x hS m u, rareReturn_countSlice_wave n m u,
    energy_wave x hS m (rareReturn_countSlice n u)] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄, h₃]
  by_cases hm : m = n <;> simp [hm]

private theorem rareReturn_weight_cutGraph {S : Set ℝ} (hS : MeasurableSet S)
    {u w : x.H.E} (hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w) :
    Graph (x.F.energy.mult (radialFockEnergySymbol 0 q))
      (x.F.energy.P S u) (x.F.energy.P S w) := by
  rw [← boundedInd x.F.energy hS]
  exact boundedPreserves (radialFockEnergySymbol_measurable 0 q) (indBB hS) hw

private theorem rareReturn_radial_small_commutator (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    {u w z : x.H.E} (hz : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (T.op u) z)
    {n : ℕ} (hn : n < 2) :
    rareReturn_countSlice n (z - T.op w) = 0 := by
  apply Boson.wave_eq_zero x.F
  intro m
  by_cases hm : m = n
  · subst m
    let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
    have hneg := S.wave_smul n (-1 : ℂ) (T.op w)
    rw [neg_one_smul] at hneg
    filter_upwards [rareReturn_countSlice_wave n n (z - T.op w),
      (fock_energy_graph_wave x.F (radialFockEnergySymbol_measurable 0 q) _ _).mp hz n,
      T.wave_small hn u, T.wave_small hn w, S.wave_add n z (- T.op w), hneg] with k h₁ h₂ h₃ h₄ h₅ h₆
    change x.F.wave n _ k = 0
    rw [h₁, ite_eq_left rfl, sub_eq_add_neg]
    change S.wave n (z + -T.op w) k = 0
    rw [h₅]
    change x.F.wave n z k + x.F.wave n (-T.op w) k = 0
    change x.F.wave n (-T.op w) k = (-1 : ℂ) • x.F.wave n (T.op w) k at h₆
    simp only [h₂, h₆, h₃, h₄, Pi.zero_apply, smul_zero, add_zero]
  · filter_upwards [rareReturn_countSlice_wave n m (z - T.op w)] with k hk
    exact hk.trans (ite_eq_right hm)

/-- The band-compressed radial commutator keeps the full exponential
gain on each occupation, relative to the homogeneous input weight. -/
theorem rareReturn_totalRadial_weight_slices
    (T : Carrier x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    (hscreen : OccupationRadialRestScreen x ϑ (fun n => some ((2 : ℝ)^(-(n : ℝ)))))
    {D : ℝ} (hD : 0 ≤ D) (hcut : ∀ t, |ϑ.value t| ≤ D) (hq : 0 ≤ q)
    (n : ℕ) (v : x.H.E) :
    let W := rareReturn_lowerWeight x B q
    let L := LowerClock.totalRadial T B
    ‖rareReturn_countSlice n ((W * L - L * W) v)‖ ≤
      radialEnergyCommuteSchurBound none D q * (1/2 : ℝ)^n * ‖rareReturn_countSlice n (W v)‖ := by
  intro W L
  let P := LowerClock.low x B
  let u := P v
  let w := W u
  have hw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) u w :=
    rareReturn_lowerWeight_graph hq (LowerClock.low_boundedEnergy B v)
  obtain ⟨z, hz, _⟩ := occupationRadial_energy_graph T hscreen hD hcut
    (by norm_num : (0 : ℝ) ≤ 0) q hw
  have hzw : Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (P (T.op u)) (P z) :=
    rareReturn_weight_cutGraph measurableSet_Ioo hz
  have hWL : W (L v) = P z :=
    graphUnique (rareReturn_lowerWeight_graph hq (LowerClock.low_boundedEnergy B (T.op u))) hzw
  have hw' : w = P (W v) := rareReturn_weight_commutes_cut hq measurableSet_Ioo v
  have he : (W * L - L * W) v = P (z - T.op w) := by
    change W (L v) - P (T.op (P (W v))) = _
    rw [hWL, ← hw', map_sub]
  have hcomm (v : x.H.E) : rareReturn_countSlice n (P v) = P (rareReturn_countSlice n v) :=
    rareReturn_slice_commutes_cut measurableSet_Ioo n v
  have hP (a : x.H.E) : ‖P a‖ ≤ ‖a‖ := (fromSpectral x.F.energy).toEvents.contract measurableSet_Ioo a
  have hC := radialEnergyCommuteSchurBound_nonneg (width := none) trivial hD q
  rw [he, hcomm]
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hs := rareReturn_radialRelativeCommutator_sector T hscreen hD hcut
      (by norm_num : (0 : ℝ) ≤ 0) q hw hz m
    have hn' : radialEnergyCommuteSchurBound (some ((2 : ℝ)^(-((2+m : ℕ) : ℝ)))) D q =
        radialEnergyCommuteSchurBound none D q * (1/2 : ℝ)^(2+m) := by
      simp only [radialEnergyCommuteSchurBound, Option.getD_some, Option.getD_none, mul_one,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
      ring
    have hs' : ‖rareReturn_countSlice (2+m) (z - T.op w)‖ ≤
        radialEnergyCommuteSchurBound none D q * (1/2 : ℝ)^(2+m) * ‖rareReturn_countSlice (2+m) w‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, rareReturn_countSlice_sq, rareReturn_countSlice_sq, ← hn']
      exact hs
    exact (hP _).trans (hs'.trans (mul_le_mul_of_nonneg_left
      (by rw [hw', hcomm]; exact hP _) (by positivity)))
  · rw [rareReturn_radial_small_commutator T hz (w := w) (lt_of_not_ge hn), map_zero, norm_zero]
    positivity

end QG.Scalar.Fields
