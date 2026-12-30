import QG.Scalar.Scattering.Shifts.HardShiftEnergyBand
import QG.Scalar.Scattering.Shifts.SoftShiftTravel

/-! Uniform jitter bounds for the shifted invariant mass and the incoming
two-body chart on the lower-clock hard mask. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private travelLeg restLeg_eq_travelInput travel_same_spatial travel_same_spatial_mass
  travel_opposite_norm travel_mass_bounds from QG.Scalar.Scattering.Shifts.SoftShiftTravel

private theorem late_shifted_energy_lip (c : Constants) (k : Shell 3) (i : Fin 2)
    (b b' : ℝ) :
    |(shifted c k i b).1 - (shifted c k i b').1| ≤ radius k * |b - b'| := by
  have hl : 1 ≤ logFactor c k := by unfold logFactor; linarith [abs_nonneg (Real.log (scale c k))]
  have hlpos : 0 < logFactor c k := zero_lt_one.trans_le hl
  have hr : 0 ≤ radius k := norm_nonneg _
  rw [show (shifted c k i b).1 - (shifted c k i b').1 =
      radius k * (b - b') / logFactor c k by simp only [Canonical.HardShift.shifted]; ring,
    abs_div, abs_mul, abs_of_nonneg hr, abs_of_pos hlpos]
  exact (div_le_iff₀ hlpos).mpr (le_mul_of_one_le_right (mul_nonneg hr (abs_nonneg _)) hl)

private theorem late_shifted_on_mask (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (i : Fin 2) {b : ℝ} (hb : |b| < 1/2) :
    let P := shifted c k i b
    P ∈ futureCone ∧ radius k ≤ invariantMass P ∧ P.1 ≤ 2 * energy k := by
  let P := shifted c k i b
  have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk)
  have hr : 0 ≤ radius k := norm_nonneg _
  have hrE := hardShiftMask_radius_le c hB hsmall hk hm
  have hgap := hardShiftMask_energyGap c hB hsmall hk hm
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hardShift_energy_displacement c k i hb.le)
  have hmargin : radius k < P.1 - ‖P.2‖ := by
    change radius k < (shifted c k i b).1 - ‖(total k).2‖
    linarith only [hgap, hlo, hr]
  have hP : P ∈ futureCone := by
    change ‖P.2‖ < P.1
    linarith only [hmargin, hr]
  exact ⟨hP, hmargin.le.trans (travel_mass_bounds P hP).1, by linarith only [hhi, hrE, he]⟩

/-- Along the open jitter interval the invariant mass changes at most
linearly, uniformly in the lower scale and in both emitting legs. -/
theorem late_shifted_mass_lip (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (i : Fin 2) {b b' : ℝ}
    (hb : |b| < 1/2) (hb' : |b'| < 1/2) :
    |invariantMass (shifted c k i b) - invariantMass (shifted c k i b')| ≤
      4 * energy k * |b - b'| := by
  let P := shifted c k i b'
  let S := shifted c k i b
  obtain ⟨hP, hmass, hEP⟩ : P ∈ futureCone ∧ radius k ≤ invariantMass P ∧
    P.1 ≤ 2 * energy k := late_shifted_on_mask c hB hsmall hk hm i hb'
  obtain ⟨hS, _, hES⟩ : S ∈ futureCone ∧ radius k ≤ invariantMass S ∧
    S.1 ≤ 2 * energy k := late_shifted_on_mask c hB hsmall hk hm i hb
  have hmpos := invariantMass_pos_of_future P hP
  have hsum : 0 ≤ S.1 + P.1 :=
    add_nonneg ((norm_nonneg _).trans hS.le) ((norm_nonneg _).trans hP.le)
  have hratio : radius k / invariantMass P ≤ 1 := (div_le_one hmpos).mpr hmass
  change |invariantMass S - invariantMass P| ≤ _
  calc
    _ ≤ ((S.1 + P.1) / invariantMass P) * |S.1 - P.1| :=
      travel_same_spatial_mass P S hP hS rfl
    _ ≤ ((S.1 + P.1) / invariantMass P) * (radius k * |b - b'|) :=
      mul_le_mul_of_nonneg_left (late_shifted_energy_lip c k i b b') (div_nonneg hsum hmpos.le)
    _ = ((S.1 + P.1) * (radius k / invariantMass P)) * |b - b'| := by ring
    _ ≤ (S.1 + P.1) * |b - b'| :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hratio hsum).trans_eq (mul_one _))
        (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hEP, hES]) (abs_nonneg _)

/-- The incoming two-body momentum shell is uniformly Lipschitz in the
jitter variable at every sampled angle on the hard mask. -/
theorem late_incoming_lip (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {k : Shell 3} (hk : massShell k)
    (hm : hardShiftMask c B (arguments k) ≠ 0) (i : Fin 2) {b b' : ℝ}
    (hb : |b| < 1/2) (hb' : |b'| < 1/2) (n : Angle) :
    ‖incoming c k i b n - incoming c k i b' n‖ ≤ 32 * energy k * |b - b'| := by
  let P := shifted c k i b'
  let S := shifted c k i b
  have hP : P ∈ futureCone := (late_shifted_on_mask c hB hsmall hk hm i hb').1
  have hS : S ∈ futureCone := (late_shifted_on_mask c hB hsmall hk hm i hb).1
  have he : 0 < energy k := (norm_nonneg _).trans_lt (future_total_of_massShell hk)
  have hr : radius k ≤ energy k := by
    linarith only [hardShiftMask_radius_le c hB hsmall hk hm, he]
  have henergy : |S.1 - P.1| ≤ energy k * |b - b'| :=
    (late_shifted_energy_lip c k i b b').trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  have hmass : |invariantMass S - invariantMass P| ≤ 4 * energy k * |b - b'| :=
    late_shifted_mass_lip c hB hsmall hk hm i hb hb'
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  change ‖(boostTo S (restLeg S n.val j)).2 - (boostTo P (restLeg P n.val j)).2‖ ≤ _
  rw [restLeg_eq_travelInput, restLeg_eq_travelInput]
  let v := opposite 1 n.val j
  have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  change ‖(travelLeg S v).2 - (travelLeg P v).2‖ ≤ _
  calc
    _ ≤ (|S.1 - P.1| + 2 * |invariantMass S - invariantMass P|) * ‖v‖ :=
      travel_same_spatial P S hP hS rfl v
    _ ≤ _ := by
      rw [travel_opposite_norm hn j]
      nlinarith only [henergy, hmass, mul_nonneg he.le (abs_nonneg (b - b'))]

end QG.Scalar.Scattering
