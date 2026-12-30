import QG.Scalar.Scattering.LowerClock.LowerGainBand
import QG.Scalar.Scattering.LowerClock.LowerGainFlowCore
import QG.Scalar.Scattering.LowerClock.LowerGainShiftFlow
import QG.Scalar.Scattering.LowerClock.LowerGainShiftDecay

/-! The joint marked bound through the two successive lower groups. A
strictly intermediate energy exponent prices the extra hard displacement
without propagating an inverse number graph through the insertion. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
variable {c : Constants} {x : Realized c} {B p q : ℝ}

private theorem lowerGain_after_shift (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hB : 0 < B) (hhalf : B ≤ c.mass/2)
    {Z : Op x.H} (hsmall : LowerEnergyBound x Z q) (hcount : LowerCountDecay x Z)
    (hp : 0 < p) (hpq : p < q) (j : ℕ) :
    let U := (hardShiftGatedFlow (x := x) hB hhalf).run 1
    ∃ C ≥ (0 : ℝ), ∀ {v z : x.H.E},
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun a => ((a.1^p/(1+a.2)^j : ℝ) : ℂ))) v z → ‖Z (U v)‖ ≤ C * ‖z‖ := by
  intro U
  obtain ⟨r, hpr, hrq⟩ := exists_between hpq
  have hr := hp.trans hpr
  obtain ⟨C₀, hC₀, hmain⟩ := hsmall.marked hcount S hF hp hpq j
  obtain ⟨C₁, hC₁, hdiff⟩ := hsmall.marked hcount S hF hr hrq 0
  let W := rareReturn_lowerWeight x B r
  have hZ : LowerEnergyBound x (W * (unitaryOp U - 1)) r :=
    lowerGain_shift_weight_small x hB hhalf 1 hr
  obtain ⟨C₂, hC₂, hshift⟩ := hZ.marked ((lowerGain_shift_decay x hB hhalf 1).left W)
    S hF hp hpr j
  refine ⟨C₀ + C₁*C₂, by positivity, ?_⟩
  intro v z hz
  have hband : boundedEnergy x B (U v - v) := hardShiftGatedFlow_displacement_energy hB hhalf 1 v
  have h₁ : ‖Z (U v - v)‖ ≤ C₁ * ‖W (U v - v)‖ := hdiff (lowerGain_marked_zero S hF hr hband)
  have h₂ : ‖W (U v - v)‖ ≤ C₂ * ‖z‖ := hshift hz
  calc
    _ ≤ ‖Z v‖ + ‖Z (U v - v)‖ := by
      rw [map_sub, add_comm]
      exact norm_le_norm_sub_add _ _
    _ ≤ C₀ * ‖z‖ + C₁ * (C₂ * ‖z‖) := add_le_add (hmain hz)
      (h₁.trans (mul_le_mul_of_nonneg_left h₂ hC₁))
    _ = _ := by ring

private theorem lowerGain_shift_marked (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hB : 0 < B) (hhalf : B ≤ c.mass/2)
    (i j : ℕ) (hp : 0 < p) (hp' : p < (i : ℝ)+5) :
    let U := (hardShiftGatedFlow (x := x) hB hhalf).run 1
    let E := rareReturn_lowerWeight x B 1
    let W := rareReturn_lowerWeight x B (i : ℝ)
    ∃ C ≥ (0 : ℝ), ∀ {v z : x.H.E}, boundedEnergy x B v →
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun a => ((a.1^p/(1+a.2)^j : ℝ) : ℂ))) v z →
        ‖W (E (U v) - U (E v))‖ ≤ C * ‖z‖ := by
  intro U E W
  let T := coarseFreeEnergy x (B/32)
  let Z := T^i * (T * unitaryOp U - unitaryOp U * T)
  obtain ⟨C, hC, hlocal⟩ := lowerGain_shiftFlow_small x hB hhalf i
  have hZ : LowerEnergyBound x Z ((i : ℝ)+5) := by
    refine ⟨1, one_pos, C, hC, ?_⟩
    intro h hh n u hu _
    have hpow : h^((i : ℝ)+5) = h^(i+5) := by
      rw [Real.rpow_add hh.1, Real.rpow_natCast, Real.rpow_ofNat, pow_add]
    rw [hpow]
    refine (hlocal hh.1 hu (t := 1) (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC (le_add_of_nonneg_left (Nat.cast_nonneg n)))
      (pow_nonneg hh.1.le _)) (norm_nonneg _)
  obtain ⟨K, hK, hmarked⟩ := hZ.marked (lowerGain_shift_comm_decay x hB hhalf 1 i) S hF hp hp' j
  refine ⟨K, hK, ?_⟩
  intro v z hv hz
  have hU {u : x.H.E} (hu : boundedEnergy x B u) : boundedEnergy x B (U u) := by
    have hd : boundedEnergy x B (U u - u) := hardShiftGatedFlow_displacement_energy hB hhalf 1 u
    unfold boundedEnergy at *
    rwa [map_sub, hu, sub_left_inj] at hd
  have hE {u : x.H.E} (hu : boundedEnergy x B u) : E u = T u := by
    simpa only [Nat.cast_one, pow_one] using lowerGain_coarse_eq hB 1 hu
  have hcap (u : x.H.E) : boundedEnergy x B (E u) := rareReturn_lowerWeight_energy zero_le_one u
  have hsub : boundedEnergy x B (E (U v) - U (E v)) := by
    change x.F.energy.P (Iic B) _ = _
    rw [map_sub, show x.F.energy.P (Iic B) (E (U v)) = _ from hcap _,
      show x.F.energy.P (Iic B) (U (E v)) = _ from hU (hcap _)]
  rw [show W _ = _ from lowerGain_coarse_eq hB i hsub, hE (hU hv), hE hv]
  exact hmarked hz

/-- The lower product needs only separate weight propagation on the
insertion, a local linear count price and smoothing at high input count. -/
theorem lowerGain_product (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (hB : 0 < B) (hhalf : B ≤ c.mass/2) (V : Unitary x.H x.H) (i j : ℕ)
    (hp : 0 < p) (hpq : p < q) (hp' : p < (i : ℝ)+5)
    (hprop : ∃ K ≥ (0 : ℝ), ∀ u,
      ‖rareReturn_lowerWeight x B (i : ℝ) (V u)‖ ≤ K * ‖rareReturn_lowerWeight x B (i : ℝ) u‖)
    (hins :
      let W := rareReturn_lowerWeight x B (i : ℝ)
      let E := rareReturn_lowerWeight x B 1
      let Z := W * (E * unitaryOp V - unitaryOp V * E)
      LowerEnergyBound x Z q ∧ LowerCountDecay x Z) :
    let U := (hardShiftGatedFlow (x := x) hB hhalf).run 1
    let E := rareReturn_lowerWeight x B 1
    let W := rareReturn_lowerWeight x B (i : ℝ)
    ∃ C ≥ (0 : ℝ), ∀ {v z : x.H.E}, boundedEnergy x B v →
      Graph (((markedEnergyOccupation c.hbar).spectral S).mult
        (fun a => ((a.1^p/(1+a.2)^j : ℝ) : ℂ))) v z →
        ‖W (E (V (U v)) - V (U (E v)))‖ ≤ C * ‖z‖ := by
  intro U E W
  obtain ⟨C, hC, hU⟩ := lowerGain_shift_marked S hF hB hhalf i j hp hp'
  obtain ⟨D, hD, hV⟩ := lowerGain_after_shift S hF hB hhalf hins.1 hins.2 hp hpq j
  obtain ⟨K,hK,hP⟩ := hprop
  refine ⟨D + K*C, by positivity, ?_⟩
  intro v z hv hz
  have he : E (V (U v)) - V (U (E v)) =
      (E (V (U v)) - V (E (U v))) + V (E (U v) - U (E v)) := by
    rw [map_sub]
    abel
  rw [he, map_add, add_mul, mul_assoc K]
  exact (norm_add_le _ _).trans (add_le_add (hV hz)
    ((hP _).trans (mul_le_mul_of_nonneg_left (hU hv hz) hK)))

end QG.Scalar.Scattering
