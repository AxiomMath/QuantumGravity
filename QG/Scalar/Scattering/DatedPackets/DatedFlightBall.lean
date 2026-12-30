import QG.Scalar.Scattering.DatedPackets.DatedFlightColumns
import QG.Scalar.Scattering.DatedPackets.DatedFlightMask

/-! Localizing ordered packet density to a closed ball in each Cartesian momentum. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private datedFlight_mask_valid from QG.Scalar.Scattering.DatedPackets.DatedFlightMask
open private orderedLabels from QG.Scalar.Scattering.Products.OrderedDense
open private cartesian_add_sector cartesian_smul_sector from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

/-- Clip every physical momentum slot at radius `c.hbar * R`. -/
def datedFlightBallMask (c : Constants) (R : ℝ) {n : ℕ} : Sector n →ₗ[ℂ] Sector n where
  toFun u k := if ∀ i, ‖k i‖ ≤ c.hbar * R then u k else 0
  map_add' u v := by
    funext k
    by_cases hk : ∀ i, ‖k i‖ ≤ c.hbar * R <;> simp [hk]
  map_smul' a u := by
    funext k
    by_cases hk : ∀ i, ‖k i‖ ≤ c.hbar * R <;> simp [hk]

theorem datedFlightBallMask_apply (c : Constants) (R : ℝ) {n : ℕ}
    (u : Sector n) (k : Shell n) :
    datedFlightBallMask c R u k = if ∀ i, ‖k i‖ ≤ c.hbar * R then u k else 0 :=
  rfl

theorem datedFlightBallMask_linear (c : Constants) (R : ℝ) {n : ℕ}
    (u v : Sector n) (a : ℂ) :
    datedFlightBallMask c R (a • u + v) =
      a • datedFlightBallMask c R u + datedFlightBallMask c R v := by
  rw [map_add, map_smul]

/-- In Cartesian coordinates the same mask clips every slot at radius `R`. -/
theorem datedFlightBallMask_cartesian (c : Constants) (R : ℝ) {n : ℕ}
    (u : Sector n) :
    cartesian c (datedFlightBallMask c R u) =
      fun k => if ∀ i, ‖k i‖ ≤ R then cartesian c u k else 0 := by
  funext k i
  have hScale : (∀ j, ‖(c.hbar • k) j‖ ≤ c.hbar * R) ↔ ∀ j, ‖k j‖ ≤ R := by
    simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.quantum.le,
      mul_le_mul_iff_right₀ c.quantum]
  by_cases hk : ∀ j, ‖k j‖ ≤ R
  · simp only [cartesian, datedFlightBallMask_apply, ite_eq_left hk, ite_eq_left (hScale.mpr hk)]
  · simp only [cartesian, datedFlightBallMask_apply, ite_eq_right hk, ite_eq_right (mt hScale.mp hk),
      Pi.zero_apply, zero_div]

private theorem datedFlightBall_measurable (R : ℝ) (n : ℕ) :
    MeasurableSet {k : Shell n | ∀ j, ‖k j‖ ≤ R} := by
  have hSet : {k : Shell n | ∀ j, ‖k j‖ ≤ R} = ⋂ j : Fin n, {k | ‖k j‖ ≤ R} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [hSet]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_pi_apply j).norm measurable_const

/-- The Cartesian mask preserves the ordered L² and screen conditions. -/
theorem datedFlightBallMask_ordered {c : Constants} (R : ℝ) {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) : Ordered (cartesian c (datedFlightBallMask c R u)) := by
  rw [datedFlightBallMask_cartesian]
  refine ⟨fun i => ?_, ?_⟩
  · let V : Set (Shell n) := {k | ∀ j, ‖k j‖ ≤ R}
    have hIndicator :
        V.indicator (fun k => cartesian c u k i) =
          fun k => (if ∀ j, ‖k j‖ ≤ R then cartesian c u k else 0) i := by
      funext k
      by_cases hk : ∀ j, ‖k j‖ ≤ R <;> simp [V, hk]
    rw [← hIndicator]
    exact (hu.1 i).indicator (datedFlightBall_measurable R n).nullMeasurableSet
  · filter_upwards [hu.2] with k hk i j
    by_cases h : ∀ l, ‖k l‖ ≤ R
    · simpa only [ite_eq_left h] using hk i j
    · simp only [ite_eq_right h]
      exact screen_zero (k j)

/-- Clipping the Cartesian momenta is contractive in the sector norm. -/
theorem datedFlightBallMask_norm_le {c : Constants} (R : ℝ) {n : ℕ} {u : Sector n}
    (hu : Ordered (cartesian c u)) :
    normSector (cartesian c (datedFlightBallMask c R u)) ≤ normSector (cartesian c u) := by
  have hMask := datedFlightBallMask_ordered R hu
  simp only [normSector, sectorInner_diag_re]
  apply Real.sqrt_le_sqrt
  refine integral_mono
    (integrable_finsetSum _ fun i _ => (hMask.1 i).integrable_norm_pow (by decide))
    (integrable_finsetSum _ fun i _ => (hu.1 i).integrable_norm_pow (by decide)) fun k => ?_
  rw [datedFlightBallMask_cartesian]
  by_cases hk : ∀ j, ‖k j‖ ≤ R
  · simp [hk]
  · simpa [hk] using Finset.sum_nonneg (fun (i : Spins n) _ => sq_nonneg ‖cartesian c u k i‖)

/-- The mask on an invariant product label is the product of the one-slot masks. -/
theorem datedFlightBallMask_product (c : Constants) (R : ℝ) {n : ℕ}
    (g : Fin n → Amp) :
    datedFlightBallMask c R (invariant c (productLabel g)) =
      invariant c (productLabel fun j k => if ‖k‖ ≤ R then g j k else 0) := by
  funext p i
  have hSlot (j : Fin n) : ‖(c.hbar⁻¹ • p) j‖ ≤ R ↔ ‖p j‖ ≤ c.hbar * R := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le),
      ← div_eq_inv_mul, div_le_iff₀ c.quantum, mul_comm R]
  rw [datedFlightBallMask_apply]
  by_cases hp : ∀ j, ‖p j‖ ≤ c.hbar * R
  · rw [ite_eq_left hp]
    simp only [invariant, productLabel]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [ite_eq_left ((hSlot j).mpr (hp j))]
  · rw [ite_eq_right hp, Pi.zero_apply]
    push Not at hp
    obtain ⟨j, hj⟩ := hp
    have hZero : (if ‖(c.hbar⁻¹ • p) j‖ ≤ R then
        g j ((c.hbar⁻¹ • p) j) else 0) (i j) = 0 := by
      rw [ite_eq_right (mt (hSlot j).mp hj.not_ge), Pi.zero_apply]
    have hProd :
        (∏ l, (if ‖(c.hbar⁻¹ • p) l‖ ≤ R then g l ((c.hbar⁻¹ • p) l) else 0) (i l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hZero
    simp only [invariant, productLabel, hProd, mul_zero]

/-- The Cartesian mask fixes any sector supported almost everywhere on the ball. -/
theorem datedFlightBallMask_cartesian_ae {c : Constants} {R : ℝ} {n : ℕ} {u : Sector n}
    (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ≤ R) :
    cartesian c (datedFlightBallMask c R u) =ᵐ[volume] cartesian c u := by
  rw [datedFlightBallMask_cartesian]
  filter_upwards [hs] with k hk
  by_cases h : ∀ i, ‖k i‖ ≤ R
  · exact ite_eq_left h
  · rw [ite_eq_right h]
    exact (not_ne_iff.mp (mt hk h)).symm

/-- A bounded linear ordered-sector map that vanishes on low-ball products
vanishes on every ordered sector supported almost everywhere on that ball. -/
theorem datedFlight_vanish_ball {c : Constants} {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (F : Sector n → E) {B R : ℝ}
    (hb : ∀ v, Ordered (cartesian c v) → ‖F v‖ ≤ B * normSector (cartesian c v))
    (hl : ∀ v d, Ordered (cartesian c v) → Ordered (cartesian c d) →
      ∀ a : ℂ, F (a • v + d) = a • F v + F d)
    (hp : ∀ g : Fin n → Amp, (∀ i, Amplitude (g i)) → (∀ i, inBand 0 R (g i)) →
      F (invariant c (productLabel g)) = 0)
    {u : Sector n} (hu : Ordered (cartesian c u))
    (hs : ∀ᵐ k ∂volume, cartesian c u k ≠ 0 → ∀ i, ‖k i‖ ≤ R) :
    F u = 0 := by
  let mask := datedFlightBallMask (n := n) c R
  have hMaskF : F (mask u) = 0 := by
    apply datedFlight_vanish (fun v => F (mask v)) (B := max B 0) _ _ _ hu
    · intro v hv
      refine (hb _ (datedFlightBallMask_ordered R hv)).trans ?_
      refine (mul_le_mul_of_nonneg_right (le_max_left B 0) (Real.sqrt_nonneg _)).trans ?_
      exact mul_le_mul_of_nonneg_left (datedFlightBallMask_norm_le R hv) (le_max_right B 0)
    · intro v d hv hd a
      rw [map_add, map_smul]
      exact hl _ _ (datedFlightBallMask_ordered R hv) (datedFlightBallMask_ordered R hd) a
    · intro g hg
      change F (datedFlightBallMask c R (invariant c (productLabel g))) = 0
      rw [datedFlightBallMask_product]
      refine hp _ (fun i => datedFlight_mask_valid R (hg i)) fun i => ?_
      exact ae_of_all _ fun k hk => ite_eq_right (fun h => hk ⟨norm_nonneg k, h⟩)
  have hMasked := datedFlightBallMask_ordered R hu
  have hDiff : Ordered (cartesian c ((-1 : ℂ) • mask u + u)) :=
    (orderedLabels c n).add_mem ((orderedLabels c n).smul_mem (-1) hMasked) hu
  have hZero : cartesian c ((-1 : ℂ) • mask u + u) =ᵐ[volume] 0 := by
    rw [cartesian_add_sector, cartesian_smul_sector]
    filter_upwards [datedFlightBallMask_cartesian_ae hs] with k hk
    change ((-1 : ℂ) • cartesian c (mask u) k + cartesian c u k) = 0
    rw [show cartesian c (mask u) k = cartesian c u k from hk, neg_one_smul, neg_add_cancel]
  have hNorm : normSector (cartesian c ((-1 : ℂ) • mask u + u)) = 0 := by
    rw [normSector, sectorInner_congr hZero hZero]
    simp [sectorInner]
  have hFZero : F ((-1 : ℂ) • mask u + u) = 0 := by
    apply norm_eq_zero.mp
    have hBound := hb _ hDiff
    rw [hNorm, mul_zero] at hBound
    exact le_antisymm hBound (norm_nonneg _)
  rw [hl _ _ hMasked hu (-1), hMaskF, smul_zero, zero_add] at hFZero
  exact hFZero

end QG.Scalar.Scattering
