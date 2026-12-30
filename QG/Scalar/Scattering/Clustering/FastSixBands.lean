import QG.Scalar.Scattering.Clustering.FastSixLift
import QG.Scalar.Scattering.LowerClock.LowerAngularJump

/-! Cubic control of the signed bands on the sharp six-leg occupation pairs. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private lowerAngular_band_sharp from QG.Scalar.Scattering.LowerClock.LowerAngularJump
open private lowerClock_zeroLift from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum

private theorem fastSix_positive_block_zero {c : Constants} (A : CollisionData)
    (d : ActiveBands.Data) {r s : ℕ} (h : (r = 2 ∧ s = 4) ∨ (r = 3 ∧ s = 3)) (j : ℕ) :
    ActiveBands.block d A c (j+1) r s = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [ActiveBands.block] <;> split <;> rfl

private theorem fastSix_band_total {c : Constants} {x : Realized c} (p : Packets x)
    (A : CollisionData) (ϑ : Cutoff) (d : ActiveBands.Data) {r s : ℕ}
    (h : (r = 2 ∧ s = 4) ∨ (r = 3 ∧ s = 3)) (u v : x.H.E)
    (hband : ∀ j, LowerClock.band p A ϑ d j 4 u v =
      RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j r s))
        0 u v) {z : ℂ} (hz : HasSum (fun j => LowerClock.band p A ϑ d j 4 u v) z) :
    z = RadialForms.lifted x
      (RadialForms.active p ϑ (some 1) (ordinaryBlock (r := r) (s := s) A c)) 0 u v := by
  apply hz.unique
  refine (hasSum_ite_eq 0 _).congr_fun fun j => ?_
  rw [hband j]
  cases j with
  | zero =>
    have hval : 5 ≤ r+s := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hK : ActiveBands.ordinary A c r s = ordinaryBlock A c := by
      funext k l i j
      exact ite_eq_left hval
    simp only [ite_true, ActiveBands.width, ActiveBands.block, hK]
  | succ j =>
    rw [ite_eq_right (Nat.succ_ne_zero j),
      lowerClock_zeroLift p ϑ _ (fastSix_positive_block_zero A d h j) 0 u v]

/-- The signed six-leg band sum costs at most a cubic lab-energy price on
sharp `(2, 4)` inputs and on sharp `(3, 3)` inputs with vanishing
one-spectator entries. -/
theorem fastSix_bands_bound {c : Constants} {x : Realized c} (p : Packets x)
    (A : CollisionData) (ϑ : Cutoff) (d : ActiveBands.Data) {B : ℝ}
    (hB : B ∈ Ioo 0 (min (c.mass/2) c.vertex⁻¹)) (hr : A.ratio = ratio) (hs : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) :
    ∃ C ≥ (0 : ℝ), ∀ {D : ℝ}, 0 < D → c.vertex * D ≤ 1 → ∀ (u v : x.H.E),
      boundedEnergy x D u → boundedEnergy x D v →
      LowerClock.cut x B 4 u = u → LowerClock.cut x B 4 v = v →
      ((x.F.number.P {2} u = u ∧ x.F.number.P {4} v = v) ∨
        (x.F.number.P {3} u = u ∧ x.F.number.P {3} v = v ∧
          ∀ j, RadialForms.lifted x
            (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j 2 2))
            1 u v = 0)) →
      ∀ z, HasSum (fun j => LowerClock.band p A ϑ d j 4 u v) z →
        ‖z‖ ≤ C * D^3 * ‖u‖ * ‖v‖ := by
  obtain ⟨C₂₄, hC₂₄, h₂₄⟩ := fastSix_lift_bound p ϑ 0 2 (by decide)
  obtain ⟨C₃₃, _, h₃₃⟩ := fastSix_lift_bound p ϑ 1 1 (by decide)
  refine ⟨max C₂₄ C₃₃, hC₂₄.trans (le_max_left _ _), ?_⟩
  intro D hD hD₁ u v hu hv huCut hvCut hsharp z hz
  have hscale {C E : ℝ} (hCE : C ≤ E) : C * D^3 * ‖u‖ * ‖v‖ ≤ E * D^3 * ‖u‖ * ‖v‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCE (pow_nonneg hD.le _)) (norm_nonneg _)) (norm_nonneg _)
  rcases hsharp with ⟨hu₂, hv₄⟩ | ⟨hu₃, hv₃, hOne⟩
  · have hband (j : ℕ) : LowerClock.band p A ϑ d j 4 u v =
        RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j))
          (ActiveBands.block d A c j 2 4)) 0 u v := by
      have he := lowerAngular_band_sharp p A ϑ d hB hr hs hrows j 4 2 4 u v
        (by simpa using hu₂) (by simpa using hv₄)
      rw [huCut, hvCut, ite_eq_left (show (2 : ℕ) ∈ Finset.Icc 2 4 ∧
        (4 : ℕ) ∈ Finset.Icc 2 4 by decide), show min (2 : ℕ) 4 - 1 = 1 by decide,
        Finset.sum_range_one] at he
      simpa only [Nat.sub_zero] using he
    rw [fastSix_band_total p A ϑ d (Or.inl ⟨rfl, rfl⟩) u v hband hz]
    exact (h₂₄ A hD hD₁ u v hu hv).trans (hscale (le_max_left _ _))
  · have hband (j : ℕ) : LowerClock.band p A ϑ d j 4 u v =
        RadialForms.lifted x (RadialForms.active p ϑ (some (ActiveBands.width d j))
          (ActiveBands.block d A c j 3 3)) 0 u v := by
      have he := lowerAngular_band_sharp p A ϑ d hB hr hs hrows j 4 3 3 u v
        (by simpa using hu₃) (by simpa using hv₃)
      rw [huCut, hvCut, ite_eq_left (show (3 : ℕ) ∈ Finset.Icc 2 4 ∧
        (3 : ℕ) ∈ Finset.Icc 2 4 by decide), show min (3 : ℕ) 3 - 1 = 2 by decide,
        Finset.sum_range_succ, Finset.sum_range_one] at he
      simpa only [Nat.sub_zero, Nat.reduceSub, hOne j, add_zero] using he
    rw [fastSix_band_total p A ϑ d (Or.inr ⟨rfl, rfl⟩) u v hband hz]
    exact (h₃₃ A hD hD₁ u v hu hv).trans (hscale (le_max_right _ _))

end QG.Scalar.Scattering
