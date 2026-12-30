import QG.Scalar.Integration.Placement.RegisteredReserveSupports
import QG.Scalar.Integration.Placement.RegisteredReserveThreshold
import QG.Scalar.Measurements.Laboratory.PrincipalSources

/-! The original hard copies, finite-rank entries and flight tags are
separated simultaneously from the guard, the laboratory and the strips. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel ScalarModel.BH Fields
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Binding.MovingCompatibility (NoScalarVacancyWaves)
open QG.Scalar.Binding.OccupiedHard (HardFraction)
open QG.Scalar.Measurements.Laboratory (OutsideLabels)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {x : Realized c} {s : Schedule} {J M t b : ℝ}

/-- Hard copies use a spare patch if the scalar five- or six-particle
coefficient is present. The scale of an entry or tag can vary pointwise. -/
def ReserveWave (x : Realized c) (M t b : ℝ) (v : x.H.E) : Prop :=
  (Supported x v (fun _ k _ => M ≤ Body.energy c k) ∧
    ((HardFraction x (1/20) v ∧ NoScalarVacancyWaves x v) ∨
      ∃ (I : Set ℝ) (a : ℕ × ℕ), (QG.Scalar.Binding.vacancyFramePatch x I (spareLabel a)).reads v)) ∨
  Supported x v (fun _ k _ => ∃ m ≥ M,
    b*m ≤ (∑ i, if t ≤ frequency c (k i) then frequency c (k i) else 0) ∧
    Body.energy c k ≤ m^(9/8 : ℝ) ∧ ∀ i, frequency c (k i) ≤ m^(1/2 : ℝ))

/-- One floor before the blocks and their images. The sharp projection
annihilates every auxiliary row for all choices of the schedule. -/
theorem eventually_reserve (c : Constants) (J : ℝ) (ht : t ∈ Ioc (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) (1/20)) :
    ∀ᶠ M in atTop, ∀ {x : Realized c} {s : Schedule} (g : Guard.Cut x s J)
      (v : x.H.E), ReserveWave x M t b v →
      g.Pg v = 0 ∧ Supported x v (fun _ k _ => J ≤ ∑ i, frequency c (k i)^2) ∧
      OutsideLabels x v ∧ (NoScalarVacancyWaves x v ∨
        ∃ (I : Set ℝ) (a : ℕ × ℕ), (QG.Scalar.Binding.vacancyFramePatch x I (spareLabel a)).reads v) := by
  obtain ⟨m₀, ready⟩ := eventually_atTop.1 (reserve_threshold c J ht.1 hb.1)
  filter_upwards [eventually_ge_atTop m₀, eventually_ge_atTop (20 : ℝ)]
    with M start large x s g v hv
  have test : Supported x v (fun _ k _ => ¬ Guard.sharp c s g.base J k ∧
      J ≤ ∑ i, frequency c (k i)^2) ∧ OutsideLabels x v ∧ (NoScalarVacancyWaves x v ∨
        ∃ (I : Set ℝ) (a : ℕ × ℕ), (QG.Scalar.Binding.vacancyFramePatch x I (spareLabel a)).reads v) := by
    rcases hv with ⟨floor, copy⟩ | tag
    · have hard : HardFraction x (1/20) v := by
        rcases copy with h | ⟨I, a, read⟩
        · exact h.1
        · exact vacancy_hardFraction _ read
      refine ⟨?_, Or.inl hard, copy.imp_left And.right⟩
      intro n
      filter_upwards [floor n, hard n] with k hk share σ hσ
      have high := hk σ hσ
      obtain ⟨lo, hi⟩ := hard_share_high_mode_budget k (large.trans high) (share σ hσ) ht.2 hb.2
      obtain ⟨reject, square, _⟩ := ready _ (start.trans high) k lo hi
      exact ⟨reject s g.base, square⟩
    · have joint : Supported x v (fun _ k _ => ¬ Guard.sharp c s g.base J k ∧
          J ≤ (∑ i, frequency c (k i)^2) ∧
          ∀ i, frequency c (k i) < (1/40) * Body.energy c k) := by
        intro n
        filter_upwards [tag n] with k hk σ hσ
        obtain ⟨m, hm, lo, hi, legs⟩ := hk σ hσ
        obtain ⟨reject, square, soft⟩ := ready m (start.trans hm) k lo hi
        exact ⟨reject s g.base, square, soft legs⟩
      obtain ⟨off, spare⟩ := soft_support_exclusions (x := x) (v := v)
        (fun n => (joint n).mono fun _ hk σ h => (hk σ h).2.2)
      exact ⟨fun n => (joint n).mono fun _ hk σ h => ⟨(hk σ h).1, (hk σ h).2.1⟩,
        Or.inr (Or.inl off), Or.inl spare⟩
  exact ⟨sharp_principal_projection_zero g
      (fun n => (test.1 n).mono fun _ hk σ h => (hk σ h).1),
    fun n => (test.1 n).mono fun _ hk σ h => (hk σ h).2, test.2⟩

end QG.Scalar.Integration.RegisteredPrincipalVacancies
