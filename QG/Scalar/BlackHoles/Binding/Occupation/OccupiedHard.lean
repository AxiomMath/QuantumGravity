import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedLate
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedReserve
import QG.Scalar.BlackHoles.Binding.MovingFibres.MarkerSupport
import QG.Scalar.Fields.Returns.Sharp.SharpVacancyChains

/-! Fixed-space exclusion for inverse-placed late packets with a hard leg. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical
open QG.Canonical.BindingRanges (scale rowSpan)
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedHard

open private closure_span_inner_left from QG.Scalar.BlackHoles.Binding.PrivateRegisters.MarkerRows
open private scale_tendsto from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowOccupations
open private coordinatesData from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression
open private apply_eq_zero_of_inner from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCompatibility

variable {c : Constants} {x : Realized c} {b : Radius} (p : Body.Calibration b)

/-- Both row branches and both copies have the same bound on every leg,
including the three permuted markers. -/
theorem section_frequency_le {m n : ℕ} (hm : 1 ≤ m) {copy hard : Bool}
    {U : Set ℝ} {g : Space3 → Sector n} {k : Shell (n + 3)} {σ : Spins (n + 3)}
    (h : Body.sectionWave p x (scale m) copy hard U g k σ ≠ 0) (i : Fin (n + 3)) :
    frequency c (k i) ≤ scale m + 2 := by
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm₁
  have ha : 1 ≤ scale m := one_le_pow₀ hm₁
  rcases (MarkerRows.sectionWave_support p h).2 i with hmkr | hlo | hfill | hhard | hsecondary
  · have hh := (marker_outer_window hm₀ copy hmkr).2
    have hhead : 1 / (m : ℝ)^2 ≤ 1 := (div_le_one (pow_pos hm₀ 2)).mpr (one_le_pow₀ hm₁)
    have htail : 11 / (20 * (m : ℝ)^3) ≤ 11 / 20 := by
      have hm₃ : (1 : ℝ) ≤ (m : ℝ)^3 := one_le_pow₀ hm₁
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    linarith only [hh, hhead, htail, ha]
  · have hh := hlo.2.trans (Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num))
    linarith only [hh, ha]
  · have hh := hfill.2.trans (Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num))
    linarith only [hh, ha]
  · have hh : frequency c (k i) < scale m / 3 := hhard.2
    linarith only [hh, ha]
  · have hh : Body.secondMarker (scale m) (frequency c (k i)) := hsecondary
    have hhi := (abs_le.mp hh).2
    have hp := Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num : (-3/5 : ℝ) ≤ 0)
    linarith only [hhi, hp, ha]

private theorem eventually_energy_gap {fraction : ℝ} (hfrac : 0 < fraction) :
    ∀ᶠ m : ℕ in atTop, scale m + 2 <
      fraction * (p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ) / 4) := by
  let K := fraction * (p.κ ^ (-8 / 3 : ℝ) / 4)
  have hK : 0 < K := mul_pos hfrac (div_pos (Real.rpow_pos_of_pos p.price.1 _) (by norm_num))
  have hg := (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    scale_tendsto).const_mul_atTop hK).eventually_gt_atTop (3 : ℝ)
  filter_upwards [hg, eventually_ge_atTop (1 : ℕ)] with m hm hm₁
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have ha : 1 ≤ scale m := one_le_pow₀ hm'
  have ha₀ : 0 < scale m := zero_lt_one.trans_le ha
  calc
    _ ≤ scale m * 3 := by linarith only [ha]
    _ < scale m * (K * (scale m) ^ (2 / 3 : ℝ)) := mul_lt_mul_of_pos_left hm ha₀
    _ = _ := by
      have hpow : (scale m) ^ (5 / 3 : ℝ) = scale m * (scale m) ^ (2 / 3 : ℝ) := by
        rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add ha₀, Real.rpow_one]
      rw [hpow]
      unfold K
      ring

variable {p} {fraction : ℝ}

/-- Hard-leg support in ordinary Fock coordinates. -/
def HardFraction (x : Realized c) (fraction : ℝ) (v : x.H.E) : Prop :=
  BodyPlacement.Supported x v (fun _ k _ => ∃ i, fraction * Body.energy c k ≤ frequency c (k i))

private theorem row_inner_zero {m : ℕ} {copy : Bool} {U : Set ℝ} {u v : x.H.E}
    (hu : u ∈ rowSpan x p m copy U)
    (hv : HardFraction x fraction v)
    (hsep : ∀ {n : ℕ} {hard : Bool} {g : Space3 → Sector n} {k : Shell (n + 3)}
      {σ : Spins (n + 3)}, Body.sectionWave p x (scale m) copy hard U g k σ ≠ 0 →
        ∀ i, frequency c (k i) < fraction * Body.energy c k) : ⟪u, v⟫_ℂ = 0 := by
  apply closure_span_inner_left hu
  rintro y ⟨l, g, hard, hz, hw⟩
  apply Fields.inner_eq_zero_of_wave_disjoint
  intro n
  by_cases hn : n = l + 3
  · subst n
    filter_upwards [hw, hv (l + 3)] with k hk hHard σ hσ
    by_contra hvσ
    obtain ⟨i, hi⟩ := hHard σ hvσ
    exact (hsep (by simpa only [hk] using hσ) i).not_ge hi
  · filter_upwards [hz n hn] with k hk σ hσ
    exact (hσ (congrFun hk σ)).elim

/-- A single floor, selected using the calibration and positive fraction,
excludes every such packet from the actual fixed compression. -/
theorem eventually_reserve_fixed_zero (p : Body.Calibration b) (hfrac : 0 < fraction) :
    ∃ first : ℕ, ∀ n ≥ first, ∀ {C τ : ℝ} (D : OccupiedReserve x p n C τ),
      ∀ {v : x.H.E}, HardFraction x fraction v → D.fixed.fixed v = 0 := by
  obtain ⟨first, hgap⟩ := eventually_atTop.mp (eventually_energy_gap p hfrac)
  refine ⟨first, fun n hn C τ D v hv => ?_⟩
  let start := GlobalTableSpectrum.floor n
  let R := RowProjections.row x p start
  have hrow (m : ℕ) (copy : Bool) : R m copy v = 0 := by
    by_cases hm : start ≤ m
    · apply apply_eq_zero_of_inner (RowProjections.rowProjection x p start m copy).1
      intro u
      have hu : R m copy u ∈ rowSpan x p m copy univ := by
        rw [← RowProjections.rowRange x p start m hm copy]
        exact ⟨u, rfl⟩
      apply row_inner_zero hu hv
      intro l hard g k σ hs i
      have hnₘ : n ≤ m := (le_max_right 1024 n).trans hm
      have h₁ : 1 ≤ m := (by decide : 1 ≤ 1024).trans ((le_max_left 1024 n).trans hm)
      have he := D.enclosure m hnₘ copy hard l univ g k σ hs
      exact (section_frequency_le p h₁ hs i).trans_lt <|
        (hgap m (hn.trans hnₘ)).trans_le (mul_le_mul_of_nonneg_left he.1 hfrac.le)
    · change RowProjections.row x p start m copy v = 0
      rw [RowProjections.rowBeforeStart x p start m (lt_of_not_ge hm) copy, zero_apply]
  have hf (m : ℕ) : D.fixed.fixedRow m v = 0 := by
    have he := DFunLike.congr_fun (D.fixed.scaleCommutes m).eq v
    change R m true (D.fixed.moving v) = D.fixed.moving (R m true v) at he
    rw [hrow, map_zero] at he
    change R m false v + (R m true v - R m true (D.fixed.moving v)) = 0
    rw [hrow, hrow, he, sub_zero]
    exact zero_add _
  exact ((coordinatesData D.fixed).rowSum v).unique
    (hasSum_zero.congr_fun hf)

/-- The original installation has the same high floor, also for consumers
whose threshold quantifies over the full original table family. -/
theorem eventually_fixed_zero (p : Body.Calibration b) (hfrac : 0 < fraction) :
    ∃ first : ℕ, ∀ n ≥ first, ∀ {C τ : ℝ} (D : BindingReserveInputs.Data x p n C τ),
      ∀ {v : x.H.E}, HardFraction x fraction v → D.fixed.fixed v = 0 := by
  obtain ⟨first,h⟩ := eventually_reserve_fixed_zero (x := x) p hfrac
  exact ⟨first,fun n hn _ _ D _ hv => h n hn (.original D) hv⟩

private theorem wave_zero_of_count {v : x.H.E}
    (h : BodyPlacement.Supported x v (fun m _ _ => 8 ≤ m)) {m : ℕ} (hm : m < 8) :
    x.F.wave m v =ᵐ[volume] 0 := by
  filter_upwards [h m] with k hk
  funext σ
  exact not_not.mp (fun hne => hm.not_ge (hk σ hne))

variable {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}

/-- A common high floor supplies the inverse-placed late support on both
legs from the normalized band and the count and hard-leg bounds. -/
theorem eventually_source_support (p : Body.Calibration b) (hfrac : 0 < fraction) :
    ∃ first : ℕ, ∀ n ≥ first, ∀ {C τ : ℝ} (D : OccupiedReserve x p n C τ)
      (B : Canonical.BH.System w f J F) {lo hi : ℝ},
      (∀ j ≥ B.clock.s.floor, ∀ u : (B.clock.H j).E,
        BodyPlacement.Supported x (OccupiedLate.source B j u)
          (fun _ k _ => lo * r j ≤ Body.energy c k ∧ Body.energy c k ≤ hi * r j)) →
      (∀ j ≥ B.clock.s.floor, ∀ u : (B.clock.H j).E,
        BodyPlacement.Supported x (OccupiedLate.source B j u)
          (fun m k _ => 8 ≤ m ∧ ∃ i, fraction * Body.energy c k ≤ frequency c (k i))) →
      OccupiedLate.SourceSupport B D.fixed lo hi := by
  obtain ⟨first, hzero⟩ := eventually_reserve_fixed_zero (x := x) p hfrac
  refine ⟨first, fun n hn C τ D B lo hi hBand hLate j hj u => ?_⟩
  let v := OccupiedLate.source B j u
  have hcount : BodyPlacement.Supported x v (fun m _ _ => 8 ≤ m) := by
    intro m
    filter_upwards [hLate j hj u m] with k hk σ hσ
    exact (hk σ hσ).1
  have hhard : HardFraction x fraction v := by
    intro m
    filter_upwards [hLate j hj u m] with k hk σ hσ
    exact (hk σ hσ).2
  refine ⟨hzero n hn D hhard, ?_,
    fun m hm => wave_zero_of_count hcount (by omega), hBand j hj u⟩
  intro m hm
  have hm₈ : m < 8 := by omega
  filter_upwards [wave_zero_of_count hcount hm₈] with k hk
  exact congrFun hk _

end QG.Scalar.Binding.OccupiedHard
