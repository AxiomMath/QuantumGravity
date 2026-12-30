import QG.ScalarModel.BlackHoles.Carrier
import QG.Canonical.BlackHoles.ClockChart
import Mathlib.Data.Nat.ModEq

/-! Finite residue colours for the enlarged TT energy ranges of the
physical polygon, and containment of the packed pulses in the chart window. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Packed reserve)
open scoped Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonDyadColours

/-- The whole pulse support of any canonical packed clock lies in the
closed energy window of the physical row domain. -/
theorem packed_pulse_subset {s : IdleLaw.Setting} (p : Packed s) (j : Fin p.bins) :
    tsupport (p.pulse j) ⊆ Icc (reserve s / 2) (2 * reserve s) := by
  intro ζ hζ
  have hw : 0 < p.width :=
    (half_pos (Real.rpow_pos_of_pos (by unfold r; positivity) _)).trans_le p.small.1.1
  have hleft : 0 ≤ (j.val : ℝ) * p.width := mul_nonneg (Nat.cast_nonneg _) hw.le
  have hj : (j.val : ℝ) + 1 ≤ p.bins := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  have hright := mul_le_mul_of_nonneg_right hj hw.le
  have hb := (p.middle j).2 hζ
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hb
  exact ⟨by nlinarith only [hb.1, hleft, hw], by nlinarith only [hb.2, hright, p.small.2, hw]⟩

/-- The reserve scale for the dyad, keeping the full logarithmic factor. -/
def dyadScale (j : ℕ) : ℝ := r j / Real.sqrt (Real.log (r j))

private theorem log_radius (j : ℕ) : Real.log (r j) = (j : ℝ) * Real.log 2 := by
  rw [r, Real.log_pow]

private theorem log_radius_pos {j : ℕ} (hj : 1 ≤ j) : 0 < Real.log (r j) := by
  rw [log_radius]
  exact mul_pos (by exact_mod_cast (show 0 < j by omega)) (Real.log_pos (by norm_num))

theorem dyadScale_pos {j : ℕ} (hj : 1 ≤ j) : 0 < dyadScale j :=
  div_pos (by unfold r; positivity) (Real.sqrt_pos.2 (log_radius_pos hj))

private theorem reserve_comparison (s : IdleLaw.Setting) (hR : 9 ≤ r s.1)
    (hmass : s.2.1 ∈ Icc (0.45 * r s.1) (2.1 * r s.1)) :
    dyadScale s.1 / 6 ≤ reserve s ∧ reserve s ≤ 6 * dyadScale s.1 := by
  let R := r s.1
  let M := s.2.1
  have hR₀ : 0 < R := by linarith
  have hMlo : R / 3 ≤ M := by
    have h := hmass.1
    change (0.45 : ℝ) * R ≤ M at h
    linarith only [h, hR₀]
  have hMhi : M ≤ 3 * R := by
    have h := hmass.2
    change M ≤ (2.1 : ℝ) * R at h
    linarith only [h, hR₀]
  have hM₀ : 0 < M := (by positivity : 0 < R / 3).trans_le hMlo
  have hlogR : 0 < Real.log R := Real.log_pos (by linarith)
  have hlog3 : 2 * Real.log 3 ≤ Real.log R := by
    have h := Real.log_le_log (by norm_num : 0 < (3 : ℝ) * 3) (by linarith : (3 : ℝ) * 3 ≤ R)
    simpa only [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0), two_mul] using h
  have hloglo : Real.log R / 2 ≤ Real.log M := by
    have h := Real.log_le_log (by positivity : 0 < R / 3) hMlo
    rw [Real.log_div hR₀.ne' (by norm_num : (3 : ℝ) ≠ 0)] at h
    linarith only [h, hlog3]
  have hloghi : Real.log M ≤ 2 * Real.log R := by
    have h := Real.log_le_log hM₀ hMhi
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hR₀.ne'] at h
    linarith only [h, hlog3, hlogR]
  have hlogM : 0 < Real.log M := (half_pos hlogR).trans_le hloglo
  let dR := Real.sqrt (Real.log R)
  let dM := Real.sqrt (Real.log M)
  have hdR : 0 < dR := Real.sqrt_pos.mpr hlogR
  have hdM : 0 < dM := Real.sqrt_pos.mpr hlogM
  have hdR_sq : dR ^ 2 = Real.log R := Real.sq_sqrt hlogR.le
  have hdM_sq : dM ^ 2 = Real.log M := Real.sq_sqrt hlogM.le
  have hlo : dR / 2 ≤ dM := by
    apply (sq_le_sq₀ (by positivity) hdM.le).mp
    rw [div_pow, hdR_sq, hdM_sq]
    linarith only [hloglo, hlogR]
  have hhi : dM ≤ 2 * dR := by
    apply (sq_le_sq₀ hdM.le (by positivity)).mp
    rw [mul_pow, hdR_sq, hdM_sq]
    linarith only [hloghi, hlogR]
  change R / dR / 6 ≤ M / dM ∧ M / dM ≤ 6 * (R / dR)
  constructor
  · apply (le_div_iff₀ hdM).2
    calc
      R / dR / 6 * dM ≤ R / dR / 6 * (2 * dR) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = R / 3 := by
        field_simp
        norm_num
      _ ≤ M := hMlo
  · apply (div_le_iff₀ hdM).2
    calc
      M ≤ 3 * R := hMhi
      _ = 6 * (R / dR) * (dR / 2) := by
        field_simp
        norm_num
      _ ≤ 6 * (R / dR) * dM := mul_le_mul_of_nonneg_left hlo (by positivity)

/-- The original live mass window gives uniform two-sided reserve
bounds at the actual logarithmic scale. -/
theorem eventually_live_reserve {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      dyadScale j / 6 ≤ reserve l.val ∧ reserve l.val ≤ 6 * dyadScale j := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop 9] with j hj l hl
  rw [← hl] at hj ⊢
  exact reserve_comparison l.val hj l.property.2.1

private theorem eventually_scalar_small :
    ∀ᶠ j : ℕ in atTop, 2 * r j ^ (11 / 20 : ℝ) ≤ dyadScale j / 24 := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow := (tendsto_rpow_atTop (show 0 < (7 / 20 : ℝ) by norm_num)).comp hr
  have hlog := hr.eventually ((isLittleO_log_rpow_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).bound
    (show 0 < (1 : ℝ) by norm_num))
  filter_upwards [eventually_ge_atTop 1, hpow.eventually_ge_atTop 48, hlog] with j hj hp hl
  let R := r j
  have hR : 0 < R := by unfold R r; positivity
  have hs : 0 < Real.sqrt (Real.log R) := Real.sqrt_pos.mpr (log_radius_pos hj)
  have hl' := (le_abs_self _).trans hl
  change Real.log R ≤ 1 * ‖R ^ (1 / 5 : ℝ)‖ at hl'
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)] at hl'
  have hroot : Real.sqrt (Real.log R) ≤ R ^ (1 / 10 : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨Real.rpow_nonneg hR.le _, ?_⟩
    rw [pow_two, ← Real.rpow_add hR, show (1 / 10 : ℝ) + 1 / 10 = 1 / 5 by norm_num]
    exact hl'
  change (48 : ℝ) ≤ R ^ (7 / 20 : ℝ) at hp
  unfold dyadScale
  apply (le_div_iff₀ (by norm_num : 0 < (24 : ℝ))).2
  apply (le_div_iff₀ hs).2
  change (2 * R ^ (11 / 20 : ℝ) * 24) * Real.sqrt (Real.log R) ≤ R
  calc
    _ = 48 * R ^ (11 / 20 : ℝ) * Real.sqrt (Real.log R) := by ring
    _ ≤ 48 * R ^ (11 / 20 : ℝ) * R ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ R ^ (7 / 20 : ℝ) * R ^ (11 / 20 : ℝ) * R ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    _ = R := by rw [← Real.rpow_add hR, ← Real.rpow_add hR]; norm_num

/-- The enlarged TT band, using the actual total clock energy window
and the maximal allowed scalar subtraction on this setting. For
enlargement take a positive lower multiplier at most one and an upper
multiplier at least one. -/
def ttBand (lo hi : ℝ) (s : IdleLaw.Setting) : Set ℝ :=
  Icc (lo * (reserve s / 2 - 2 * r s.1 ^ (11 / 20 : ℝ))) (hi * (2 * reserve s))

/-- A common enlarged TT band for all sufficiently large live settings
in a dyad. -/
def dyadBand (lo hi : ℝ) (j : ℕ) : Set ℝ :=
  Icc (lo / 24 * dyadScale j) (12 * hi * dyadScale j)

private theorem eventually_live_tt_edges {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      dyadScale j / 24 ≤ reserve l.val / 2 - 2 * r j ^ (11 / 20 : ℝ) ∧
      reserve l.val ≤ 6 * dyadScale j := by
  filter_upwards [eventually_live_reserve (B := B), eventually_scalar_small] with j hj hs l hl
  obtain ⟨hlo, hhi⟩ := hj l hl
  exact ⟨by linarith only [hlo, hs], hhi⟩

theorem eventually_live_ttBand_subset {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ttBand lo hi l.val ⊆ dyadBand lo hi j := by
  filter_upwards [eventually_live_tt_edges (B := B)] with j hj l hl d hd
  obtain ⟨hL, hU⟩ := hj l hl
  rw [ttBand, hl] at hd
  have hLower := mul_le_mul_of_nonneg_left hL hlo
  have hUpper := mul_le_mul_of_nonneg_left hU hhi
  exact ⟨by linarith only [hd.1, hLower], by linarith only [hd.2, hUpper]⟩

/-- Membership of the literal TT energy after subtracting the scalar energy,
uniformly on the original live windows. -/
theorem eventually_live_tt_energy_mem {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {lo hi : ℝ} (hlo : lo ≤ 1) (hhi : 1 ≤ hi) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ (ζ : ℝ) (ξ : Space3), ζ ∈ Icc (reserve l.val / 2) (2 * reserve l.val) →
      ‖ξ‖ ≤ 2 * r l.val.1 ^ (11 / 20 : ℝ) → ζ - ‖ξ‖ ∈ ttBand lo hi l.val := by
  filter_upwards [eventually_ge_atTop 1, eventually_live_tt_edges (B := B)] with
    j hj hEdge l hl ζ ξ hζ hξ
  have hL := (hEdge l hl).1
  have hD := dyadScale_pos hj
  rw [hl] at hξ
  rw [ttBand, hl]
  have h₁ := mul_le_mul_of_nonneg_right hlo (by linarith only [hL, hD] :
    0 ≤ reserve l.val / 2 - 2 * r j ^ (11 / 20 : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hhi (by
    have hs : 0 ≤ 2 * r j ^ (11 / 20 : ℝ) := by unfold r; positivity
    linarith only [hL, hD, hs] : 0 ≤ 2 * reserve l.val)
  exact ⟨by linarith only [h₁, hζ.1, hξ], by linarith only [h₂, hζ.2, norm_nonneg ξ]⟩

private theorem dyadScale_succ {j : ℕ} (hj : 1 ≤ j) :
    (4 / 3 : ℝ) * dyadScale j ≤ dyadScale (j + 1) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log (r (j + 1)) ≤ 2 * Real.log (r j) := by
    rw [log_radius, log_radius, Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_right (show (j : ℝ) + 1 ≤ 2 * j by linarith) hl2.le).trans_eq
      (by ring)
  let d := Real.sqrt (Real.log (r j))
  let d' := Real.sqrt (Real.log (r (j + 1)))
  have hd : 0 < d := Real.sqrt_pos.mpr (log_radius_pos hj)
  have hd' : 0 < d' := Real.sqrt_pos.mpr (log_radius_pos (by omega))
  have hroot : d' ≤ 3 / 2 * d := by
    apply (sq_le_sq₀ hd'.le (by positivity)).mp
    rw [mul_pow, show d ^ 2 = Real.log (r j) from Real.sq_sqrt (log_radius_pos hj).le,
      show d' ^ 2 = Real.log (r (j + 1)) from Real.sq_sqrt (log_radius_pos (by omega)).le]
    linarith only [hlog, log_radius_pos hj]
  change (4 / 3 : ℝ) * (r j / d) ≤ r (j + 1) / d'
  apply (le_div_iff₀ hd').2
  calc
    _ ≤ (4 / 3 : ℝ) * (r j / d) * (3 / 2 * d) :=
      mul_le_mul_of_nonneg_left hroot (by unfold r; positivity)
    _ = r (j + 1) := by
      rw [show r (j + 1) = r j * 2 from pow_succ _ _]
      field_simp
      ring

private theorem dyadScale_growth {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (4 / 3 : ℝ)^k * dyadScale j ≤ dyadScale (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (4 / 3 : ℝ) * ((4 / 3 : ℝ)^k * dyadScale j) := by rw [pow_succ]; ring
      _ ≤ (4 / 3 : ℝ) * dyadScale (j + k) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ ≤ dyadScale (j + k.succ) := dyadScale_succ (by omega)

/-- The dyad's residue in a fixed positive number of colours. -/
def colour {period : ℕ} (hp : 0 < period) (j : ℕ) : Fin period :=
  ⟨j % period, Nat.mod_lt _ hp⟩

theorem exists_residue_dyad_disjoint {lo hi : ℝ} (hlo : 0 < lo) :
    ∃ period : ℕ, ∃ hp : 0 < period, ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k →
      colour hp j = colour hp k → Disjoint (dyadBand lo hi j) (dyadBand lo hi k) := by
  have hpow : Tendsto (fun n : ℕ => (4 / 3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hpow.eventually_gt_atTop (288 * hi / lo))
  let period := n + 1
  have hp : 0 < period := Nat.succ_pos _
  have hbig := (div_lt_iff₀ hlo).1 (hn period (Nat.le_succ _))
  have hcoef : 12 * hi < lo / 24 * (4 / 3 : ℝ) ^ period := by linarith only [hbig]
  have ordered {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (heq : colour hp j = colour hp k) :
      Disjoint (dyadBand lo hi j) (dyadBand lo hi k) := by
    have hmod : Nat.ModEq period j k := congrArg Fin.val heq
    have hdvd := (Nat.modEq_iff_dvd' hjk.le).1 hmod
    have hdiff : period ≤ k - j := Nat.le_of_dvd (by omega) hdvd
    have hgrowth : (4 / 3 : ℝ) ^ period * dyadScale j ≤ dyadScale k := by
      calc
        _ ≤ (4 / 3 : ℝ) ^ (k - j) * dyadScale j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdiff) (dyadScale_pos hj).le
        _ ≤ dyadScale k := by
          simpa only [Nat.add_sub_of_le hjk.le] using dyadScale_growth hj (k - j)
    have hsep : 12 * hi * dyadScale j < lo / 24 * dyadScale k := by
      calc
        _ < (lo / 24 * (4 / 3 : ℝ) ^ period) * dyadScale j :=
          mul_lt_mul_of_pos_right hcoef (dyadScale_pos hj)
        _ = lo / 24 * ((4 / 3 : ℝ) ^ period * dyadScale j) := mul_assoc _ _ _
        _ ≤ lo / 24 * dyadScale k := mul_le_mul_of_nonneg_left hgrowth (by positivity)
    exact disjoint_left.mpr fun _ hy hz => (hy.2.trans_lt hsep).not_ge hz.1
  refine ⟨period, hp, fun j k hj hk hne heq => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ordered hj h heq
  · exact (ordered hk h heq.symm).symm

/-- A fixed finite residue colouring separates enlarged TT energy
bands of distinct sufficiently large canonical live dyads. The
modulus depends only on the two supplied multipliers. -/
theorem exists_live_residue_disjoint {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ period : ℕ, ∃ hp : 0 < period, ∃ N : ℕ,
      ∀ l t : QG.Canonical.BH.IdleLaw.Live B, N ≤ l.val.1 → N ≤ t.val.1 →
        l.val.1 ≠ t.val.1 → colour hp l.val.1 = colour hp t.val.1 →
        Disjoint (ttBand lo hi l.val) (ttBand lo hi t.val) := by
  obtain ⟨period, hp, hdis⟩ := exists_residue_dyad_disjoint (hi := hi) hlo
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_live_ttBand_subset (B := B) hlo.le hhi.le)
  refine ⟨period, hp, max 1 N, fun l t hl ht hne hc => ?_⟩
  exact (hdis l.val.1 t.val.1 ((le_max_left _ _).trans hl) ((le_max_left _ _).trans ht) hne hc).mono
    (hN l.val.1 ((le_max_right _ _).trans hl) l rfl)
    (hN t.val.1 ((le_max_right _ _).trans ht) t rfl)

end QG.Scalar.Microscopic.PhysicalPolygonDyadColours
