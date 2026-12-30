import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingPrice

/-! The normalized free-energy graphs of `sp:II:dy:medium`. Each column and its comparison
are tested on a moving incident annulus. The clock gain is kept separate from the price of
the input. -/

noncomputable section
open Filter

namespace QG.Scalar.Fields

open ScalarModel Recognition QG.Spectral
open QG.Scalar.Dynamics.Einstein (cutEntry)
open QG.Scalar.Measurements.Laboratory.PlanePrice (bound_enlarge bound_add bound_smul)

set_option autoImplicit false

structure ResponseScale where
  L : ℕ → ℝ
  R : ℕ → ℝ
  large : Tendsto L atTop atTop
  band : ∀ᶠ n in atTop, 1 ≤ R n ∧ R n ≤ (L n)^(2/3 : ℝ)

namespace ResponseScale

variable (s : ResponseScale)

def kick (n : ℕ) : ℝ := s.L n * Real.sqrt (s.R n)
def probe (n : ℕ) : ℝ := Real.sqrt (s.R n) / s.L n
def clock (n : ℕ) : ℝ := (s.R n)^3 / (s.L n)^2

theorem range : ∀ᶠ n in atTop, 1 ≤ s.R n ∧ s.R n ≤ s.L n := by
  filter_upwards [s.band, s.large.eventually_ge_atTop 1] with n hn hl
  exact ⟨hn.1, hn.2.trans (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hl (show (2/3 : ℝ) ≤ 1 by norm_num))⟩

theorem kick_nonneg : ∀ᶠ n in atTop, 0 ≤ s.kick n :=
  (s.large.eventually_ge_atTop 0).mono fun _ h => mul_nonneg h (Real.sqrt_nonneg _)

theorem probe_bounds : ∀ᶠ n in atTop, 0 ≤ s.probe n ∧ s.probe n ≤ 1 := by
  filter_upwards [s.range] with n hn
  have hL := (zero_lt_one.trans_le hn.1).trans_le hn.2
  exact ⟨div_nonneg (Real.sqrt_nonneg _) hL.le, (div_le_one hL).mpr
    (by rw [Real.sqrt_eq_rpow]; exact (Real.rpow_le_rpow_of_exponent_le hn.1
      (show (1/2 : ℝ) ≤ 1 by norm_num)).trans (by simpa only [Real.rpow_one] using hn.2))⟩

theorem clock_nonneg : ∀ᶠ n in atTop, 0 ≤ s.clock n :=
  s.range.mono fun _ h => div_nonneg (pow_nonneg (zero_le_one.trans h.1) _) (sq_nonneg _)

end ResponseScale

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {p q : ℕ → ℝ} {u v z y : ℕ → H.E}

/-- A price in all fixed orders of 1+E/R, allowing every positive
power loss in L. It can vanish, in particular at a zero input. -/
def ScaleColumn (E : Spectrum H) (s : ResponseScale) (p : ℕ → ℝ) (u : ℕ → H.E) : Prop :=
  (∀ᶠ n in atTop, 0 ≤ p n) ∧
  ∀ m : ℕ, ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ j : ℕ, j ≤ m →
    E.graphBound j (u n) ((s.R n)^j * (C * (s.L n)^ε * p n))

theorem ScaleColumn.zero (E : Spectrum H) (s : ResponseScale)
    (hp : ∀ᶠ n in atTop, 0 ≤ p n) : ScaleColumn E s p (fun _ => 0) := by
  refine ⟨hp, fun m ε _ => ⟨0, le_rfl, .of_forall fun n j _ => ?_⟩⟩
  exact ⟨0, graphMem.mpr (E.power j).graph.zero_mem, by simp⟩

theorem ScaleColumn.congr (h : ScaleColumn E s p u) (he : u =ᶠ[atTop] v) :
    ScaleColumn E s p v := by
  refine ⟨h.1, fun m ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 m ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,he] with n hn he
  rwa [← he]

theorem ScaleColumn.mono (h : ScaleColumn E s p u) (hp : p ≤ᶠ[atTop] q) :
    ScaleColumn E s q u := by
  refine ⟨h.1.mp (hp.mono fun _ a b => b.trans a), fun m ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 m ε hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hp,s.range] with n hn he hr j hj
  have hr₀ := zero_le_one.trans hr.1
  have hl₀ := hr₀.trans hr.2
  exact bound_enlarge (hn j hj) (by gcongr)

theorem ScaleColumn.add (h : ScaleColumn E s p u) (k : ScaleColumn E s p v) :
    ScaleColumn E s p (fun n => u n + v n) := by
  refine ⟨h.1, fun m ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 m ε hε
  obtain ⟨D,hD,hc⟩ := k.2 m ε hε
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [hb,hc] with n hn hn' j hj
  exact bound_enlarge (bound_add (hn j hj) (hn' j hj)) (le_of_eq (by ring))

theorem ScaleColumn.smul (h : ScaleColumn E s p u) {a : ℕ → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ K) :
    ScaleColumn E s p (fun n => a n • u n) := by
  refine ⟨h.1, fun m ε hε => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 m ε hε
  refine ⟨K*C,mul_nonneg hK hC,?_⟩
  filter_upwards [h.1,hb,ha,s.range] with n hp hn ha hr j hj
  have hr₀ := zero_le_one.trans hr.1
  have hl₀ := hr₀.trans hr.2
  exact bound_enlarge (bound_smul (a n) (hn j hj))
    ((mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq (by ring))

theorem ScaleColumn.norm (h : ScaleColumn E s p u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖u n‖ ≤ (s.L n)^ε * p n := by
  obtain ⟨C, _, hb⟩ := h.2 0 (ε/2) (half_pos hε)
  filter_upwards [hb,h.1,s.large.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (half_pos hε)).comp s.large).eventually_ge_atTop C]
    with n hn hp hl hc
  change C ≤ (s.L n)^(ε/2) at hc
  obtain ⟨w,hw,hw'⟩ := hn 0 le_rfl
  rw [Nat.cast_zero, powerZero] at hw
  rw [pow_zero, one_mul, ← hw] at hw'
  exact hw'.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hl.le _)).trans_eq
      (by rw [← Real.rpow_add hl, add_halves])) hp)

/-- The true and the ideal columns carry the same incident weight.
Their difference gains the clock comparison once. -/
structure ScalePair (E : Spectrum H) (s : ResponseScale) (p : ℕ → ℝ)
    (u v : ℕ → H.E) : Prop where
  actual : ScaleColumn E s p u
  ideal : ScaleColumn E s p v
  gap : ScaleColumn E s (s.clock * p) (fun n => u n - v n)

theorem ScalePair.same (hu : ScaleColumn E s p u) : ScalePair E s p u u := by
  refine ⟨hu, hu, ?_⟩
  simp only [sub_self]
  apply ScaleColumn.zero
  filter_upwards [s.clock_nonneg,hu.1] with n hc hp
  exact mul_nonneg hc hp

theorem ScalePair.congr (h : ScalePair E s p u v)
    (hu : u =ᶠ[atTop] z) (hv : v =ᶠ[atTop] y) : ScalePair E s p z y := by
  refine ⟨h.actual.congr hu, h.ideal.congr hv, h.gap.congr ?_⟩
  filter_upwards [hu,hv] with n a b
  rw [a,b]

theorem ScalePair.mono (h : ScalePair E s p u v) (hp : p ≤ᶠ[atTop] q) :
    ScalePair E s q u v := by
  refine ⟨h.actual.mono hp, h.ideal.mono hp, h.gap.mono ?_⟩
  filter_upwards [s.clock_nonneg,hp] with n hc h
  exact mul_le_mul_of_nonneg_left h hc

theorem ScalePair.add (h : ScalePair E s p u v) (k : ScalePair E s p z y) :
    ScalePair E s p (fun n => u n + z n) (fun n => v n + y n) := by
  refine ⟨h.actual.add k.actual, h.ideal.add k.ideal, (h.gap.add k.gap).congr ?_⟩
  exact .of_forall fun _ => by abel

theorem ScalePair.smul (h : ScalePair E s p u v) {a : ℕ → ℂ} {K : ℝ}
    (hK : 0 ≤ K) (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ K) :
    ScalePair E s p (fun n => a n • u n) (fun n => a n • v n) :=
  ⟨h.actual.smul hK ha, h.ideal.smul hK ha,
    (h.gap.smul hK ha).congr (.of_forall fun _ => smul_sub _ _ _)⟩

end QG.Scalar.Fields
