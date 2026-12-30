import QG.ScalarModel.BlackHoles.Storage
import Mathlib.Analysis.ODE.ExistUnique

/-! The positive trajectory of the normalized vacuum constraint on the full
shooting interval. The phase is a constant component of the Picard flow. -/

noncomputable section

open Set Metric
open scoped NNReal Topology

namespace QG.Scalar.Binding

abbrev ShotInterval := Icc (0 : ℝ) 1
abbrev PhaseInterval := Icc (0.5364 : ℝ) 0.5366

structure ShotTrajectory (b : ℝ) where
  p : ℝ → ℝ
  u : ℝ → ℝ
  p_zero : p 0 = 1
  u_zero : u 0 = 1
  positive : ∀ t ∈ ShotInterval, 0 < p t
  deriv_p : ∀ t ∈ ShotInterval,
    HasDerivWithinAt p (u t / (2 * b)) ShotInterval t
  deriv_u : ∀ t ∈ ShotInterval,
    HasDerivWithinAt u (-3 * t ^ 2 / (2 * b * p t ^ 7)) ShotInterval t

def ShotTrajectory.residual {b : ℝ} (s : ShotTrajectory b) : ℝ :=
  2 * s.u 1 - (s.p 1 + (s.p 1 ^ 7)⁻¹)

private lemma monotoneOn_of_derivatives {a b : ℝ} {f d : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, 0 ≤ d t) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    (fun t ht => hd t (interior_subset ht))

private lemma antitoneOn_of_derivatives {a b : ℝ} {f d : ℝ → ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t)
    (hd : ∀ t ∈ Icc a b, d t ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht => (hf t ht).continuousWithinAt)
    (fun t ht => (hf t (interior_subset ht)).mono interior_subset)
    (fun t ht => hd t (interior_subset ht))

private theorem zero_mem : (0 : ℝ) ∈ ShotInterval := by exact ⟨le_rfl, zero_le_one⟩

private theorem one_mem : (1 : ℝ) ∈ ShotInterval := by exact ⟨zero_le_one, le_rfl⟩

private lemma hasDerivAt_cube_normalized (b t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 / (2 * b)) (3 * t ^ 2 / (2 * b)) t := by
  simpa using ((hasDerivAt_id t).pow 3).div_const (2 * b)

theorem ShotTrajectory.u_antitone {b : ℝ} (s : ShotTrajectory b) (hb : 0 < b) :
    AntitoneOn s.u ShotInterval := by
  refine antitoneOn_of_derivatives s.deriv_u fun t ht => ?_
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (by have := s.positive t ht; positivity)

theorem ShotTrajectory.bounds {b : ℝ} (s : ShotTrajectory b) (hb : 1 / 2 < b) :
    ∀ t ∈ ShotInterval, 1 ≤ s.p t ∧ 1 - t ^ 3 / (2 * b) ≤ s.u t ∧ s.u t ≤ 1 := by
  have hb0 : 0 < b := by linarith
  have hden : 0 < 2 * b := by positivity
  have hanti := s.u_antitone hb0
  have hu_upper (t : ℝ) (ht : t ∈ ShotInterval) : s.u t ≤ 1 :=
    (hanti zero_mem ht ht.1).trans_eq s.u_zero
  have hlocal {z : ℝ} (hz : z ∈ ShotInterval) (huz : 0 ≤ s.u z) :
      1 ≤ s.p z ∧ 1 - z ^ 3 / (2 * b) ≤ s.u z := by
    have hsub : Icc (0 : ℝ) z ⊆ ShotInterval := Icc_subset_Icc_right hz.2
    have hz0 : (0 : ℝ) ∈ Icc (0 : ℝ) z := ⟨le_rfl, hz.1⟩
    have hzz : z ∈ Icc (0 : ℝ) z := ⟨hz.1, le_rfl⟩
    have hmono : MonotoneOn s.p (Icc (0 : ℝ) z) := by
      refine monotoneOn_of_derivatives (fun t ht => (s.deriv_p t (hsub ht)).mono hsub) ?_
      intro t ht
      exact div_nonneg (huz.trans (hanti (hsub ht) hz ht.2)) hden.le
    have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) z) : 1 ≤ s.p t :=
      s.p_zero.symm.trans_le (hmono hz0 ht ht.1)
    have hmono' : MonotoneOn (fun t => s.u t + t ^ 3 / (2 * b)) (Icc (0 : ℝ) z) := by
      refine monotoneOn_of_derivatives
        (fun t ht => ((s.deriv_u t (hsub ht)).mono hsub).add
          (hasDerivAt_cube_normalized b t).hasDerivWithinAt) ?_
      intro t ht
      have hp7 : 1 ≤ s.p t ^ 7 := one_le_pow₀ (hp t ht)
      have hle := div_le_div_of_nonneg_left (show 0 ≤ 3 * t ^ 2 by positivity) hden
        (show 2 * b ≤ 2 * b * s.p t ^ 7 by nlinarith [mul_nonneg hden.le (sub_nonneg.mpr hp7)])
      rw [neg_mul, neg_div]
      linarith
    have h := hmono' hz0 hzz hz.1
    simp only [s.u_zero, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at h
    exact ⟨hp z hzz, by linarith⟩
  have hlower_pos (t : ℝ) (ht : t ∈ ShotInterval) : 0 < 1 - t ^ 3 / (2 * b) := by
    have ht3 : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 3
    exact sub_pos.mpr ((div_lt_one hden).mpr (by linarith))
  have hupos (t : ℝ) (ht : t ∈ ShotInterval) : 0 < s.u t := by
    by_contra! h
    have hc : ContinuousOn s.u (Icc 0 t) := fun x hx =>
      ((s.deriv_u x (Icc_subset_Icc_right ht.2 hx)).mono
        (Icc_subset_Icc_right ht.2)).continuousWithinAt
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' ht.1 hc
      (show (0 : ℝ) ∈ Icc (s.u t) (s.u 0) from ⟨h, by rw [s.u_zero]; norm_num⟩)
    have hz' : z ∈ ShotInterval := Icc_subset_Icc_right ht.2 hz
    exact (not_lt_of_ge hz0.le) ((hlower_pos z hz').trans_le (hlocal hz' hz0.ge).2)
  intro t ht
  exact ⟨(hlocal ht (hupos t ht).le).1, (hlocal ht (hupos t ht).le).2, hu_upper t ht⟩

theorem ShotTrajectory.p_monotone {b : ℝ} (s : ShotTrajectory b) (hb : 1 / 2 < b) :
    MonotoneOn s.p ShotInterval := by
  refine monotoneOn_of_derivatives s.deriv_p fun t ht => ?_
  have ht3 : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 3
  have hden : 0 < 2 * b := by linarith
  have h := (div_lt_one hden).mpr (show t ^ 3 < 2 * b by linarith)
  exact div_nonneg ((sub_nonneg.mpr h.le).trans (s.bounds hb t ht).2.1) hden.le

private abbrev State := ℝ × ℝ × ℝ

private def clipUnit (x : ℝ) := min 1 (max 0 x)

private def clipInv (m x : ℝ) := (max m x)⁻¹

private lemma clipInv_nonneg {m : ℝ} (hm : 0 < m) (x : ℝ) :
    0 ≤ clipInv m x := inv_nonneg.mpr (hm.le.trans (le_max_left _ _))

private lemma clipInv_le {m : ℝ} (hm : 0 < m) (x : ℝ) :
    clipInv m x ≤ m⁻¹ := inv_anti₀ hm (le_max_left _ _)

private lemma clipUnit_nonneg (x : ℝ) : 0 ≤ clipUnit x :=
  le_min zero_le_one (le_max_left _ _)

private lemma clipUnit_le (x : ℝ) : clipUnit x ≤ 1 := min_le_left _ _

private lemma clipUnit_eq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    clipUnit x = x := by simp [clipUnit, max_eq_right hx0, min_eq_right hx1]

private lemma clipMax_lipschitz (m : ℝ) : LipschitzWith 1 (fun x : ℝ => max m x) := by
  simpa [Function.comp_def] using lipschitzWith_max.comp ((LipschitzWith.const m).prodMk
    (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)))

private lemma clipUnit_lipschitz : LipschitzWith 1 clipUnit := by
  unfold clipUnit
  simpa [Function.comp_def] using lipschitzWith_min.comp
    ((LipschitzWith.const (1 : ℝ)).prodMk (clipMax_lipschitz 0))

private lemma clipInv_lipschitz {m : ℝ} (hm : 0 < m) :
    LipschitzWith (Real.toNNReal (m ^ 2)⁻¹) (clipInv m) := by
  have hi : LipschitzOnWith (Real.toNNReal (m ^ 2)⁻¹) (fun x : ℝ => x⁻¹) (Ici m) := by
    apply (convex_Ici m).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := fun x => -(x ^ 2)⁻¹)
    · intro x hx
      exact (hasDerivAt_inv (hm.trans_le hx).ne').hasDerivWithinAt
    · intro x hx
      change ‖-(x ^ 2)⁻¹‖ ≤ (Real.toNNReal (m ^ 2)⁻¹ : ℝ)
      rw [Real.coe_toNNReal _ (by positivity), norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le hx 2)
  unfold clipInv
  simpa only [mul_one, lipschitzOnWith_univ, Function.comp_def] using
    hi.comp (clipMax_lipschitz m).lipschitzOnWith (s := univ) (fun x _ => le_max_left m x)

private lemma clipInv_half_lipschitz :
    LipschitzWith 4 (clipInv (1 / 2)) := by
  convert clipInv_lipschitz (show (0 : ℝ) < 1 / 2 by norm_num) using 1
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num

private lemma clipInv_one_lipschitz :
    LipschitzWith 1 (clipInv 1) := by
  simpa using clipInv_lipschitz (show (0 : ℝ) < 1 by norm_num)

private lemma bounded_mul_lipschitz {E : Type*} [PseudoMetricSpace E] {f g : E → ℝ}
    {A B K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B) :
    LipschitzWith (A * L + K * B) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have hfx := hf.dist_le_mul x y
  have hgx := hg.dist_le_mul x y
  rw [dist_eq_norm] at hfx hgx
  calc
    _ = ‖f x * (g x - g y) + (f x - f y) * g y‖ := by congr 1; ring
    _ ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by
      simpa only [norm_mul] using norm_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ A * (L * dist x y) + (K * dist x y) * B :=
      add_le_add (mul_le_mul (hA x) hgx (norm_nonneg _) A.coe_nonneg)
        (mul_le_mul hfx (hB y) (norm_nonneg _) (mul_nonneg K.coe_nonneg dist_nonneg))
    _ = _ := by push_cast; ring

private lemma clipInv_one_norm (x : ℝ) : ‖clipInv 1 x‖ ≤ (1 : ℝ≥0) := by
  rw [Real.norm_of_nonneg (clipInv_nonneg zero_lt_one x)]
  simpa using clipInv_le zero_lt_one x

private lemma unit_pow_lipschitz {E : Type*} [PseudoMetricSpace E] {f : E → ℝ}
    (hf : LipschitzWith 1 f) (hb : ∀ x, ‖f x‖ ≤ (1 : ℝ≥0)) (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (fun x => f x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn (x : E) : ‖f x ^ n‖ ≤ (1 : ℝ≥0) := by
      rw [norm_pow]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hb x) n
    simpa only [Nat.cast_succ, one_mul, mul_one, pow_succ, add_comm] using bounded_mul_lipschitz ih hf hn hb

private def field (t : ℝ) (v : State) : State :=
  (0, clipInv (1 / 2) v.1 * clipUnit v.2.2 / 2,
    (-3 * t ^ 2) * (clipInv (1 / 2) v.1 * clipInv 1 v.2.1 ^ 7) / 2)

private lemma field_lipschitz {t : ℝ} (ht : t ∈ ShotInterval) : LipschitzWith 36 (field t) := by
  have hb : LipschitzWith 4 (fun v : State => clipInv (1 / 2) v.1) := by
    simpa [Function.comp_def] using clipInv_half_lipschitz.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ × ℝ))
  have hp : LipschitzWith 7 (fun v : State => clipInv 1 v.2.1 ^ 7) := by
    have h : LipschitzWith 1 (fun v : State => clipInv 1 v.2.1) := by
      simpa [Function.comp_def] using clipInv_one_lipschitz.comp
        ((LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp
          (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)))
    simpa using unit_pow_lipschitz h (fun v : State => clipInv_one_norm v.2.1) 7
  have hu : LipschitzWith 1 (fun v : State => clipUnit v.2.2) := by
    simpa [Function.comp_def] using clipUnit_lipschitz.comp ((LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp
      (LipschitzWith.prod_snd (α := ℝ) (β := ℝ × ℝ)))
  have hb₂ (v : State) : ‖clipInv (1 / 2) v.1‖ ≤ (2 : ℝ≥0) := by
    rw [Real.norm_of_nonneg (clipInv_nonneg (by norm_num) _)]
    exact (clipInv_le (by norm_num : (0 : ℝ) < 1 / 2) _).trans (by norm_num)
  have hp₁ (v : State) : ‖clipInv 1 v.2.1 ^ 7‖ ≤ (1 : ℝ≥0) := by
    rw [norm_pow]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (clipInv_one_norm v.2.1) 7
  have hu₁ (v : State) : ‖clipUnit v.2.2‖ ≤ (1 : ℝ≥0) := by
    simpa [Real.norm_of_nonneg (clipUnit_nonneg _)] using clipUnit_le v.2.2
  have hc₁ (_ : State) : ‖(1 / 2 : ℝ)‖ ≤ (1 : ℝ≥0) := by norm_num
  have ht2 : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have hc₂ (_ : State) : ‖-3 * t ^ 2 / 2‖ ≤ (2 : ℝ≥0) := by
    change ‖-3 * t ^ 2 / 2‖ ≤ (2 : ℝ)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have h₁ : LipschitzWith 6 (fun v : State => (1 / 2) *
      (clipInv (1 / 2) v.1 * clipUnit v.2.2)) := by
    convert bounded_mul_lipschitz (LipschitzWith.const (1 / 2 : ℝ))
      (bounded_mul_lipschitz hb hu hb₂ hu₁) hc₁ (B := 2) ?_ using 1
    · norm_num
    · intro v
      rw [norm_mul]
      simpa using mul_le_mul (hb₂ v) (hu₁ v) (norm_nonneg _) (by norm_num)
  have h₂ : LipschitzWith 36 (fun v : State => (-3 * t ^ 2 / 2) *
      (clipInv (1 / 2) v.1 * clipInv 1 v.2.1 ^ 7)) := by
    convert bounded_mul_lipschitz (LipschitzWith.const (-3 * t ^ 2 / 2 : ℝ))
      (bounded_mul_lipschitz hb hp hb₂ hp₁) hc₂ (B := 2) ?_ using 1
    · norm_num
    · intro v
      rw [norm_mul]
      simpa using mul_le_mul (hb₂ v) (hp₁ v) (norm_nonneg _) (by norm_num)
  have h := (LipschitzWith.const (0 : ℝ)).prodMk (h₁.prodMk h₂)
  rw [max_eq_right (show (6 : ℝ≥0) ≤ 36 by norm_num), max_eq_right zero_le] at h
  convert h using 1
  ext v <;> simp only [field] <;> ring

private lemma field_bound {t : ℝ} (ht : t ∈ ShotInterval) (v : State) :
    ‖field t v‖ ≤ 3 := by
  have hb0 : 0 ≤ clipInv (1 / 2) v.1 := clipInv_nonneg (by norm_num) _
  have hb2 : clipInv (1 / 2) v.1 ≤ 2 :=
    (clipInv_le (show (0 : ℝ) < 1 / 2 by norm_num) _).trans (by norm_num)
  have hp0 : 0 ≤ clipInv 1 v.2.1 := clipInv_nonneg zero_lt_one _
  have hp1 : clipInv 1 v.2.1 ^ 7 ≤ 1 := by
    have h : clipInv 1 v.2.1 ≤ 1 := by simpa using clipInv_le zero_lt_one v.2.1
    simpa using pow_le_pow_left₀ hp0 h 7
  have hu := mul_le_mul hb2 (clipUnit_le v.2.2) (clipUnit_nonneg _) (by norm_num)
  have hp := mul_le_mul hb2 hp1 (pow_nonneg hp0 _) (by norm_num)
  have ht2 : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have hprod := mul_le_mul ht2 hp (mul_nonneg hb0 (pow_nonneg hp0 _)) zero_le_one
  simp only [field, Prod.norm_def, norm_zero, max_le_iff, Real.norm_eq_abs, abs_le]
  constructor
  · norm_num
  constructor <;> constructor <;> nlinarith [mul_nonneg hb0 (clipUnit_nonneg v.2.2),
    mul_nonneg (sq_nonneg t) (mul_nonneg hb0 (pow_nonneg hp0 7))]

private abbrev initial (b : ℝ) : State := (b, 1, 1)

private lemma initial_mem {b : ℝ} (hb : b ∈ PhaseInterval) :
    initial b ∈ closedBall (initial 0) 1 := by
  rw [mem_closedBall, dist_eq_norm]
  have h0 : 0 ≤ b := by linarith [hb.1]
  have h1 : b ≤ 1 := by linarith [hb.2]
  simpa [initial, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg h0] using h1

private theorem clipped_flow :
    ∃ v : State → ℝ → State,
      (∀ x ∈ closedBall (initial 0) 1, v x 0 = x ∧
        ∀ t ∈ ShotInterval, HasDerivWithinAt (v x) (field t (v x t)) ShotInterval t) ∧
      (∀ t ∈ ShotInterval, ContinuousOn (v · t) (closedBall (initial 0) 1)) := by
  have hPicard : IsPicardLindelof field (⟨0, zero_mem⟩ : ShotInterval)
      (initial 0) 4 1 3 36 := by
    refine ⟨fun t ht => (field_lipschitz ht).lipschitzOnWith, ?_, ?_, ?_⟩
    · intro x _
      unfold field
      fun_prop
    · intro t ht x _
      exact field_bound ht x
    · change (3 : ℝ) * max (1 - 0) (0 - 0) ≤ 4 - 1
      norm_num
  obtain ⟨v, hv, _, hc⟩ := hPicard.exists_forall_mem_closedBall_eq_hasDerivWithinAt_lipschitzOnWith
  exact ⟨v, hv, fun t ht => (hc t ht).continuousOn⟩

private def flow := Classical.choose clipped_flow

private theorem flow_spec {b : ℝ} (hb : b ∈ PhaseInterval) :
    flow (initial b) 0 = initial b ∧
      ∀ t ∈ ShotInterval, HasDerivWithinAt (flow (initial b))
        (field t (flow (initial b) t)) ShotInterval t :=
  (Classical.choose_spec clipped_flow).1 _ (initial_mem hb)

private theorem flow_continuousOn (t : ℝ) (ht : t ∈ ShotInterval) :
    ContinuousOn (fun b : ℝ => flow (initial b) t) PhaseInterval := by
  have hc : Continuous (fun b : ℝ => initial b) := by unfold initial; fun_prop
  exact ((Classical.choose_spec clipped_flow).2 t ht).comp hc.continuousOn
    (fun _ hb => initial_mem hb)

private theorem flow_parameter {b : ℝ} (hb : b ∈ PhaseInterval) {t : ℝ}
    (ht : t ∈ ShotInterval) : (flow (initial b) t).1 = b := by
  let v := flow (initial b)
  have h0 : (v 0).1 = b := congrArg Prod.fst (flow_spec hb).1
  have hd (r : ℝ) (hr : r ∈ ShotInterval) : HasDerivWithinAt
      (fun r => (v r).1) 0 ShotInterval r :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt r ((flow_spec hb).2 r hr)
  have hm := monotoneOn_of_derivatives hd (fun _ _ => le_rfl)
  have ha := antitoneOn_of_derivatives hd (fun _ _ => le_rfl)
  exact (le_antisymm (ha zero_mem ht ht.1) (hm zero_mem ht ht.1)).trans h0

private lemma half_lt_phase {b : ℝ} (hb : b ∈ PhaseInterval) : 1 / 2 < b := by
  linarith [hb.1]

private theorem unclip_flow {b : ℝ} (hb : b ∈ PhaseInterval) :
    let p := fun t => (flow (initial b) t).2.1
    let u := fun t => (flow (initial b) t).2.2
    (∀ t ∈ ShotInterval, 1 ≤ p t) ∧
      (∀ t ∈ ShotInterval, HasDerivWithinAt p (u t / (2 * b)) ShotInterval t) ∧
      (∀ t ∈ ShotInterval, HasDerivWithinAt u (-3 * t ^ 2 / (2 * b * p t ^ 7)) ShotInterval t) := by
  let p := fun t => (flow (initial b) t).2.1
  let u := fun t => (flow (initial b) t).2.2
  change (∀ t ∈ ShotInterval, 1 ≤ p t) ∧ _
  have hp0 : p 0 = 1 := congrArg (fun x : State => x.2.1) (flow_spec hb).1
  have hu0 : u 0 = 1 := congrArg (fun x : State => x.2.2) (flow_spec hb).1
  have hb0 : 0 < b := by linarith [half_lt_phase hb]
  have hd : 0 < 2 * b := by positivity
  have hclip (t : ℝ) (ht : t ∈ ShotInterval) :
      clipInv (1 / 2) (flow (initial b) t).1 = b⁻¹ := by
    rw [flow_parameter hb ht, clipInv, max_eq_right (half_lt_phase hb).le]
  have hdp (t : ℝ) (ht : t ∈ ShotInterval) :
      HasDerivWithinAt p (clipUnit (u t) / (2 * b)) ShotInterval t := by
    have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivWithinAt t ((flow_spec hb).2 t ht)
    convert h using 1 <;> try rfl
    change _ = clipInv (1 / 2) (flow (initial b) t).1 * clipUnit (u t) / 2
    rw [hclip t ht]
    field_simp
  have hp (t : ℝ) (ht : t ∈ ShotInterval) : 1 ≤ p t := by
    have hm := monotoneOn_of_derivatives hdp
      (fun t _ => div_nonneg (clipUnit_nonneg (u t)) hd.le)
    exact hp0.symm.trans_le (hm zero_mem ht ht.1)
  have hdu (t : ℝ) (ht : t ∈ ShotInterval) :
      HasDerivWithinAt u (-3 * t ^ 2 / (2 * b * p t ^ 7)) ShotInterval t := by
    have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivWithinAt t ((flow_spec hb).2 t ht)
    convert h using 1 <;> try rfl
    change _ = (-3 * t ^ 2) * (clipInv (1 / 2) (flow (initial b) t).1 *
      clipInv 1 (p t) ^ 7) / 2
    rw [hclip t ht, clipInv, max_eq_right (hp t ht)]
    field_simp
  have ha := antitoneOn_of_derivatives hdu (fun t ht =>
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
      (by have := hp t ht; positivity))
  have hl : MonotoneOn (fun t => u t + t ^ 3 / (2 * b)) ShotInterval := by
    refine monotoneOn_of_derivatives
      (fun t ht => (hdu t ht).add (hasDerivAt_cube_normalized b t).hasDerivWithinAt) ?_
    intro t ht
    have hp7 : 1 ≤ p t ^ 7 := one_le_pow₀ (hp t ht)
    have hs := div_le_div_of_nonneg_left (show 0 ≤ 3 * t ^ 2 by positivity) hd
      (show 2 * b ≤ 2 * b * p t ^ 7 by nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hp7)])
    rw [neg_mul, neg_div]
    linarith
  refine ⟨hp, ?_, hdu⟩
  intro t ht
  have h := hl zero_mem ht ht.1
  simp only [hu0, zero_pow (by decide : 3 ≠ 0), zero_div, add_zero] at h
  have ht3 : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 3
  have hfrac := (div_lt_one hd).mpr (show t ^ 3 < 2 * b by linarith [half_lt_phase hb])
  have hU0 : 0 ≤ u t := by linarith
  have hU1 : u t ≤ 1 := (ha zero_mem ht ht.1).trans_eq hu0
  simpa only [clipUnit_eq hU0 hU1] using hdp t ht

/-- The trajectory uses one continuous flow for the whole parameter interval. -/
def shotTrajectory (b : ℝ) (hb : b ∈ PhaseInterval) : ShotTrajectory b where
  p t := (flow (initial b) t).2.1
  u t := (flow (initial b) t).2.2
  p_zero := congrArg (fun x : State => x.2.1) (flow_spec hb).1
  u_zero := congrArg (fun x : State => x.2.2) (flow_spec hb).1
  positive t ht := zero_lt_one.trans_le ((unclip_flow hb).1 t ht)
  deriv_p := (unclip_flow hb).2.1
  deriv_u := (unclip_flow hb).2.2

private theorem trajectory_unique {b : ℝ} (hb : b ∈ PhaseInterval) (s s' : ShotTrajectory b) :
    EqOn (fun t => (b, s.p t, s.u t)) (fun t => (b, s'.p t, s'.u t)) ShotInterval := by
  have hb' := half_lt_phase hb
  have hderiv (q : ShotTrajectory b) (t : ℝ) (ht : t ∈ ShotInterval) :
      HasDerivWithinAt (fun t => (b, q.p t, q.u t))
        (field t (b, q.p t, q.u t)) ShotInterval t := by
    have h := (hasDerivWithinAt_const t ShotInterval b).prodMk
      ((q.deriv_p t ht).prodMk (q.deriv_u t ht))
    have hq := q.bounds hb' t ht
    have ht3 : t ^ 3 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 3
    have hden : 0 < 2 * b := by linarith
    have hu : 0 ≤ q.u t :=
      (sub_nonneg.mpr ((div_lt_one hden).mpr (by linarith)).le).trans hq.2.1
    convert h using 1
    simp only [field, clipInv, max_eq_right hb'.le, max_eq_right hq.1, clipUnit_eq hu hq.2.2]
    simp only [Prod.mk.injEq, true_and]
    constructor <;> field_simp
  have hright (q : ShotTrajectory b) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt (fun t => (b, q.p t, q.u t))
        (field t (b, q.p t, q.u t)) (Ici t) t := by
    apply (hderiv q t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    rw [← nhdsWithin_Icc_eq_nhdsGE ht.2]
    exact Filter.mem_of_superset self_mem_nhdsWithin (Icc_subset_Icc_left ht.1)
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => univ)
    (fun t ht => (field_lipschitz (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hderiv s t ht).continuousWithinAt) (hright s) (by simp)
    (fun t ht => (hderiv s' t ht).continuousWithinAt) (hright s') (by simp)
    (by simp only [s.p_zero, s.u_zero, s'.p_zero, s'.u_zero])

/-- Residual in the normalization of the frozen endpoint equation. -/
def shotResidual (b : ℝ) : ℝ :=
  let v := flow (initial b) 1
  2 * v.2.2 - (v.2.1 + (v.2.1 ^ 7)⁻¹)

theorem shotResidual_eq {b : ℝ} (hb : b ∈ PhaseInterval) (s : ShotTrajectory b) :
    shotResidual b = s.residual := by
  have h := trajectory_unique hb (shotTrajectory b hb) s one_mem
  have hp := congrArg (fun x : State => x.2.1) h
  have hu := congrArg (fun x : State => x.2.2) h
  change (flow (initial b) 1).2.1 = s.p 1 at hp
  change (flow (initial b) 1).2.2 = s.u 1 at hu
  rw [shotResidual, ShotTrajectory.residual, hp, hu]

theorem shotResidual_continuousOn : ContinuousOn shotResidual PhaseInterval := by
  have hc := flow_continuousOn 1 one_mem
  have hp := hc.snd.fst
  have hu := hc.snd.snd
  have hne (b : ℝ) (hb : b ∈ PhaseInterval) : (flow (initial b) 1).2.1 ^ 7 ≠ 0 :=
    pow_ne_zero _ ((shotTrajectory b hb).positive 1 one_mem).ne'
  exact (continuousOn_const.mul hu).sub (hp.add ((hp.pow 7).inv₀ hne))

theorem shoots_iff_shotResidual_eq_zero {b : ℝ} (hb : b ∈ PhaseInterval) :
    QG.ScalarModel.BH.shoots b ↔ shotResidual b = 0 := by
  constructor
  · rintro ⟨p, u, hp, hu, hend, h⟩
    let s : ShotTrajectory b := ⟨p, u, hp, hu, fun t ht => (h t ht).1,
      fun t ht => (h t ht).2.1, fun t ht => (h t ht).2.2⟩
    rw [shotResidual_eq hb s, ShotTrajectory.residual, sub_eq_zero]
    simpa only [zpow_neg, zpow_ofNat] using hend
  · intro h
    let s := shotTrajectory b hb
    rw [shotResidual_eq hb s, ShotTrajectory.residual, sub_eq_zero] at h
    exact ⟨s.p, s.u, s.p_zero, s.u_zero, by simpa only [zpow_neg, zpow_ofNat] using h,
      fun t ht => ⟨s.positive t ht, s.deriv_p t ht, s.deriv_u t ht⟩⟩

theorem exists_least_shooting_parameter
    (hleft : shotResidual 0.5364 ≤ 0) (hright : 0 ≤ shotResidual 0.5366) :
    ∃ b, IsLeast {b | b ∈ PhaseInterval ∧ QG.ScalarModel.BH.shoots b} b := by
  have hset : {b | b ∈ PhaseInterval ∧ QG.ScalarModel.BH.shoots b} =
      {b | b ∈ PhaseInterval ∧ shotResidual b = 0} := by
    ext b
    exact and_congr_right (fun hb => shoots_iff_shotResidual_eq_zero hb)
  rw [hset]
  have hc : IsClosed {b | b ∈ PhaseInterval ∧ shotResidual b = 0} :=
    isClosed_Icc.isClosed_eq shotResidual_continuousOn continuousOn_const
  have hcompact : IsCompact {b | b ∈ PhaseInterval ∧ shotResidual b = 0} :=
    isCompact_Icc.of_isClosed_subset hc (fun _ hb => hb.1)
  obtain ⟨b, hb, h⟩ := intermediate_value_Icc (by norm_num : (0.5364 : ℝ) ≤ 0.5366)
    shotResidual_continuousOn (show (0 : ℝ) ∈ Icc (shotResidual 0.5364) (shotResidual 0.5366)
      from ⟨hleft, hright⟩)
  exact hcompact.exists_isLeast ⟨b, hb, h⟩

/-- One-cell comparison for the first equation, with (u) decreasing. -/
theorem ShotTrajectory.p_step {b x y : ℝ} (s : ShotTrajectory b) (hb : 0 < b)
    (hx : x ∈ ShotInterval) (hy : y ∈ ShotInterval) (hxy : x ≤ y) :
    s.p x + (y - x) * s.u y / (2 * b) ≤ s.p y ∧
    s.p y ≤ s.p x + (y - x) * s.u x / (2 * b) := by
  have hsub : Icc x y ⊆ ShotInterval := Icc_subset_Icc hx.1 hy.2
  have hx' : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hy' : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have ha := s.u_antitone hb
  have hl : MonotoneOn (fun t => s.p t - t * (s.u y / (2 * b))) (Icc x y) := by
    refine monotoneOn_of_derivatives (fun t ht =>
      ((s.deriv_p t (hsub ht)).mono hsub).sub
        ((hasDerivAt_id t).mul_const _).hasDerivWithinAt) ?_
    intro t ht
    simp only [one_mul]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (ha (hsub ht) hy ht.2) (by positivity))
  have hu : AntitoneOn (fun t => s.p t - t * (s.u x / (2 * b))) (Icc x y) := by
    refine antitoneOn_of_derivatives (fun t ht =>
      ((s.deriv_p t (hsub ht)).mono hsub).sub
        ((hasDerivAt_id t).mul_const _).hasDerivWithinAt) ?_
    intro t ht
    simp only [one_mul]
    exact sub_nonpos.mpr (div_le_div_of_nonneg_right (ha hx (hsub ht) ht.1) (by positivity))
  constructor
  · calc
      _ = s.p x - x * (s.u y / (2 * b)) + y * (s.u y / (2 * b)) := by ring
      _ ≤ s.p y - y * (s.u y / (2 * b)) + y * (s.u y / (2 * b)) :=
        add_le_add_left (hl hx' hy' hxy) _
      _ = _ := by ring
  · calc
      _ = s.p y - y * (s.u x / (2 * b)) + y * (s.u x / (2 * b)) := by ring
      _ ≤ s.p x - x * (s.u x / (2 * b)) + y * (s.u x / (2 * b)) :=
        add_le_add_left (hu hx' hy' hxy) _
      _ = _ := by ring

/-- One-cell comparison for the second equation, with (p) increasing. -/
theorem ShotTrajectory.u_step {b x y L U : ℝ} (s : ShotTrajectory b) (hb : 1 / 2 < b)
    (hx : x ∈ ShotInterval) (hy : y ∈ ShotInterval) (hxy : x ≤ y)
    (hL0 : 0 < L) (hL : L ≤ s.p x) (hU : s.p y ≤ U) :
    s.u x - (y ^ 3 - x ^ 3) / (2 * b * L ^ 7) ≤ s.u y ∧
    s.u y ≤ s.u x - (y ^ 3 - x ^ 3) / (2 * b * U ^ 7) := by
  have hsub : Icc x y ⊆ ShotInterval := Icc_subset_Icc hx.1 hy.2
  have hx' : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  have hy' : y ∈ Icc x y := ⟨hxy, le_rfl⟩
  have hb0 : 0 < b := by linarith
  have hU0 : 0 < U := (s.positive y hy).trans_le hU
  have hm := s.p_monotone hb
  have hc (q t : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ 3 / q) (3 * t ^ 2 / q) t := by
    simpa using ((hasDerivAt_id t).pow 3).div_const q
  have hl : MonotoneOn (fun t => s.u t + t ^ 3 / (2 * b * L ^ 7)) (Icc x y) := by
    refine monotoneOn_of_derivatives (fun t ht =>
      ((s.deriv_u t (hsub ht)).mono hsub).add (hc _ _).hasDerivWithinAt) ?_
    intro t ht
    have hLp := hL.trans (hm hx (hsub ht) ht.1)
    have hden : 2 * b * L ^ 7 ≤ 2 * b * s.p t ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0.le hLp _) (by positivity)
    have h := div_le_div_of_nonneg_left (show 0 ≤ 3 * t ^ 2 by positivity)
      (by positivity : 0 < 2 * b * L ^ 7) hden
    rw [neg_mul, neg_div]
    linarith
  have hu : AntitoneOn (fun t => s.u t + t ^ 3 / (2 * b * U ^ 7)) (Icc x y) := by
    refine antitoneOn_of_derivatives (fun t ht =>
      ((s.deriv_u t (hsub ht)).mono hsub).add (hc _ _).hasDerivWithinAt) ?_
    intro t ht
    have hp := s.positive t (hsub ht)
    have hpU := (hm (hsub ht) hy ht.2).trans hU
    have hden : 2 * b * s.p t ^ 7 ≤ 2 * b * U ^ 7 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpU _) (by positivity)
    have h := div_le_div_of_nonneg_left (show 0 ≤ 3 * t ^ 2 by positivity)
      (by positivity : 0 < 2 * b * s.p t ^ 7) hden
    rw [neg_mul, neg_div]
    linarith
  constructor
  · have h := hl hx' hy' hxy
    rw [sub_div]
    change s.u x + x ^ 3 / (2 * b * L ^ 7) ≤ s.u y + y ^ 3 / (2 * b * L ^ 7) at h
    linarith
  · have h := hu hx' hy' hxy
    rw [sub_div]
    change s.u y + y ^ 3 / (2 * b * U ^ 7) ≤ s.u x + x ^ 3 / (2 * b * U ^ 7) at h
    linarith

end QG.Scalar.Binding
