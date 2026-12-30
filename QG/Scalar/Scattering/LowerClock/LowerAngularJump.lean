import QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail

/-! Exponential decay of the lower angular operator between sharp occupations. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass
open Canonical.LowerClock (cut)

variable {c : Constants} {x : Realized c}

open private lowerClock_ordinary_exp_bound from QG.Scalar.Scattering.LowerClock.LowerClockGatedOrdinarySum
open private lowerClock_zeroLift from QG.Scalar.Scattering.LowerClock.LowerClockGatedSum
open private lowerClock_originalHigh lowerClock_otherHigh from QG.Scalar.Scattering.LowerClock.LowerClockBandDomain
open private lowerClock_cut_contract from QG.Scalar.Scattering.LowerClock.LowerClockOccupationTail
open private lowerClock_band_lift_zero_right from QG.Scalar.Scattering.LowerClock.LowerClockBandCore

private theorem lowerAngular_ordinaryMajorant (p : Packets x) (d : Data)
    (A : CollisionData) (hrows : LowerOrdinaryRows p A) (ϑ : Cutoff)
    {B : ℝ} (hB : 0 < B) :
    ∃ g : ℕ → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧
      ∀ N u v r s n, 2 ≤ r → 2 ≤ s →
        let U := LowerClock.cut x B N u
        let V := LowerClock.cut x B N v
        ‖RadialForms.lifted x (RadialForms.active p ϑ (some (width d 0)) (block d A c 0 r s))
          n U V‖ ≤ Real.exp (-(r : ℝ)) * Real.exp (-(s : ℝ)) * g n * (‖U‖ * ‖V‖) := by
  let G (n : ℕ) := (2 : ℝ)^n * (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n
  let C := c.vertex * occupationRadialBound ϑ / 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity [vertex_pos c, occupationRadialBound_nonneg ϑ]
  refine ⟨fun n => G n * C, (lowerClock_summable_gate_weight c B hB).mul_right C,
    fun n => ?_, ?_⟩
  · dsimp only [G]
    positivity [(gateActiveCap_pos (c := c) hB n).le]
  intro N u v r s n hr hs U V
  have hr' : r = 2 + (r - 2) := by omega
  have hs' : s = 2 + (s - 2) := by omega
  let K := C * ‖U‖ * ‖V‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  rw [hr', hs']
  refine (lowerClock_ordinarySections_bound p A hrows ϑ (r-2) (s-2) n N hB u v).2.trans ?_
  have hp := coefficient_le_exp_count (2+(r-2)) (2+(s-2)) n
  have he := lowerClock_ordinary_exp_bound (show 2 ≤ 2+(r-2) by omega) (show 2 ≤ 2+(s-2) by omega)
  have hcap : 0 ≤ (Fintype.card (Spins n) : ℝ) * gateActiveCap c B n :=
    mul_nonneg (Nat.cast_nonneg _) (gateActiveCap_pos (c := c) hB n).le
  calc
    _ = (RadialForms.coefficient (2+(r-2)) (2+(s-2)) n * Real.exp (-↑(2+(r-2)+(2+(s-2)))^3)) *
      ((Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) * K := by dsimp only [K, C, U, V]; ring
    _ ≤ (((2 : ℝ)^(2+(r-2)+(2+(s-2))) * Real.exp (-↑(2+(r-2)+(2+(s-2)))^3)) * (2 : ℝ)^n) *
      ((Fintype.card (Spins n) : ℝ) * gateActiveCap c B n) * K := by
      rw [mul_right_comm ((2 : ℝ)^(2+(r-2)+(2+(s-2)))), ← pow_add]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)) hcap) hK
    _ ≤ _ := by
      have hn : 0 ≤ (2 : ℝ)^n := by positivity
      have h := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hn) hcap) hK
      convert h using 1
      dsimp only [G, K]
      ring

private theorem lowerAngular_cut_wave_zero {B : ℝ} {i a N : ℕ} {v : x.H.E}
    (hi : x.F.number.P {(i : ℝ)} v = v) (ha : a ≠ i) :
    x.F.wave a (cut x B N v) =ᵐ[volume] 0 := by
  have hw := x.F.count _ (measurableSet_singleton (i : ℝ)) a v
  rw [hi] at hw
  filter_upwards [LowerClock.cut_wave x B N a v, hw] with k hcut hv
  have hv₀ : x.F.wave a v k = 0 := by
    simpa only [mem_singleton_iff, Nat.cast_inj, ha, ite_false] using hv
  simp [hcut, hv₀]

private theorem lowerAngular_band_sharp (p : Packets x) (A : CollisionData)
    (ϑ : Cutoff) (d : Data) {B : ℝ} (hB : B ∈ Ioo 0 (min (c.mass/2) c.vertex⁻¹))
    (hr : A.ratio = ratio) (hs : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (b N i j : ℕ) (v w : x.H.E)
    (hi : x.F.number.P {(i : ℝ)} v = v) (hj : x.F.number.P {(j : ℝ)} w = w) :
    LowerClock.band p A ϑ d b N (cut x B N v) (cut x B N w) =
      if i ∈ Finset.Icc 2 N ∧ j ∈ Finset.Icc 2 N then
        ∑ n ∈ Finset.range (min i j-1), RadialForms.lifted x
          (RadialForms.active p ϑ (some (width d b)) (block d A c b (i-n) (j-n))) n
          (cut x B N v) (cut x B N w)
      else 0 := by
  let U := cut x B N v
  let V := cut x B N w
  let f (a e n : ℕ) := RadialForms.lifted x
    (RadialForms.active p ϑ (some (width d b)) (block d A c b (a-n) (e-n))) n U V
  have hsec := lowerClock_allBandDomain p d A hr hs hrows ϑ hB b N v w
  have hsec' := lowerClock_allBandDomain p d A hr hs hrows ϑ hB b N w v
  have hzero (a e n : ℕ) (ha : a ∈ Finset.Icc 2 N) (he : e ∈ Finset.Icc 2 N)
      (hn : n ∈ Finset.range (min a e-1)) (h : a ≠ i ∨ e ≠ j) : f a e n = 0 := by
    have hn' := Finset.mem_range.mp hn
    rcases h with h | h
    · have hw : x.F.wave ((a-n)+n) U =ᵐ[volume] 0 := by
        rw [Nat.sub_add_cancel (show n ≤ a by omega)]
        exact lowerAngular_cut_wave_zero hi h
      exact lowerClock_lifted_zero_left p (by omega) (by omega) ϑ
        (w := some (width d b)) (width_bounds d b) _ n U V hw (hsec a ha e he n hn)
    · have hw : x.F.wave ((e-n)+n) V =ᵐ[volume] 0 := by
        rw [Nat.sub_add_cancel (show n ≤ e by omega)]
        exact lowerAngular_cut_wave_zero hj h
      exact lowerClock_band_lift_zero_right p A ϑ d b (by omega) (by omega) n U V hw
        (hsec' e he a ha n (by rwa [min_comm]))
  change (∑ a ∈ Finset.Icc 2 N, ∑ e ∈ Finset.Icc 2 N,
    ∑ n ∈ Finset.range (min a e-1), f a e n) =
    if i ∈ Finset.Icc 2 N ∧ j ∈ Finset.Icc 2 N then ∑ n ∈ _, f i j n else 0
  by_cases hi' : i ∈ Finset.Icc 2 N
  · rw [Finset.sum_eq_single_of_mem i hi']
    · by_cases hj' : j ∈ Finset.Icc 2 N
      · rw [ite_eq_left ⟨hi', hj'⟩, Finset.sum_eq_single_of_mem j hj']
        exact fun e he hne => Finset.sum_eq_zero fun n hn => hzero i e n hi' he hn (.inr hne)
      · rw [ite_eq_right (fun h => hj' h.2)]
        exact Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun n hn =>
          hzero i e n hi' he hn (.inr (fun heq => hj' (heq ▸ he)))
    · exact fun a ha hne => Finset.sum_eq_zero fun e he => Finset.sum_eq_zero fun n hn =>
        hzero a e n ha he hn (.inl hne)
  · rw [ite_eq_right (fun h => hi' h.1)]
    exact Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun e he =>
      Finset.sum_eq_zero fun n hn => hzero a e n ha he hn (.inl (fun heq => hi' (heq ▸ ha)))

private theorem lowerAngular_positiveBlock_zero (A : CollisionData) (d : Data)
    {i j n b : ℕ} (hb : b ≠ 0) (hn : n ∈ Finset.range (min i j-1))
    (hgap : 1 < |(i : ℝ)-j|) : block d A c b (i-n) (j-n) = 0 := by
  have hn' := Finset.mem_range.mp hn
  have hri : 2 ≤ i-n := by omega
  have hrj : 2 ≤ j-n := by omega
  have hlarge : 4 ≤ i-n ∨ 4 ≤ j-n := by
    by_contra! h
    have hi₀ : 2 ≤ ((i-n : ℕ) : ℝ) := by exact_mod_cast hri
    have hj₀ : 2 ≤ ((j-n : ℕ) : ℝ) := by exact_mod_cast hrj
    have hi₁ : ((i-n : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show i-n ≤ 3 by omega)
    have hj₁ : ((j-n : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show j-n ≤ 3 by omega)
    rw [Nat.cast_sub (show n ≤ i by omega)] at hi₀ hi₁
    rw [Nat.cast_sub (show n ≤ j by omega)] at hj₀ hj₁
    exact hgap.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)
  obtain ⟨k, rfl⟩ : ∃ k, b = k+1 := ⟨b-1, by omega⟩
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m := ⟨k/2, by omega⟩
    rw [block_original]
    exact lowerClock_originalHigh A c _ hri hrj hlarge
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2*m+1 := ⟨k/2, by omega⟩
    rw [block_other]
    exact lowerClock_otherHigh A c _ hri hrj hlarge

private theorem lowerAngular_decay_le {i j n : ℕ} (hn : n ∈ Finset.range (min i j-1)) :
    Real.exp (-((i-n : ℕ) : ℝ)) * Real.exp (-((j-n : ℕ) : ℝ)) ≤ Real.exp (-|(i : ℝ)-j|) := by
  have hn' := Finset.mem_range.mp hn
  have hi : (n : ℝ) ≤ i := by exact_mod_cast (show n ≤ i by omega)
  have hj : (n : ℝ) ≤ j := by exact_mod_cast (show n ≤ j by omega)
  rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_sub (show n ≤ i by omega),
    Nat.cast_sub (show n ≤ j by omega)]
  have h : |(i : ℝ)-(j : ℝ)| ≤ ((i : ℝ)-(n : ℝ)) + ((j : ℝ)-(n : ℝ)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

/-- The gated lower angular operator has exponential decay between sharp
number projections. -/
theorem lowerAngularJump {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : Data} {B : ℝ}
    (G : LowerClockGatedOperator p A ϑ d B) (hr : A.ratio = ratio) (hs : A.Rs ≤ 1/2)
    (hrows : LowerOrdinaryRows p A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : ℕ) (v w : collisionCoreSubmodule x),
      x.F.number.P {(i : ℝ)} v = v → x.F.number.P {(j : ℝ)} w = w →
      ‖⟪(w : x.H.E), G.op v⟫_ℂ‖ ≤ C * Real.exp (-|(i : ℝ)-j|) * ‖v‖ * ‖w‖ := by
  obtain ⟨g, hg, hg₀, hmajor⟩ := lowerAngular_ordinaryMajorant p d A hrows ϑ G.energy.1
  let C := max (Real.exp 1 * ‖G.op‖) (∑' n, g n)
  have hC : 0 ≤ C := (tsum_nonneg hg₀).trans (le_max_right _ _)
  refine ⟨C, hC, fun i j v w hi hj => ?_⟩
  let E := Real.exp (-|(i : ℝ)-j|)
  by_cases hgap : |(i : ℝ)-j| ≤ 1
  · have hdecay : 1 ≤ Real.exp 1 * E := by
      dsimp only [E]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hscale : ‖G.op‖ ≤ C * E := by
      calc
        _ = ‖G.op‖ * 1 := by rw [mul_one]
        _ ≤ ‖G.op‖ * (Real.exp 1 * E) := mul_le_mul_of_nonneg_left hdecay (norm_nonneg _)
        _ = (Real.exp 1 * ‖G.op‖) * E := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
    calc
      _ ≤ ‖(w : x.H.E)‖ * ‖G.op v‖ := norm_inner_le_norm _ _
      _ ≤ ‖(w : x.H.E)‖ * (‖G.op‖ * ‖(v : x.H.E)‖) :=
        mul_le_mul_of_nonneg_left (G.op.le_opNorm _) (norm_nonneg _)
      _ = ‖G.op‖ * ‖v‖ * ‖w‖ := by change _ = ‖G.op‖ * ‖(v : x.H.E)‖ * ‖(w : x.H.E)‖; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)) (norm_nonneg _)
  have hfar := lt_of_not_ge hgap
  let N := max v.property.choose w.property.choose
  have hv : finiteCount x N v :=
    finiteCount_mono (le_max_left _ _) v.property.choose_spec.choose_spec.2
  have hw : finiteCount x N w :=
    finiteCount_mono (le_max_right _ _) w.property.choose_spec.choose_spec.2
  let U := cut x B N v
  let V := cut x B N w
  have hsharp := fun b => lowerAngular_band_sharp p A ϑ d G.energy hr hs hrows b N i j
    (v : x.H.E) (w : x.H.E) hi hj
  have hpositive (b : ℕ) (hb : b ≠ 0) : LowerClock.band p A ϑ d b N U V = 0 := by
    rw [hsharp b]
    split
    · exact Finset.sum_eq_zero fun n hn => lowerClock_zeroLift p ϑ (some (width d b))
        (lowerAngular_positiveBlock_zero A d hb hn hfar) n U V
    · rfl
  have hentry := G.entry N v w hv hw
  have hinner : ⟪(w : x.H.E), G.op v⟫_ℂ = LowerClock.band p A ϑ d 0 N U V := by
    apply hentry.unique
    refine (hasSum_ite_eq 0 (LowerClock.band p A ϑ d 0 N U V)).congr_fun fun b => ?_
    by_cases hb : b = 0
    · subst b
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hb, hpositive b hb]
  rw [hinner, hsharp 0]
  split
  · have hbound (n : ℕ) (hn : n ∈ Finset.range (min i j-1)) :
        ‖RadialForms.lifted x
          (RadialForms.active p ϑ (some (width d 0)) (block d A c 0 (i-n) (j-n))) n U V‖ ≤
          E * g n * (‖U‖ * ‖V‖) := by
      have hn' := Finset.mem_range.mp hn
      refine (hmajor N v w (i-n) (j-n) n (by omega) (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (lowerAngular_decay_le hn) (hg₀ n)) (by positivity)
    have hprod : ‖U‖ * ‖V‖ ≤ ‖v‖ * ‖w‖ :=
      mul_le_mul (lowerClock_cut_contract B N _) (lowerClock_cut_contract B N _)
        (norm_nonneg _) (norm_nonneg _)
    calc
      _ ≤ ∑ n ∈ Finset.range (min i j-1), E * g n * (‖U‖ * ‖V‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hbound)
      _ = E * (∑ n ∈ Finset.range (min i j-1), g n) * (‖U‖ * ‖V‖) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ E * C * (‖v‖ * ‖w‖) := by
        have hsum := (hg.sum_le_tsum (Finset.range (min i j-1)) (fun n _ => hg₀ n)).trans
          (le_max_right _ _ : ∑' n, g n ≤ C)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)) hprod
          (by positivity) (mul_nonneg (Real.exp_nonneg _) hC)
      _ = _ := by change E * C * (‖v‖ * ‖w‖) = C * E * ‖v‖ * ‖w‖; ring
  · rw [norm_zero]
    positivity

end QG.Scalar.Scattering
