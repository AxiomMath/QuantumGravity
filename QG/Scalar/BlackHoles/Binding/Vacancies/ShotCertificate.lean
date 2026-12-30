import QG.Scalar.BlackHoles.Binding.Vacancies.Shooting

/-! Integer interval enclosure for the shooting residual at both endpoints.
Every division is applied to natural numbers; bounds use the corresponding
floor and the next integer. Each certified cell uses monotonicity in time. -/

noncomputable section

open Set

namespace QG.Scalar.Binding

private structure Box where
  pLo : ℕ
  pHi : ℕ
  uLo : ℕ
  uHi : ℕ

private def scale : ℕ := 10 ^ 12
private def cells : ℕ := 4096
private def phase (b : ℕ) : ℝ := (b : ℝ) / 10000
private def node (n : ℕ) : ℝ := (n : ℝ) / cells
private def ticks (v : ℕ) : ℝ := (v : ℝ) / scale

private def incP (b u : ℕ) := (10000 * u) / (2 * b * cells)

private def decU (b n p : ℕ) :=
  ((n + 1) ^ 3 - n ^ 3) * 10000 * scale ^ 8 / (2 * b * cells ^ 3 * p ^ 7)

private def step (b n : ℕ) (box : Box) : Box :=
  let pHi := box.pHi + (incP b box.uHi + 1)
  let uLo := box.uLo - (decU b n box.pLo + 1)
  let uHi := box.uHi - decU b n pHi
  ⟨box.pLo + incP b uLo, pHi, uLo, uHi⟩

private def run (b : ℕ) : ℕ → Box
  | 0 => ⟨scale, scale, scale, scale⟩
  | n+1 => step b n (run b n)

private theorem node_mem {n : ℕ} (hn : n ≤ cells) : node n ∈ ShotInterval := by
  refine ⟨by unfold node; positivity, ?_⟩
  exact (div_le_one (by norm_num [cells])).mpr (by exact_mod_cast hn)

private theorem node_succ_sub (n : ℕ) : node (n + 1) - node n = 1 / (cells : ℝ) := by
  simp only [node, Nat.cast_add, Nat.cast_one]
  ring

private theorem node_le_succ (n : ℕ) : node n ≤ node (n + 1) := by
  exact sub_nonneg.mp ((node_succ_sub n).ge.trans' (by norm_num [cells]))

private theorem ticks_add (v w : ℕ) : ticks (v + w) = ticks v + ticks w := by
  simp only [ticks, Nat.cast_add, add_div]

private theorem ticks_mono : Monotone ticks := fun _ _ h =>
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

private theorem ticks_nonneg (v : ℕ) : 0 ≤ ticks v := by unfold ticks; positivity

private theorem ticks_pos {v : ℕ} (hv : 0 < v) : 0 < ticks v := by
  have : (0 : ℝ) < v := by exact_mod_cast hv
  unfold ticks scale
  positivity

private theorem ticks_floor {a d : ℕ} (hd : 0 < d) :
    ticks (a / d) ≤ ((a : ℝ) / d) / scale ∧
    ((a : ℝ) / d) / scale ≤ ticks (a / d + 1) := by
  constructor
  · exact div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact_mod_cast (Nat.lt_div_mul_add (a := a) hd).le

private theorem ticks_sub_upper (v w : ℕ) :
    ticks v - ticks w ≤ ticks (v - w) := by
  by_cases h : w ≤ v
  · simp [ticks, Nat.cast_sub h, sub_div]
  · have hv := ticks_mono (le_of_not_ge h)
    exact (sub_nonpos.mpr hv).trans (ticks_nonneg _)

private theorem ticks_sub_lower {v w : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : ticks v - ticks w ≤ a) :
    ticks (v - w) ≤ a := by
  by_cases hw : w ≤ v
  · simpa only [ticks, Nat.cast_sub hw, sub_div] using h
  · simpa only [Nat.sub_eq_zero_of_le (le_of_not_ge hw), ticks, Nat.cast_zero, zero_div] using ha

private theorem incP_bounds {b : ℕ} (hb : 0 < b) (n u : ℕ) :
    ticks (incP b u) ≤ (node (n + 1) - node n) * ticks u / (2 * phase b) ∧
    (node (n + 1) - node n) * ticks u / (2 * phase b) ≤ ticks (incP b u + 1) := by
  have hd : 0 < 2 * b * cells := by unfold cells; positivity
  have h := ticks_floor (a := 10000 * u) hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [node_succ_sub]
  have he : 1 / (cells : ℝ) * ticks u / (2 * phase b) =
      ((↑(10000 * u : ℕ) : ℝ) / (↑(2 * b * cells : ℕ) : ℝ)) / scale := by
    simp only [ticks, phase, Nat.cast_mul, Nat.cast_ofNat]
    unfold scale cells
    field_simp
  rw [he]
  exact h

private theorem decU_bounds {b p : ℕ} (hb : 0 < b) (hp : 0 < p) (n : ℕ) :
    ticks (decU b n p) ≤
        (node (n + 1) ^ 3 - node n ^ 3) / (2 * phase b * ticks p ^ 7) ∧
    (node (n + 1) ^ 3 - node n ^ 3) / (2 * phase b * ticks p ^ 7) ≤
        ticks (decU b n p + 1) := by
  have hd : 0 < 2 * b * cells ^ 3 * p ^ 7 := by unfold cells; positivity
  have hn : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) _
  have h := ticks_floor (a := ((n + 1) ^ 3 - n ^ 3) * 10000 * scale ^ 8) hd
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have he : (node (n + 1) ^ 3 - node n ^ 3) / (2 * phase b * ticks p ^ 7) =
      ((↑(((n + 1) ^ 3 - n ^ 3) * 10000 * scale ^ 8 : ℕ) : ℝ) /
        (↑(2 * b * cells ^ 3 * p ^ 7 : ℕ) : ℝ)) / scale := by
    simp only [ticks, phase, node, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hn, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    unfold scale cells
    field_simp
  rw [he]
  exact h

private def Encloses {b : ℝ} (s : ShotTrajectory b) (n : ℕ) (box : Box) : Prop :=
  0 < box.pLo ∧
    ticks box.pLo ≤ s.p (node n) ∧ s.p (node n) ≤ ticks box.pHi ∧
    ticks box.uLo ≤ s.u (node n) ∧ s.u (node n) ≤ ticks box.uHi

private theorem step_encloses {b n : ℕ} (hb : 1 / 2 < phase b) (hn : n + 1 ≤ cells)
    (s : ShotTrajectory (phase b)) {box : Box} (h : Encloses s n box) :
    Encloses s (n + 1) (step b n box) := by
  obtain ⟨hpLo, hpLower, hpUpper, huLower, huUpper⟩ := h
  have hb0 : 0 < phase b := by linarith
  have hbn : 0 < b := by
    by_contra! h
    have hbz : b = 0 := by omega
    simp [hbz, phase] at hb0
  have hd : 0 < 2 * phase b := by positivity
  have hx := node_mem (show n ≤ cells by omega)
  have hy := node_mem hn
  have hxy := node_le_succ n
  have hp := s.p_step hb0 hx hy hxy
  let pHi := box.pHi + (incP b box.uHi + 1)
  have hpHi : s.p (node (n + 1)) ≤ ticks pHi := by
    have hu := mul_le_mul_of_nonneg_left huUpper (sub_nonneg.mpr hxy)
    have h := div_le_div_of_nonneg_right hu hd.le
    have hr := (incP_bounds hbn n box.uHi).2
    rw [show pHi = box.pHi + (incP b box.uHi + 1) by rfl, ticks_add]
    linarith [hp.2]
  have hpHi0 : 0 < pHi := by
    by_contra! h
    have hzero : pHi = 0 := by omega
    exact (not_le_of_gt (s.positive _ hy)) (by simpa [hzero, ticks] using hpHi)
  have hu := s.u_step hb hx hy hxy (ticks_pos hpLo) hpLower hpHi
  let uLo := box.uLo - (decU b n box.pLo + 1)
  have huLo : ticks uLo ≤ s.u (node (n + 1)) := by
    apply ticks_sub_lower
    · exact (sub_nonneg.mpr ((div_lt_one hd).mpr (by
        have h := pow_le_pow_left₀ hy.1 hy.2 3
        norm_num at h
        linarith)).le).trans (s.bounds hb _ hy).2.1
    · have hr := (decU_bounds hbn hpLo n).2
      linarith [hu.1]
  have huHi : s.u (node (n + 1)) ≤ ticks (box.uHi - decU b n pHi) := by
    have hr := (decU_bounds hbn hpHi0 n).1
    exact (show s.u (node (n + 1)) ≤ ticks box.uHi - ticks (decU b n pHi) by
      linarith [hu.2]).trans (ticks_sub_upper _ _)
  have hpLo' : ticks (box.pLo + incP b uLo) ≤ s.p (node (n + 1)) := by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huLo (sub_nonneg.mpr hxy)) hd.le
    have hr := (incP_bounds hbn n uLo).1
    rw [ticks_add]
    linarith [hp.1]
  exact ⟨by change 0 < box.pLo + incP b uLo; omega, hpLo', hpHi, huLo, huHi⟩

private theorem run_encloses {b n : ℕ} (hb : 1 / 2 < phase b) (hn : n ≤ cells)
    (s : ShotTrajectory (phase b)) : Encloses s n (run b n) := by
  induction n with
  | zero => norm_num [Encloses, run, node, ticks, scale, s.p_zero, s.u_zero]
  | succ n ih =>
    exact step_encloses hb hn s (ih (by omega))

set_option maxRecDepth 35000 in
set_option maxHeartbeats 8000000 in
private theorem certificate_left :
    (run 5364 cells).pLo = 1916467070121 ∧ (run 5364 cells).pHi = 1916494001167 ∧
      (run 5364 cells).uLo = 963429320659 ∧ (run 5364 cells).uHi = 963469964506 := by
  decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 8000000 in
private theorem certificate_right :
    (run 5366 cells).pLo = 1916120541931 ∧ (run 5366 cells).pHi = 1916147466815 ∧
      (run 5366 cells).uLo = 963412497697 ∧ (run 5366 cells).uHi = 963453148089 := by
  decide +kernel

theorem shotResidual_left_neg : shotResidual 0.5364 < 0 := by
  have hphase : phase 5364 = 0.5364 := by norm_num [phase]
  rw [← hphase]
  have hb : phase 5364 ∈ PhaseInterval := by rw [hphase]; norm_num [PhaseInterval]
  let s := shotTrajectory (phase 5364) hb
  obtain ⟨_, hPlo, hPhi, _, hUhi⟩ := run_encloses
    (by rw [hphase]; norm_num) (le_refl cells) s
  obtain ⟨pLo, pHi, _, uHi⟩ := certificate_left
  have hnode : node cells = 1 := by norm_num [node, cells]
  rw [hnode, pLo] at hPlo
  rw [hnode, pHi] at hPhi
  rw [hnode, uHi] at hUhi
  change _ ≤ s.p 1 at hPlo
  change s.p 1 ≤ _ at hPhi
  change s.u 1 ≤ _ at hUhi
  rw [shotResidual_eq hb s, ShotTrajectory.residual]
  have hpos : 0 < s.p 1 := s.positive 1 (by norm_num [ShotInterval])
  have hInv := inv_anti₀ (pow_pos hpos 7) (pow_le_pow_left₀ hpos.le hPhi 7)
  norm_num [ticks, scale] at hPlo hInv hUhi ⊢
  linarith

theorem shotResidual_right_pos : 0 < shotResidual 0.5366 := by
  have hphase : phase 5366 = 0.5366 := by norm_num [phase]
  rw [← hphase]
  have hb : phase 5366 ∈ PhaseInterval := by rw [hphase]; norm_num [PhaseInterval]
  let s := shotTrajectory (phase 5366) hb
  obtain ⟨_, hPlo, hPhi, hUlo, _⟩ := run_encloses
    (by rw [hphase]; norm_num) (le_refl cells) s
  obtain ⟨pLo, pHi, uLo, _⟩ := certificate_right
  have hnode : node cells = 1 := by norm_num [node, cells]
  rw [hnode, pLo] at hPlo
  rw [hnode, pHi] at hPhi
  rw [hnode, uLo] at hUlo
  change _ ≤ s.p 1 at hPlo
  change s.p 1 ≤ _ at hPhi
  change _ ≤ s.u 1 at hUlo
  rw [shotResidual_eq hb s, ShotTrajectory.residual]
  have hpos := ticks_pos (show 0 < 1916120541931 by decide)
  have hInv := inv_anti₀ (pow_pos hpos 7) (pow_le_pow_left₀ hpos.le hPlo 7)
  norm_num [ticks, scale] at hPhi hInv hUlo ⊢
  linarith

end QG.Scalar.Binding
