import QG.Oscillator.Disk
import QG.Oscillator.MatrixUnits

/-! Normalized creation and annihilation on the two sides of a Weyl symbol. -/

noncomputable section

namespace QG.Oscillator

variable {n : ℕ} {hbar : ℝ} {A P : PhasePoly n} {k : ℕ}

/-- A bound on the power lost in divisibility and on the radius needed for a disk estimate. -/
private structure LadderBounds (L : Module.End ℂ (PhasePoly n)) (d : ℕ) : Prop where
  dvd : ∀ (A P : PhasePoly n) (k : ℕ), A ^ (k + d) ∣ P → A ^ k ∣ L P
  disk : ∀ (R : ℝ), 0 ≤ R → ∃ C : ℝ, 0 < C ∧
    ∀ (P : PhasePoly n) (ε : ℝ), 0 ≤ ε →
      DiskBound P (R + d) ε → DiskBound (L P) R (C * ε)

private theorem LadderBounds.one : LadderBounds (1 : Module.End ℂ (PhasePoly n)) 0 := by
  constructor
  · intro A P k h
    simpa only [Nat.add_zero, Module.End.one_apply] using h
  · intro R _
    refine ⟨1, zero_lt_one, ?_⟩
    intro P ε _ h
    simpa only [Nat.cast_zero, add_zero, Module.End.one_apply, one_mul] using h

private theorem LadderBounds.mul {L T : Module.End ℂ (PhasePoly n)} {d e : ℕ}
    (hL : LadderBounds L d) (hT : LadderBounds T e) : LadderBounds (L * T) (d + e) := by
  constructor
  · intro A P k h
    have hTP : A ^ (k + d) ∣ T P := hT.dvd A P (k + d) (by simpa only [Nat.add_assoc] using h)
    exact hL.dvd A (T P) k hTP
  · intro R hR
    obtain ⟨C, hC, hLC⟩ := hL.disk R hR
    obtain ⟨D, hD, hTD⟩ := hT.disk (R + d) (by positivity)
    refine ⟨C * D, mul_pos hC hD, ?_⟩
    intro P ε hε hP
    have hP' : DiskBound P (R + d + e) ε := by
      simpa only [Nat.cast_add, add_assoc] using hP
    simpa only [Module.End.mul_apply, mul_assoc] using
      hLC (T P) (D * ε) (mul_nonneg hD.le hε) (hTD P ε hε hP')

private theorem LadderBounds.smul {L : Module.End ℂ (PhasePoly n)} {d : ℕ}
    (hL : LadderBounds L d) (c : ℂ) : LadderBounds (c • L) d := by
  constructor
  · intro A P k h
    exact dvd_smul_of_dvd c (hL.dvd A P k h)
  · intro R hR
    obtain ⟨C, hC, hLC⟩ := hL.disk R hR
    refine ⟨max 1 ‖c‖ * C, mul_pos (zero_lt_one.trans_le (le_max_left _ _)) hC, ?_⟩
    intro P ε hε hP z hz
    refine (((hLC P ε hε hP).smul c) z hz).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hC.le hε)

private theorem ladderBounds_of_step (L : Module.End ℂ (PhasePoly n)) (B : ℝ → ℝ)
    (hD : ∀ (A P : PhasePoly n) (k : ℕ), A ^ (k + 1) ∣ P → A ^ k ∣ L P)
    (hB : ∀ (R ε : ℝ), 0 ≤ R → ∀ P : PhasePoly n,
      DiskBound P (R + 1) ε → DiskBound (L P) R (B R * ε)) : LadderBounds L 1 := by
  refine ⟨hD, ?_⟩
  intro R hR
  refine ⟨max 1 (B R), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro P ε hε hP z hz
  have hP' : DiskBound P (R + 1) ε := by simpa only [Nat.cast_one] using hP
  exact ((hB R ε hR P hP') z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

private theorem ladderBounds_leftCreate (hbar : ℝ) (i : Fin n) :
    LadderBounds (leftCreate hbar i) 1 :=
  ladderBounds_of_step _ _
    (fun _ _ _ h => pow_dvd_leftCreate h i)
    (fun _ _ hR _ h => h.leftCreate hR i)

private theorem ladderBounds_rightDestroy (hbar : ℝ) (i : Fin n) :
    LadderBounds (rightDestroy hbar i) 1 :=
  ladderBounds_of_step _ _
    (fun _ _ _ h => pow_dvd_rightDestroy h i)
    (fun _ _ hR _ h => h.rightDestroy hR i)

private theorem exists_sandwich (hbar : ℝ) (μ ν : Occupation n) :
    ∃ L : Module.End ℂ (PhasePoly n),
      (0 < hbar → ∀ (P : PhasePoly n),
        weyl hbar (L P) = raiseMulti hbar μ * weyl hbar P * lowerMulti hbar ν) ∧
      LadderBounds L (level μ + level ν) := by
  induction μ using occupation_induction with
  | zero =>
    induction ν using occupation_induction with
    | zero =>
      refine ⟨1, fun _ P => ?_, ?_⟩
      · simp
      · simpa only [level_zero, Nat.add_zero] using
          (LadderBounds.one (n := n))
    | succ ν i ih =>
      obtain ⟨L, hW, hL⟩ := ih
      let c : ℂ := (((Real.sqrt (ν i + 1))⁻¹ : ℝ) : ℂ)
      refine ⟨c • (rightDestroy hbar i * L), ?_, ?_⟩
      · intro hh P
        simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, weyl_rightDestroy hh,
          hW hh, lowerMulti_step, mul_smul_comm, mul_assoc, c]
      · simpa only [level_zero, zero_add, level_add_step, Nat.add_comm 1] using
          ((ladderBounds_rightDestroy hbar i).mul hL).smul c
  | succ μ i ih =>
    obtain ⟨L, hW, hL⟩ := ih
    let c : ℂ := (((Real.sqrt (μ i + 1))⁻¹ : ℝ) : ℂ)
    refine ⟨c • (leftCreate hbar i * L), ?_, ?_⟩
    · intro hh P
      simp only [LinearMap.smul_apply, Module.End.mul_apply, map_smul, weyl_leftCreate hh,
        hW hh, raiseMulti_step, smul_mul_assoc, mul_assoc, c]
    · simpa only [level_add_step, ← Nat.add_assoc, Nat.add_comm 1 (level μ)] using
        ((ladderBounds_leftCreate hbar i).mul hL).smul c

/-- Apply the normalized left creators and right annihilators to a Weyl symbol. -/
def sandwich (hbar : ℝ) (μ ν : Occupation n) : Module.End ℂ (PhasePoly n) :=
  (exists_sandwich hbar μ ν).choose

theorem weyl_sandwich (hh : 0 < hbar) (μ ν : Occupation n) (P : PhasePoly n) :
    weyl hbar (sandwich hbar μ ν P) = raiseMulti hbar μ * weyl hbar P * lowerMulti hbar ν :=
  (exists_sandwich hbar μ ν).choose_spec.1 hh P

theorem pow_dvd_sandwich {μ ν : Occupation n} (h : A ^ (k + level μ + level ν) ∣ P) :
    A ^ k ∣ sandwich hbar μ ν P :=
  (exists_sandwich hbar μ ν).choose_spec.2.dvd A P k (by simpa only [Nat.add_assoc] using h)

theorem sandwich_bound (hbar : ℝ) (μ ν : Occupation n) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PhasePoly n) (ε : ℝ), 0 ≤ ε →
      DiskBound P (R + level μ + level ν) ε → DiskBound (sandwich hbar μ ν P) R (C * ε) := by
  simpa only [Nat.cast_add, add_assoc, sandwich] using
    (exists_sandwich hbar μ ν).choose_spec.2.disk R hR

end QG.Oscillator
