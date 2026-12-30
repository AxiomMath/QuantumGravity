import QG.Oscillator.Filters
import QG.Oscillator.Sandwich
import QG.Oscillator.GuardRatio

/-! A truncated guard with zeros on the prescribed occupation band. -/

noncomputable section

namespace QG.Oscillator

open ScalarModel

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

def bandFactor (r m : ℕ) : ℝ := ∏ j ∈ Finset.range (r + 1), ((m : ℝ) - j)

private def guardSeries (s : ℕ) (b : ℝ) (l : ℕ) : Polynomial ℝ :=
  radialSeries s (Finset.range (l + 1)) fun k => b ^ (2 * k) / ((2 * k).factorial : ℝ)

private theorem modeValue_guardSeries (s : ℕ) (b : ℝ) (l m : ℕ) :
    modeValue (guardSeries s b l) m = guard1 s b l m :=
  modeValue_radialSeries _ _ _ _

private theorem diskSum_guardSeries {S b : ℝ} (hS : 0 ≤ S) (hb : 0 ≤ b) (hb' : b ≤ 1 / 4)
    (s l : ℕ) : diskSum S (guardSeries s b l) ≤ S ^ s * Real.exp S := by
  rw [guardSeries, diskSum_radialSeries]
  calc
    _ ≤ ∑ k ∈ Finset.range (l + 1), S ^ s * (S ^ k / (k.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      have hfac : (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (show k ≤ 2 * k by omega)
      have hc : b ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) :=
        (div_le_div_of_nonneg_right (pow_le_one₀ hb (hb'.trans (by norm_num))) (by positivity)).trans
          (one_div_le_one_div_of_le (by positivity) hfac)
      rw [abs_of_nonneg (by positivity), pow_add]
      calc
        _ ≤ (1 / (k.factorial : ℝ)) * (S ^ s * S ^ k) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hS _) (by positivity)

private def bandStep (hbar : ℝ) (j : ℕ) : Module.End ℂ (PhasePoly n) :=
  (∑ i : Fin n, leftCreate hbar i * leftDestroy hbar i) - (j : ℂ) • 1

private def bandSteps (hbar : ℝ) : ℕ → Module.End ℂ (PhasePoly n)
  | 0 => 1
  | j + 1 => bandStep hbar j * (bandStep hbar j * bandSteps hbar j)

/-- Apply the squared occupation-band factor by Weyl multiplication to the joint guard. -/
def guardSymbol (n : ℕ) (hbar : ℝ) (r s : ℕ) (b : ℝ) (l : ℕ) : PhasePoly n :=
  bandSteps hbar (r + 1) (jointSymbol n hbar (guardSeries s b l))

private theorem weyl_bandStep (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (j : ℕ)
    (P : PhasePoly n) (f : Occupation n → ℝ) (hP : weyl hbar P = weight hh U f) :
    weyl hbar (bandStep hbar j P) = weight hh U (fun m => ((level m : ℝ) - j) * f m) := by
  apply (polyBasis hh U).ext
  intro m
  have hCA (i : Fin n) : create hbar i (annihilate hbar i (unitPoly hh U m)) =
      (m i : ℂ) • unitPoly hh U m := by
    rw [unitPoly, map_smul, map_smul, create_annihilate_packet hh, smul_comm]
  simp only [polyBasis_apply, bandStep, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, Module.End.one_apply, Module.End.mul_apply, map_sub, map_sum, map_smul,
    weyl_leftCreate hh, weyl_leftDestroy hh, hP, weight_unitPoly, hCA, smul_smul]
  rw [← Finset.sum_smul, ← Finset.mul_sum, ← sub_smul]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_sum,
    level, Nat.cast_sum]
  congr 1
  ring

private theorem weyl_bandSteps (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (t : ℕ)
    (P : PhasePoly n) (f : Occupation n → ℝ) (hP : weyl hbar P = weight hh U f) :
    weyl hbar (bandSteps hbar t P) =
      weight hh U (fun m => (∏ j ∈ Finset.range t, ((level m : ℝ) - j)) ^ 2 * f m) := by
  induction t with
  | zero => simpa only [bandSteps, Module.End.one_apply, Finset.range_zero, Finset.prod_empty,
      one_pow, one_mul] using hP
  | succ t ih =>
    simp only [bandSteps, Module.End.mul_apply]
    rw [weyl_bandStep hh U _ _ _ (weyl_bandStep hh U _ _ _ ih)]
    congr 1
    funext m
    rw [Finset.prod_range_succ]
    ring

theorem weyl_guardSymbol (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (r s : ℕ) (b : ℝ) (l : ℕ) :
    weyl hbar (guardSymbol n hbar r s b l) =
      weight hh U (fun m => bandFactor r (level m) ^ 2 * ∏ i, guard1 s b l (m i)) := by
  unfold guardSymbol
  rw [weyl_bandSteps hh U _ _ _ (weyl_joint hh U _)]
  simp only [jointValue, bandFactor, modeValue_guardSeries]

private theorem pow_dvd_bandStep (j : ℕ) {A P : PhasePoly n} {k : ℕ}
    (h : A ^ (k + 2) ∣ P) : A ^ k ∣ bandStep hbar j P := by
  simp only [bandStep, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.one_apply, Module.End.mul_apply]
  apply dvd_sub
  · exact Finset.dvd_sum fun i _ => pow_dvd_leftCreate (pow_dvd_leftDestroy h i) i
  · exact dvd_smul_of_dvd _ ((pow_dvd_pow A (Nat.le_add_right k 2)).trans h)

private theorem pow_dvd_bandSteps (t : ℕ) {A P : PhasePoly n} {k : ℕ}
    (h : A ^ (k + 4 * t) ∣ P) : A ^ k ∣ bandSteps hbar t P := by
  induction t generalizing k with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero, bandSteps, Module.End.one_apply] using h
  | succ t ih =>
    have h' : A ^ ((k + 2 + 2) + 4 * t) ∣ P := by
      rwa [show (k + 2 + 2) + 4 * t = k + 4 * (t + 1) by omega]
    simpa only [bandSteps, Module.End.mul_apply] using
      pow_dvd_bandStep t (pow_dvd_bandStep t (ih h'))

theorem guardSymbol_dvd (i : Fin n) (r s J : ℕ) (b : ℝ) (l : ℕ) (hJ : J + 4 * (r + 1) ≤ s) :
    modeRadius hbar i ^ J ∣ guardSymbol n hbar r s b l := by
  apply pow_dvd_bandSteps
  exact (pow_dvd_pow _ hJ).trans (jointSymbol_dvd (radialSeries_dvd _ _ _) i)

private def ladderConstant (hbar R : ℝ) : ℝ :=
  ‖(2 * (scale hbar : ℂ))⁻¹‖ * (2 * (R + |hbar| / 2))

private theorem bandStep_bound (n : ℕ) (hbar : ℝ) (j : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PhasePoly n) (ε : ℝ), 0 ≤ ε →
      DiskBound P (R + 2) ε → DiskBound (bandStep hbar j P) R (C * ε) := by
  let B := (n : ℝ) * (ladderConstant hbar R * ladderConstant hbar (R + 1))
  refine ⟨max 1 (B + j), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro P ε hε hP
  have hP' : DiskBound P ((R + 1) + 1) ε := by
    simpa only [add_assoc, one_add_one_eq_two] using hP
  have hD (i : Fin n) : DiskBound (leftCreate hbar i (leftDestroy hbar i P)) R
      (ladderConstant hbar R * (ladderConstant hbar (R + 1) * ε)) :=
    (hP'.leftDestroy (hbar := hbar) (by positivity) i).leftCreate hR i
  have hsum : DiskBound (∑ i : Fin n, leftCreate hbar i (leftDestroy hbar i P)) R (B * ε) := by
    intro z hz
    rw [map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hD i z hz).trans_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B, mul_assoc]
  have hscalar : DiskBound ((j : ℂ) • P) R ((j : ℝ) * ε) := by
    simpa only [Complex.norm_natCast] using (hP.mono (by linarith)).smul (j : ℂ)
  intro z hz
  simp only [bandStep, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.one_apply, Module.End.mul_apply]
  exact (((hsum.sub hscalar) z hz).trans_eq (by rw [add_mul])).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)

private theorem bandSteps_bound (n : ℕ) (hbar : ℝ) (t : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PhasePoly n) (ε : ℝ), 0 ≤ ε →
      DiskBound P (R + 4 * t) ε → DiskBound (bandSteps hbar t P) R (C * ε) := by
  induction t generalizing R with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro P ε _ hP
    simpa only [Nat.cast_zero, mul_zero, add_zero, bandSteps, Module.End.one_apply, one_mul] using hP
  | succ t ih =>
    obtain ⟨C, hC, hstep⟩ := bandStep_bound n hbar t R hR
    obtain ⟨D, hD, hstep'⟩ := bandStep_bound n hbar t (R + 2) (by positivity)
    obtain ⟨E, hE, hprev⟩ := ih (R + 4) (by positivity)
    refine ⟨C * (D * E), by positivity, ?_⟩
    intro P ε hε hP
    have hleft : DiskBound (bandSteps hbar t P) ((R + 2) + 2) (E * ε) := by
      have hr : (R + 2) + 2 = R + 4 := by ring
      rw [hr]
      apply hprev P ε hε
      rwa [show (R + 4) + 4 * (t : ℝ) = R + 4 * ((t + 1 : ℕ) : ℝ) by push_cast; ring]
    simpa only [bandSteps, Module.End.mul_apply, mul_assoc] using
      hstep _ _ (by positivity) (hstep' _ _ (by positivity) hleft)

theorem guardSymbol_bound (n : ℕ) (hh : 0 < hbar) (r s : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : ℝ), 0 ≤ b → b ≤ 1 / 4 → ∀ l : ℕ,
      DiskBound (guardSymbol n hbar r s b l) R C := by
  let T := R + 4 * ((r + 1 : ℕ) : ℝ)
  let S := max 1 (hbar⁻¹ * (T ^ 2 + T ^ 2))
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C, hC, hband⟩ := bandSteps_bound n hbar (r + 1) R hR
  refine ⟨C * (S ^ s * Real.exp S) ^ n, by positivity, ?_⟩
  intro b hb hb' l
  have hbase := jointSymbol_bound (n := n) hh (guardSeries s b l) (R := T)
    (le_max_right 1 _) (diskSum_guardSeries hS.le hb hb' s l)
  exact hband _ _ (by positivity) hbase

end QG.Oscillator
