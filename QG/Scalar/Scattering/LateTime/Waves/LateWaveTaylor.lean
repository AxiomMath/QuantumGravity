import QG.Scalar.Scattering.LateTime.Waves.LateWavePrefix
import QG.Scalar.Scattering.LateTime.Waves.LateWaveSum
import QG.Scalar.Scattering.LateTime.Groups.LateTableStep
import QG.Scalar.Scattering.LateTime.Waves.LateInsertTaylor

/-! Approximation of the physical insertion polynomial by a regular wave. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering

open ScalarModel Canonical LogMass ActiveBands
open private lateReplace_prefix_error from QG.Scalar.Scattering.LateTime.Groups.LateReplacePair

/-- At late dates the physical Taylor polynomial has a regular
approximation on the original energy interval and count cutoff. -/
theorem LateTable.wave_taylor {c : Constants} (x : Realized c) (L N k m q : ℕ)
    (hL : N+k*(k+2) ≤ L) {J : ℝ} (hJ : 0 ≤ J) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : Data}
        {B R : ℝ} {T : LateTable p A ϑ d L B R}, T.Small → T.WaveStep q J →
      ∀ {E a D : ℝ}, 0 < E → E < B → a ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ∀ {u : x.H.E}, LateWave x L E 0 (D/a^m) u →
      ∀ (G : LowerClockGatedOperator p A ϑ d B) (t : ℝ),
        ((a^(k+b))⁻¹)^3 ≤ |t/c.hbar| →
          LateWaveApprox x L E (C*D*a^k) (C*D/a^b) (lateTaylor G N k t u) := by
  choose β A hA hPrefix using (fun i : Fin k => LateTable.wave_prefix x L k m q hJ (i : ℕ))
  let b := Finset.univ.sup β
  let H := (Fintype.card ↥(lateIndices L) : ℝ)
  let P (i : Fin k) := ((i : ℕ) : ℝ) * H * (3 * A i) + A i
  have hAP (i : Fin k) : A i ≤ P i := by
    dsimp only [P]
    exact le_add_of_nonneg_left (by positivity [hA i])
  have hP (i : Fin k) : 0 ≤ P i := (hA i).trans (hAP i)
  let C := ∑ i, P i
  refine ⟨b, C, Finset.sum_nonneg (fun i _ => hP i), ?_⟩
  intro p A₀ ϑ d B R T hs hj E a D hE hB ha hD u hu G t ht
  let M (l : ℕ) := N+(l+1)*(k+2)
  let X (l : ℕ) := ∑ z, T.step (M l) t z
  let Y (l : ℕ) := ∑ z, T.conserving (M l) t z
  let r := (a^(k+b))⁻¹
  have ha₀ := ha.1
  have hr : 1 ≤ r := (one_le_inv₀ (pow_pos ha₀ _)).mpr (pow_le_one₀ ha₀.le ha.2)
  have hPrice (i : Fin k) : A i*D/a^(β i) ≤ A i*D/a^b :=
    div_le_div_of_nonneg_left (by positivity [hA i]) (pow_pos ha₀ _)
      (pow_le_pow_of_le_one ha₀.le ha.2 (Finset.le_sup (Finset.mem_univ i)))
  have hDecay (i : Fin k) : (A i*D/a^(β i))/r ≤ A i*D*a^k := by
    calc
      _ ≤ (A i*D/a^b)/r := div_le_div_of_nonneg_right (hPrice i) (zero_le_one.trans hr)
      _ = _ := by
        dsimp only [r]
        rw [div_inv_eq_mul, pow_add]
        field_simp
  have hTerm (i : Fin k) :
      LateWaveApprox x L E (P i*D*a^k) (P i*D/a^b) (lateProduct G N k t i u) := by
    obtain ⟨hpre, v, hv, hWave⟩ := hPrefix i hs hj hE hB ha hD hu M t
    have hDefect (l : ℕ) (hl : l < i.val) :
        ‖X l (latePrefix Y l u) - Y l (latePrefix Y l u)‖ ≤ H*(3*(A i*D*a^k)) := by
      have hBudget : 2*(A i*D*a^k) + (A i*D/a^(β i))/r ≤ 3*(A i*D*a^k) := by
        calc
          _ ≤ 2*(A i*D*a^k) + A i*D*a^k := add_le_add le_rfl (hDecay i)
          _ = _ := by ring
      exact (T.step_defect (by positivity [hA i]) (by positivity [hA i]) hr ht
        (hs (M l) t).1 (hs (M l) t).2.1 (hpre l hl)).trans
        (mul_le_mul_of_nonneg_left hBudget (Nat.cast_nonneg _))
    have hReplace := lateReplace_prefix_error X Y (i : ℕ) u
      (fun l _ => (hs (M l) t).2.2.1) hDefect
    rw [T.product G N k hL t i i.isLt.le]
    change LateWaveApprox x L E (P i*D*a^k) (P i*D/a^b) (latePrefix X i u)
    refine ⟨v, (norm_sub_le_norm_sub_add_norm_sub _ (latePrefix Y i u) _).trans
      ((add_le_add hReplace hv).trans_eq (by unfold P; ring)), ?_⟩
    exact hWave.mono le_rfl le_rfl ((hPrice i).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hAP i) hD) (pow_pos ha₀ _).le))
  have hWeighted (i : Fin k) :
      LateWaveApprox x L E (P i*D*a^k) (P i*D/a^b)
        (((i.val.factorial : ℝ)⁻¹) • lateProduct G N k t i u) := by
    let w := (i.val.factorial : ℝ)⁻¹
    have hw : ‖(w : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity [w])]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos i.val)
    rw [← Complex.coe_smul]
    exact ((hTerm i).smul (w : ℂ)).mono
      (mul_le_of_le_one_left (by positivity [hP i]) hw)
      (mul_le_of_le_one_left (by positivity [hP i]) hw)
  rw [lateTaylor, ← Fin.sum_univ_eq_sum_range]
  simpa only [C, Finset.sum_mul, Finset.sum_div] using
    LateWaveApprox.sum Finset.univ (fun i _ => hWeighted i)

end QG.Scalar.Scattering
