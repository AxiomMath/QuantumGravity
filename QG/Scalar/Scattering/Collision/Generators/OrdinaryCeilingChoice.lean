import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A fixed antitone family of ordinary mass ceilings absorbs every
valence-dependent logarithmic loss with the prescribed summable reserve. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering

private theorem tendsto_rpow_log_pow (b : ℕ) :
    Tendsto (fun z : ℝ => z ^ (1/4 : ℝ) * (1 + Real.log (1/z)) ^ b) (𝓝[>] 0) (𝓝 0) := by
  let q : ℝ := 1 / (4 * (b+1))
  have hq : 0 < q := by unfold q; positivity
  have hpow : Tendsto (fun z : ℝ => z ^ q) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun z : ℝ => z ^ q) (Ioi 0) 0 :=
      (Real.continuousAt_rpow_const 0 q (.inr hq.le)).continuousWithinAt
    simpa only [ContinuousWithinAt, Real.zero_rpow hq.ne'] using hcont
  have hlog := tendsto_log_mul_rpow_nhdsGT_zero hq
  have hpiece : Tendsto (fun z : ℝ => z ^ q - Real.log z * z ^ q) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero] using hpow.sub hlog
  have h := hpow.mul (hpiece.pow b)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with z hz
  have hz' : 0 < z := hz
  change z ^ q * (z ^ q - Real.log z * z ^ q) ^ b =
    z ^ (1/4 : ℝ) * (1 + Real.log (1/z)) ^ b
  rw [Real.log_div zero_ne_one.symm hz'.ne', Real.log_one, zero_sub,
    show z ^ q - Real.log z * z ^ q = z ^ q * (1 + -Real.log z) from by ring,
    mul_pow, ← mul_assoc, ← Real.rpow_mul_natCast hz'.le, ← Real.rpow_add hz']
  congr 2
  unfold q
  field_simp
  ring_nf

/-- Select a single positive antitone sequence below arbitrary prescribed
positive caps, retaining the reserve uniformly in active mass. -/
theorem exists_ordinary_mass_ceilings (C cap : ℕ → ℝ) (B : ℕ → ℕ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ d (z : ℝ), 0 < z → z < R d →
        C d * z ^ (1/4 : ℝ) * (1 + Real.log (1/z)) ^ B d ≤ Real.exp (-(d : ℝ)^3) := by
  have hc (d : ℕ) : ∃ ε > (0 : ℝ), ∀ z ∈ Ioo 0 ε,
      C d * z ^ (1/4 : ℝ) * (1 + Real.log (1/z)) ^ B d ≤ Real.exp (-(d : ℝ)^3) := by
    have ht := (tendsto_rpow_log_pow (B d)).const_mul (C d)
    rw [mul_zero] at ht
    have h := ht.eventually (gt_mem_nhds (Real.exp_pos (-(d : ℝ)^3)))
    have hev : ∀ᶠ z : ℝ in 𝓝[>] 0,
        C d * z ^ (1/4 : ℝ) * (1 + Real.log (1/z)) ^ B d ≤ Real.exp (-(d : ℝ)^3) := by
      filter_upwards [h] with z hz
      exact (by simpa only [mul_assoc] using hz.le)
    exact mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  choose ε hε hbound using hc
  let R : ℕ → ℝ := Nat.rec (min (ε 0) (cap 0)) fun d r => min r (min (ε (d+1)) (cap (d+1)))
  have hR (d : ℕ) : 0 < R d ∧ R d ≤ ε d ∧ R d ≤ cap d := by
    induction d with
    | zero => exact ⟨lt_min (hε 0) (hcap 0), min_le_left _ _, min_le_right _ _⟩
    | succ d ih =>
      exact ⟨lt_min ih.1 (lt_min (hε _) (hcap _)),
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  exact ⟨R, antitone_nat_of_succ_le (fun _ => min_le_left _ _), (fun d => (hR d).1),
    (fun d => (hR d).2.2), fun d z hz hzd => hbound d z ⟨hz, hzd.trans_le (hR d).2.1⟩⟩

/-- Multiplying out the quarter-power reserve gives the usual ordinary
norm budget before taking the supremum over the active mass. -/
theorem ordinary_mass_ceiling_budget {C z a : ℝ} {b d : ℕ} (hz : 0 < z) (ha : 0 ≤ a)
    (h : C * z ^ (1/4 : ℝ) * (1 + Real.log (1/z)) ^ b ≤ Real.exp (-(d : ℝ)^3)) :
    C * a ^ ((d : ℝ) / 2) * z ^ ((d : ℝ) / 2 - 2) * (1 + Real.log (1/z)) ^ b ≤
      Real.exp (-(d : ℝ)^3) * a ^ ((d : ℝ) / 2) * z ^ ((d : ℝ) / 2 - 2 - 1/4) := by
  have h₀ : 0 ≤ a ^ ((d : ℝ) / 2) := Real.rpow_nonneg ha _
  have h₁ := mul_le_mul_of_nonneg_right h
    (mul_nonneg h₀ (Real.rpow_nonneg hz.le ((d : ℝ) / 2 - 2 - 1/4)))
  calc
    _ = (C * z ^ (1/4 : ℝ) * (1 + Real.log (1/z)) ^ b) *
        (a ^ ((d : ℝ) / 2) * z ^ ((d : ℝ) / 2 - 2 - 1/4)) := by
      rw [show (d : ℝ) / 2 - 2 = (1/4 : ℝ) + ((d : ℝ) / 2 - 2 - 1/4) by ring,
        Real.rpow_add hz]
      ring
    _ ≤ _ := by nlinarith only [h₁]

end QG.Scalar.Scattering
