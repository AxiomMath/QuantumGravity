import QG.Scalar.Scattering.Radial.SoftAngularEntry
import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkResidue

/-! Closed support and pointwise Cartesian frequency bounds for the rescaled mixed band. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

def softMarkBand (Q : Set (Shell 2)) (r R a : ℝ) : Set (Shell 3) :=
  (fun k : Shell 3 => ![a • k 0, a • k 1, a^6 • k 2]) ''
    {k | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R}

theorem softMark_mixed_band {P Q : Set (Shell 2)} (c : Constants) (h : Hard P Q)
    {r R : ℝ} (hr : 0 < r) :
    ∃ ρ > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let K := softMarkBand Q r R a
      IsCompact K ∧
        (∀ q : Shell 3, c.hbar • q ∈ K →
          (∀ i, ‖q i‖ ∈ Icc (a^7) (a*ρ)) ∧ ‖q 2‖ ≤ a^5) ∧
        ∀ v, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} v →
          normSector (cartesian c v) ≤ 1 →
          supported K (softPacket a v) ∧
            supported {q | c.hbar • q ∈ K} (cartesian c (softPacket a v)) ∧
            normSector (cartesian c (softPacket a v)) ≤ 2 := by
  let A := {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R}
  obtain ⟨hA, ⟨δ, hδ, hFloor⟩, _, _⟩ := softBand_data (R := R) h hr
  obtain ⟨C, hC⟩ := hA.isBounded.exists_norm_le
  let B := max 1 C
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hCap (k : Shell 3) (hk : k ∈ A) (i : Fin 3) : ‖k i‖ ≤ B :=
    (norm_le_pi_norm k i).trans ((hC k hk).trans (le_max_right _ _))
  obtain ⟨_, _, hPacket⟩ := softPacket_bounds (c := c) (R := R) h hr
  let b := min 1 (min (δ / c.hbar) (c.hbar / B))
  have hb : 0 < b := lt_min zero_lt_one (lt_min (div_pos hδ c.quantum) (div_pos c.quantum hB))
  have hNear : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)
  refine ⟨B / c.hbar, div_pos hB c.quantum, ?_⟩
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hNear] with a ha hab
  have ha₀ : 0 < a := ha
  have ha₁ : a ≤ 1 := hab.le.trans (min_le_left _ _)
  have haδ : a * c.hbar ≤ δ :=
    (le_div_iff₀ c.quantum).mp (hab.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haB : a * B ≤ c.hbar :=
    (le_div_iff₀ hB).mp (hab.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hPow : a^6 ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one ha₀.le ha₁ (by decide : (1 : ℕ) ≤ 6)
  have hScaledFloor : a^7 * c.hbar ≤ a^6 * δ := by
    rw [pow_succ a 6, mul_assoc]
    exact mul_le_mul_of_nonneg_left haδ (pow_nonneg ha₀.le 6)
  have hScaledSoft : a^6 * B ≤ a^5 * c.hbar := by
    rw [pow_succ a 5, mul_assoc]
    exact mul_le_mul_of_nonneg_left haB (pow_nonneg ha₀.le 5)
  refine ⟨softDilation_compact ha₀ hA, ?_, ?_⟩
  · intro q hq
    obtain ⟨k, hk, hEq⟩ := hq
    change (![a • k 0, a • k 1, a^6 • k 2] : Shell 3) = c.hbar • q at hEq
    have hScaled (i : Fin 3) :
        c.hbar * ‖q i‖ = ‖(![a • k 0, a • k 1, a^6 • k 2] : Shell 3) i‖ := by
      rw [hEq, Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.quantum.le]
    have hHard (i : Fin 3) (hi : i = 0 ∨ i = 1) :
        c.hbar * ‖q i‖ = a * ‖k i‖ := by
      rcases hi with rfl | rfl
      · rw [hScaled]
        change ‖a • k 0‖ = _
        rw [norm_smul, Real.norm_of_nonneg ha₀.le]
      · rw [hScaled]
        change ‖a • k 1‖ = _
        rw [norm_smul, Real.norm_of_nonneg ha₀.le]
    have hSoft : c.hbar * ‖q 2‖ = a^6 * ‖k 2‖ := by
      rw [hScaled]
      change ‖a^6 • k 2‖ = _
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ha₀.le 6)]
    have hSoftCap : c.hbar * ‖q 2‖ ≤ a^6 * B := by
      rw [hSoft]
      exact mul_le_mul_of_nonneg_left (hCap k hk 2) (pow_nonneg ha₀.le 6)
    have hAnnulus (i : Fin 3) :
        a^6 * δ ≤ c.hbar * ‖q i‖ ∧ c.hbar * ‖q i‖ ≤ a * B := by
      by_cases hi : i = 2
      · subst i
        refine ⟨?_, hSoftCap.trans (mul_le_mul_of_nonneg_right hPow hB.le)⟩
        rw [hSoft]
        exact mul_le_mul_of_nonneg_left (hFloor k hk 2) (pow_nonneg ha₀.le 6)
      · have hi' : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
        rw [hHard i hi']
        exact ⟨(mul_le_mul_of_nonneg_right hPow hδ.le).trans
          (mul_le_mul_of_nonneg_left (hFloor k hk i) ha₀.le),
          mul_le_mul_of_nonneg_left (hCap k hk i) ha₀.le⟩
    constructor
    · intro i
      refine ⟨(le_of_mul_le_mul_right ?_ c.quantum), ?_⟩
      · rw [mul_comm (‖q i‖) c.hbar]
        exact hScaledFloor.trans (hAnnulus i).1
      · rw [← mul_div_assoc]
        apply (le_div_iff₀ c.quantum).mpr
        simpa only [mul_comm (‖q i‖) c.hbar] using (hAnnulus i).2
    · apply le_of_mul_le_mul_right _ c.quantum
      rw [mul_comm (‖q 2‖) c.hbar]
      exact hSoftCap.trans hScaledSoft
  · intro v hv hvNorm
    have hs := supported_softPacket hv ha₀
    obtain ⟨hOrd, hNorm, _⟩ := (hPacket a ⟨ha₀, ha₁⟩).2 v hv hvNorm
    exact ⟨hs, softMark_supported hs hOrd, hNorm⟩

end QG.Scalar.Scattering
