import QG.Scalar.Scattering.LowerClock.LowerClockGate
import QG.Scalar.Scattering.Radial.Injections

/-! Exact identity of the physical lower gate on the retained soft,
finite-count sector of the original Fock carrier. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Canonical.LowerClock

variable {c : Constants} {x : Realized c} {B D : ℝ}

/-- For inputs through count (N) with no vacuum or single, the
positive-energy lower gate acts as identity below its smallest retained
count ceiling. The zero-energy exceptional shell has zero volume. -/
theorem rareReturn_lowerGate_eq_of_fixedCount {N : ℕ}
    (hDB : D < B) (hD : D ≤ c.mass * Real.exp (-((N : ℝ)^2)))
    {u : x.H.E} (hu : boundedEnergy x D u) (hN : finiteCount x N u)
    (hlow : ∀ n < 2, x.F.wave n u =ᵐ[volume] 0) :
    cut x B N u = u ∧ gate x B u = u := by
  suffices hcut : cut x B N u = u by
    exact ⟨hcut, (cut_eq_gate_of_finiteCount x B hN).symm.trans hcut⟩
  apply wave_extensionality x.F
  intro n
  by_cases h : n ∈ Finset.Icc 2 N
  · obtain ⟨h₂,hn⟩ := Finset.mem_Icc.mp h
    have hn₀ : 0 < n := by omega
    filter_upwards [cut_wave x B N n u, (boundedEnergy_iff D u).mp hu n,
      ae_shell_leg_ne_zero n] with k hk hku hlegs
    by_cases he : (freeTotal c.hbar k).1 ≤ D
    · have hpos : 0 < (freeTotal c.hbar k).1 := by
        rw [freeTotal_eq_total, total, Prod.fst_sum]
        let j : Fin n := ⟨0,hn₀⟩
        have hj : (c.hbar • k) j ≠ 0 := smul_ne_zero c.quantum.ne' (hlegs j)
        exact Finset.sum_pos' (fun i _ => norm_nonneg ((c.hbar • k) i))
          ⟨j, Finset.mem_univ _, norm_pos_iff.mpr hj⟩
      have hpow : (n : ℝ)^2 ≤ (N : ℝ)^2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn) _
      have hcap : D ≤ c.mass * Real.exp (-((n : ℝ)^2)) :=
        hD.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) (planck_pos c).le)
      have hs : (freeTotal c.hbar k).1 ∈ energySlice c B n := by
        rw [energySlice_eq B n hn₀]
        exact ⟨⟨hpos,he.trans_lt hDB⟩,he.trans hcap⟩
      rw [hk, ite_eq_left ⟨h,hs⟩]
    · rw [hk, hku (lt_of_not_ge he), ite_self]
  · have hz : x.F.wave n u =ᵐ[volume] 0 := by
      rw [Finset.mem_Icc] at h
      by_cases h₂ : n < 2
      · exact hlow n h₂
      · exact (finiteCount_iff N u).mp hN n (by omega)
    filter_upwards [cut_wave x B N n u, hz] with k hk hk₀
    rw [hk, ite_eq_right (fun he => h he.1)]
    exact hk₀.symm

end QG.Scalar.Fields
