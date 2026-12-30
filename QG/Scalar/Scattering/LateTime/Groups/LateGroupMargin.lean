import QG.Scalar.Scattering.LateTime.Groups.LateGroupOrbit
import QG.Scalar.Scattering.LateTime.Groups.LateGroupCut
import QG.Scalar.Scattering.LateTime.Waves.LateMassStrip

/-! A regular labelled input separates every pair. In particular it
gives a polynomial physical leg and invariant mass margin on the
participating list before changing the mass. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private late_mass_direction_sq from QG.Scalar.Scattering.LateTime.Waves.LateMassStrip
open private lateSharedMass_smul_append from QG.Scalar.Scattering.LateTime.Angles.LateSharedMass
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise

variable {m n : ℕ} {c : Constants} {ε E : ℝ}

def lateGroupLabel (k : Shell n × Shell m) : Shell (m+n) := Fin.append k.2 k.1

theorem late_group_label_norm (k : Shell n × Shell m) : ‖lateGroupLabel k‖ = ‖k‖ := by
  rw [Prod.norm_def]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg ((norm_nonneg k.1).trans
    (le_max_left _ _))).mpr ?_) (max_le ?_ ?_)
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [lateGroupLabel,Fin.append_left]
      exact (norm_le_pi_norm _ _).trans (le_max_right _ _)
    rw [lateGroupLabel,Fin.append_right]
    exact (norm_le_pi_norm _ _).trans (le_max_left _ _)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa only [lateGroupLabel,Fin.append_right] using norm_le_pi_norm (lateGroupLabel k) (i.natAdd m)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  simpa only [lateGroupLabel,Fin.append_left] using norm_le_pi_norm (lateGroupLabel k) (i.castAdd n)

theorem late_group_label_sub (k l : Shell n × Shell m) :
    ‖lateGroupLabel k - lateGroupLabel l‖ = ‖k-l‖ := by
  have he : lateGroupLabel k - lateGroupLabel l = lateGroupLabel (k-l) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [lateGroupLabel]
  rw [he,late_group_label_norm]

theorem late_group_label_energy (c : Constants) (k : Shell n × Shell m) :
    (freeTotal c.hbar (lateGroupLabel k)).1 =
      (total (c.hbar • k.2)).1 + (total (c.hbar • k.1)).1 := by
  rw [lateGroupLabel,freeTotal_eq_total,lateSharedMass_smul_append,total_append]
  rfl

theorem late_group_label_unit (c : Constants) {k : Shell n × Shell m}
    (h : (freeTotal c.hbar (lateGroupLabel k)).1 ≤ c.hbar) : ‖k‖ ≤ 1 := by
  rw [← late_group_label_norm]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  rw [freeTotal_eq_total] at h
  have hi := (shell_leg_norm_le_total _ i).trans h
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg c.quantum.le] at hi
  exact (mul_le_mul_iff_right₀ c.quantum).mp (by rwa [mul_one])

theorem LateGroupRegular.leg {k : Shell n} (h : LateGroupRegular ε k) (i : Fin n) :
    ε ≤ ‖k i‖ := by
  simpa only [lateGroupVector,Finset.sum_singleton] using h.1 {i} (Finset.singleton_nonempty _)

theorem LateGroupRegular.pair {k : Shell n} (h : LateGroupRegular ε k) (hε : 0 < ε)
    {i j : Fin n} (hij : i ≠ j) :
    ε^2 ≤ invariantMass (nullVec (k i) + nullVec (k j)) := by
  have hd : ε ≤ ‖unitDirection (k i) - unitDirection (k j)‖ := by
    simpa only [lateGroupVector,Finset.sum_singleton] using
      h.2 {i} {j} (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
        (Finset.disjoint_singleton.mpr hij)
  apply (sq_le_sq₀ (sq_nonneg _) (show 0 ≤ invariantMass (nullVec (k i) + nullVec (k j))
    from Real.sqrt_nonneg _)).mp
  rw [late_mass_direction_sq (norm_pos_iff.mp (hε.trans_le (h.leg i)))
    (norm_pos_iff.mp (hε.trans_le (h.leg j))),show (ε^2)^2 = ε*ε*ε^2 by ring]
  exact mul_le_mul (mul_le_mul (h.leg i) (h.leg j) hε.le (norm_nonneg _))
    (pow_le_pow_left₀ hε.le hd _) (sq_nonneg _) (by positivity)

theorem late_group_margin {k : Shell n × Shell (2+m)}
    (h : LateGroupRegular ε (lateGroupLabel k)) (he : ε ∈ Ioc (0:ℝ) 1)
    (hε : ε ≤ c.hbar) (hE : (freeTotal c.hbar (lateGroupLabel k)).1 ≤ E) :
    LateLabRegion (ε^3) E (c.hbar • k.2) := by
  let a : Fin 2 ↪ Fin (2+m) := Fin.castAddEmb m
  have hsub := pairSubmass_le_total c k.2 a
  unfold pairSubmass at hsub
  have hsq := le_of_mul_le_mul_left
    ((div_le_div_iff_of_pos_right c.quantum).mp hsub) c.gravity
  have hle := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hsq
  have hp := h.pair he.1 (i:=(a 0).castAdd n) (j:=(a 1).castAdd n)
    (fun e => (by decide : (0:Fin 2) ≠ 1) (a.injective (Fin.castAdd_injective _ _ e)))
  simp only [lateGroupLabel,Fin.append_left] at hp
  refine ⟨?_,?_,?_⟩
  · rw [late_group_label_energy] at hE
    refine (le_add_of_nonneg_right ?_).trans hE
    simp only [total,Prod.fst_sum,nullVec]
    positivity
  · rw [total_smul _ c.quantum.le,invariantMass_smul _ c.quantum.le,
      show ε^3 = ε * ε^2 by ring]
    exact mul_le_mul hε (hp.trans hle) (sq_nonneg _) c.quantum.le
  intro i
  have hi := h.leg (i.castAdd n)
  rw [lateGroupLabel,Fin.append_left] at hi
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg c.quantum.le]
  exact (pow_le_pow_of_le_one he.1.le he.2 (by decide : 2 ≤ 3)).trans
    (by rw [pow_two]; exact mul_le_mul hε hi he.1.le c.quantum.le)

end QG.Scalar.Scattering
