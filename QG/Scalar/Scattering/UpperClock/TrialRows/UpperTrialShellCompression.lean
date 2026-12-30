import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellOperator
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds

/-! The exact finite compression of the full upper trial interaction.
The rounding formula in Volume I (`sp:I:qu:rounding`) cuts the energy at `32 * b`. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

namespace TrialShellBounds

variable {H : Hilbert} {S : Spectrum H} {C : ℕ → Op H} {a ζ : ℝ}
    (D : TrialShellBounds S C a ζ)

include D in
private theorem cutoff_exists (L : ℝ) : ∃ n : ℕ, L < a * (2 : ℝ)^n / 2 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2*L/a) (show (1 : ℝ) < 2 by norm_num)
  have he := (div_lt_iff₀ D.scale_pos).mp hn
  exact ⟨n, by linarith [mul_comm a ((2 : ℝ)^n)]⟩

private def cutoffIndex (L : ℝ) : ℕ := (D.cutoff_exists L).choose

private theorem cutoffIndex_lt (L : ℝ) : L < a * (2 : ℝ)^(D.cutoffIndex L) / 2 :=
  (D.cutoff_exists L).choose_spec

include D in
private theorem shell_mul_energyCut_zero {L : ℝ} {j : ℕ}
    (hr : L < a * (2 : ℝ)^j / 2) : C j * S.P (Iic L) = 0 := by
  have hs : MeasurableSet (trialShell a j) := measurableSet_Icc
  have he : trialShell a j ∩ Iic L = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    exact (hr.trans_le he.1.1).not_ge he.2
  have hzero : S.P (∅ : Set ℝ) = 0 := by
    ext v : 1
    exact (lawZero _ MeasurableSet.empty v).mp measure_empty
  calc
    C j * S.P (Iic L) = (C j * S.P (trialShell a j)) * S.P (Iic L) := by
      rw [(D.support j).2]
    _ = 0 := by rw [mul_assoc, ← S.inter _ _ hs measurableSet_Iic, he, hzero, mul_zero]

/-- Both copies of the free upper cut are exact. Only finitely many
shells can meet either copy. -/
def compression (L : ℝ) : Op H :=
  ∑ j ∈ Finset.range (D.cutoffIndex L), S.P (Iic L) * C j * S.P (Iic L)

theorem compression_selfAdjoint (L : ℝ) : IsSelfAdjoint (D.compression L) := by
  classical
  change star (D.compression L) = D.compression L
  unfold compression
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [star_mul, star_mul, (S.symm _ measurableSet_Iic).star_eq,
    (D.symmetric j).star_eq, mul_assoc]

theorem compression_apply {L : ℝ} {v : H.E} (hv : S.P (Iic L) v ∈ S.operator.domain) :
    D.compression L v = S.P (Iic L) (D.interaction ⟨S.P (Iic L) v, hv⟩) := by
  classical
  change (∑ j ∈ Finset.range (D.cutoffIndex L), S.P (Iic L) * C j * S.P (Iic L)) v =
    S.P (Iic L) (∑' j, C j (S.P (Iic L) v))
  rw [tsum_eq_sum (s := Finset.range (D.cutoffIndex L))]
  · simp only [sum_apply, mul_apply_eq_comp, map_sum]
  · intro j hj
    have hidx : D.cutoffIndex L ≤ j :=
      Nat.le_of_not_gt (fun h => hj (Finset.mem_range.mpr h))
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hidx
    have hr := (D.cutoffIndex_lt L).trans_le
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow D.scale_pos.le)
        (by norm_num : (0 : ℝ) ≤ 2))
    exact DFunLike.congr_fun (D.shell_mul_energyCut_zero hr) v

theorem compression_commutes {B : Op H} (L : ℝ)
    (hP : Commute (S.P (Iic L)) B) (hC : ∀ j, Commute (C j) B) :
    Commute (D.compression L) B := by
  unfold compression
  exact Commute.sum_left _ _ _ fun j _ => (hP.mul_left (hC j)).mul_left hP

/-- An input below ℓ has its shell interaction below 4*ℓ, solely from
the prescribed two-sided dyadic supports. -/
theorem interaction_support {L ℓ : ℝ} (hL : 4*ℓ ≤ L)
    (v : S.operator.domain) (hv : S.P (Iic ℓ) v = (v : H.E)) :
    S.P (Iic L) (D.interaction v) = D.interaction v := by
  change S.P (Iic L) (∑' j, C j v) = ∑' j, C j v
  rw [(S.P _).map_tsum (D.summable v)]
  apply tsum_congr
  intro j
  by_cases h : ℓ < a * (2 : ℝ)^j / 2
  · have he := DFunLike.congr_fun (D.shell_mul_energyCut_zero h) (v : H.E)
    change C j (S.P (Iic ℓ) v) = 0 at he
    rw [hv] at he
    rw [he, map_zero]
  · have hs : MeasurableSet (trialShell a j) := measurableSet_Icc
    have hsub : trialShell a j ⊆ Iic L := by
      intro e he
      change e ≤ L
      have hu : e ≤ 2*a*(2 : ℝ)^j := he.2
      linarith [le_of_not_gt h]
    have he : S.P (Iic L) * S.P (trialShell a j) = S.P (trialShell a j) := by
      rw [← S.inter _ _ measurableSet_Iic hs, inter_eq_right.mpr hsub]
    have hj : S.P (Iic L) * C j = C j := by
      calc
        _ = S.P (Iic L) * (S.P (trialShell a j) * C j) := by rw [(D.support j).1]
        _ = C j := by rw [← mul_assoc, he, (D.support j).1]
    exact DFunLike.congr_fun hj (v : H.E)

/-- The finite compression agrees with the whole interaction on every
free column below ℓ whenever the cap is at least 4*ℓ. -/
theorem compression_eq_interaction {L ℓ : ℝ} (hL : 4*ℓ ≤ L) (hle : ℓ ≤ L)
    (v : S.operator.domain) (hv : S.P (Iic ℓ) v = (v : H.E)) :
    D.compression L v = D.interaction v := by
  have hP : S.P (Iic L) v = (v : H.E) := by
    have he : S.P (Iic L) * S.P (Iic ℓ) = S.P (Iic ℓ) := by
      rw [← S.inter _ _ measurableSet_Iic measurableSet_Iic,
        inter_eq_right.mpr (Iic_subset_Iic.mpr hle)]
    simpa only [mul_apply_eq_comp, hv] using DFunLike.congr_fun he (v : H.E)
  have hm : S.P (Iic L) v ∈ S.operator.domain := by rw [hP]; exact v.property
  rw [D.compression_apply hm]
  have he : (⟨S.P (Iic L) v, hm⟩ : S.operator.domain) = v := Subtype.ext hP
  rw [he, D.interaction_support hL v hv]

end TrialShellBounds

end QG.Scalar.Scattering
