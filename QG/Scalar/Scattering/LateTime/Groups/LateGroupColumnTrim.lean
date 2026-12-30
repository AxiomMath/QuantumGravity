import QG.Scalar.Scattering.LateTime.Groups.LateGroupColumn
import QG.Scalar.Scattering.LateTime.Groups.LateGroupMassFloor

/-! The active mass trim for the raw column and its principal-value column. -/

noncomputable section

open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

set_option synthInstance.maxHeartbeats 150000

set_option maxHeartbeats 600000 in
theorem late_group_column_trim {c : Constants} (x : Realized c) (ϑ : Cutoff) (m n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {t E D L B : ℝ} {N : ℕ} {u : x.H.E},
    0 ≤ D → 0 ≤ L → E < B → E ≤ c.mass * Real.exp (-(((2+m+n : ℕ) : ℝ)^2)) →
    2+m+n ≤ N → LateManyWave x N t E D L u → ∀ (a : Spins n) (i : Spins (2+m)),
    (∃ v, ‖lateGroupRaw x ϑ B N m n a i u - v‖ ≤ C*D*η ∧
      LateGroupMassFloor c (Real.exp (-1)*η^24) v) ∧
    ∀ w : ℝ, WidthValid (some w) →
      ∃ v, ‖lateGroupColumn x ϑ B N m n a i w u - v‖ ≤ C*D*η ∧
        LateGroupMassFloor c (Real.exp (-1)*η^24) v := by
  obtain ⟨C₀,hC₀,htrim⟩ := late_group_floor_trim c m n
  let I := Spins (2+m)
  let R := radialMultiplierBound ϑ
  let P := (Fintype.card I : ℝ)^2 * R
  let C := C₀+P*C₀
  have hR : 0 ≤ R := radialMultiplierBound_nonneg ϑ
  have hP : 0 ≤ P := mul_nonneg (sq_nonneg _) hR
  have hC : 0 ≤ C := add_nonneg hC₀ (mul_nonneg hP hC₀)
  refine ⟨C,hC,?_⟩
  filter_upwards [htrim,Ioc_mem_nhdsGT one_pos] with η hηtrim hη t E D L B N u hD hL hE hcap hN hu a i
  let X := LowerClockCartesianL2 m n
  let raw (j : I) : X := lateGroupRaw x ϑ B N m n a j u
  have hraw (j : I) : ∃ v : X, ‖raw j - v‖ ≤ C₀*D*η ∧ LateGroupMassFloor c (η^24) v := by
    have hprofile : LateGroupSum c m n t E D L (raw j) := by
      simpa only [raw,lateGroupRaw,comp_apply] using
        (LateGroupSum.raw (m := m) (n := n) (J := N) (B := B) hu ϑ a j hE hcap hN hD hL)
    exact hηtrim (u := raw j) hD hL hprofile
  choose v hv hvFloor using hraw
  refine ⟨⟨v i,?_,(hvFloor i).mono ?_⟩,?_⟩
  · exact (hv i).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hP hC₀)) hD) hη.1.le)
  · exact mul_le_of_le_one_left (pow_nonneg hη.1.le _)
      (Real.exp_le_one_iff.mpr (by norm_num))
  intro w hw
  let T := lateGroupScalar c ϑ w m n
  let A (k j : I) : X →L[ℂ] X :=
    (lateGroupSpin c true m n k i).comp (T.comp (lateGroupSpin c false m n j k))
  have hAe (k j : I) :
      LateGroupMassFloor c (Real.exp (-1)*η^24) (A k j (v j)) :=
    ((((hvFloor j).spin false j k).scalar ϑ hw).spin true k i)
  have hcol : lateGroupColumn x ϑ B N m n a i w u = ∑ k : I, ∑ j : I, A k j (raw j) := by
    simp only [late_group_column_eq,sum_apply,comp_apply,A,T,raw]
    rfl
  have hspin (out : Bool) (j k : I) (y : X) : ‖lateGroupSpin c out m n j k y‖ ≤ ‖y‖ :=
    ((lateGroupSpin c out m n j k).le_opNorm y).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_lateGroupSpin_le c out m n j k))
  have hscalar (y : X) : ‖T y‖ ≤ R*‖y‖ :=
    (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (norm_lateGroupScalar_le c ϑ w m n) (norm_nonneg _))
  have hterm (k j : I) : ‖A k j (raw j) - A k j (v j)‖ ≤ R*(C₀*D*η) := by
    rw [← (A k j).map_sub]
    let y := raw j-v j
    change ‖lateGroupSpin c true m n k i (T (lateGroupSpin c false m n j k y))‖ ≤ _
    exact (hspin true k i _).trans ((hscalar _).trans
      (mul_le_mul_of_nonneg_left ((hspin false j k y).trans (hv j)) hR))
  refine ⟨∑ k : I, ∑ j : I, A k j (v j),?_,
    LateGroupMassFloor.sum _ fun k => LateGroupMassFloor.sum _ (hAe k)⟩
  rw [hcol,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k : I, ‖(∑ j : I, A k j (raw j)) - ∑ j : I, A k j (v j)‖ := norm_sum_le _ _
    _ ≤ ∑ k : I, ∑ _j : I, R*(C₀*D*η) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm k j)
    _ = (P*C₀)*D*η := by
      dsimp only [P]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    _ ≤ C*D*η := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hC₀) hD) hη.1.le

end QG.Scalar.Scattering
