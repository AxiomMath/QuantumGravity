import QG.Scalar.Integration.Splitting.RegisteredSplittingWindows

/-! Fixed occupations on the plateau of the actual splitting cutoff. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.RadialDelay QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants}

/-- A fixed occupation range is eventually inside the cap and on the
unit plateau of the registered profile. -/
theorem datedFlight_plateau_eventually {N : ℕ} {W : Windows} {j₀ : ℕ} {w : SplittingWindows N c}
    (h : Scheduled W j₀ w) (m : ℕ) :
    ∀ᶠ n in atTop, ∀ a ≤ m, a ≤ w.cap n ∧ w.F n a = 1 := by
  let r (n : ℕ) := (2 : ℝ) ^ (w.d + n)
  have ht : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n w.d))
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [ht.eventually_ge_atTop (2 * (m + 1 : ℝ))] with n hn
  have hr : 1 ≤ r n := one_le_pow₀ (by norm_num)
  have hj : 1 ≤ w.J n := (by norm_num : (1 : ℝ) ≤ 3).trans (w.stage n).1
  have hj₀ : 0 < w.J n := zero_lt_one.trans_le hj
  have hJbound : w.J n ^ (1 / 8 : ℝ) ≤ 2 * r n := by
    calc
      _ ≤ w.J n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hj (by norm_num)
      _ = w.J n := Real.rpow_one _
      _ ≤ 1 + Real.log (1 + r n) := (w.stage n).2
      _ ≤ 2 * r n := by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + r n by positivity)]
  have hOcc : m + 1 ≤ occupation (r n) (w.J n) := by
    rw [occupation, Nat.le_floor_iff (by positivity : 0 ≤ r n ^ 2 * w.J n ^ (-1 / 8 : ℝ)),
      show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.rpow_neg hj₀.le, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hj₀ _)).mpr
    calc
      _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * r n) := mul_le_mul_of_nonneg_left hJbound (by positivity)
      _ = (2 * (m + 1 : ℝ)) * r n := by push_cast; ring
      _ ≤ r n ^ 2 := by
        simpa only [pow_two] using mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ r n)
  have hOcc₀ : 0 < occupation (r n) (w.J n) := (Nat.succ_pos m).trans_le hOcc
  intro a ha
  have ha' : a ≤ occupation (r n) (w.J n) := ha.trans ((Nat.le_succ m).trans hOcc)
  rw [h.cap n, h.value n a]
  refine ⟨?_, (occupation_spec c hOcc₀ a).2.1 ha'⟩
  change a ≤ 2 * occupation (r n) (w.J n)
  omega

/-- A sufficiently small physical momentum in a shell forces its index
into the same fixed-count plateau, independently of the colour. -/
theorem datedFlight_plateau {N : ℕ} {W : Windows} {j₀ : ℕ} {w : SplittingWindows N c}
    (h : Scheduled W j₀ w) (m : ℕ) :
    ∃ δ > (0 : ℝ), ∀ n,
      (∃ k ∈ wickVertexPhysicalShell ((2 : ℝ) ^ (w.d + n))
        (wickVertexDyadicStageLength (w.J n)), ‖k‖ ≤ δ) →
      ∀ a ≤ m, a ≤ w.cap n ∧ w.F n a = 1 := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (datedFlight_plateau_eventually h m)
  let lo (n : ℕ) :=
    1 / (4 * (2 : ℝ) ^ (w.d + n) * wickVertexDyadicStageLength (w.J n))
  have hlo (n : ℕ) : 0 < lo n := by
    have hlog : 0 ≤ Real.log (w.J n) := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 3).trans (w.stage n).1)
    have hlength : 0 < wickVertexDyadicStageLength (w.J n) := by
      unfold wickVertexDyadicStageLength
      linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log (w.J n) by linarith)]
    unfold lo
    positivity
  let s := Finset.range (n₀ + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n₀)⟩
  let b := s.inf' hs lo
  have hb : 0 < b := (Finset.lt_inf'_iff _).2 fun n _ => hlo n
  refine ⟨b / 2, half_pos hb, ?_⟩
  rintro n ⟨k, hk, hsmall⟩
  apply hn₀ n
  by_contra! hn
  have hb' : b ≤ lo n := Finset.inf'_le lo (Finset.mem_range.mpr (by omega))
  exact (not_lt_of_ge (hb'.trans (hk.1.trans hsmall))) (half_lt_self hb)

end QG.Scalar.Scattering
