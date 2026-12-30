import QG.Scalar.Scattering.Products.OrderedFinite
import QG.Scalar.Scattering.Products.OrderedSplit
import QG.Scalar.Scattering.Products.OrderedTangent
import QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

/-! The bounded lowering map on a finite interval of occupations. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson
open private complex_coeff_real_power_zero from QG.Scalar.Fields.Returns.Closing.RareReturnOpeningColumn

variable {H : Hilbert} (S : Sectors H)

/-- Lower by one real configuration leg and retain output occupations up to `N`. -/
def orderedLower (N : ℕ) (h : realFrameSpace) : Op H :=
  ∑ k ∈ Finset.range (N+1), (orderedInsert (orderedPower S 1 h)).adjoint.comp (orderedSplit S 1 k)

private theorem orderedLower_split_count (k n : ℕ) (z : H.E) (hne : 1+k ≠ n) :
    orderedSplit S 1 k (orderedCount S n z) = 0 := by
  rw [← orderedSplit_count S 1 k (orderedCount S n z), orderedCount_count, ite_eq_right hne, map_zero]

theorem orderedLower_vac (N : ℕ) (h : realFrameSpace) :
    orderedLower S N h S.vac = 0 := by
  rw [← orderedPower_zero S 0, orderedLower, sum_apply]
  apply Finset.sum_eq_zero
  intro k _
  rw [ContinuousLinearMap.comp_apply,
    show orderedPower S 0 0 = orderedCount S 0 (S.expVec (configuration 0)) from rfl,
    orderedLower_split_count S k 0 _ (by omega), map_zero]

theorem orderedLower_count {N k : ℕ} (hk : k ≤ N) (h : realFrameSpace) (z : H.E) :
    orderedLower S N h (orderedCount S (k+1) z) =
      (orderedInsert (orderedPower S 1 h)).adjoint (orderedSplit S 1 k z) := by
  rw [orderedLower, sum_apply, Finset.sum_eq_single_of_mem k
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
  · rw [ContinuousLinearMap.comp_apply, Nat.add_comm k 1, orderedSplit_count]
  · intro j _ hj
    rw [ContinuousLinearMap.comp_apply, orderedLower_split_count S j (k+1) z (by omega), map_zero]

theorem orderedLower_power {N k : ℕ} (hk : k ≤ N) (h v : realFrameSpace) :
    orderedLower S N h (orderedPower S (k+1) v) = (⟪h, v⟫_ℝ : ℂ) • orderedPower S k v := by
  have hCount := orderedLower_count S hk h (orderedPower S (k+1) v)
  rw [orderedCount_power] at hCount
  rw [hCount, Nat.add_comm k 1, orderedSplit_power, orderedInsert_adjoint,
    orderedPower_inner, pow_one, Nat.factorial_one, Nat.cast_one, div_one]

private theorem orderedLower_tangent_coeff (u h : realFrameSpace) {w : H.E}
    (hw : ∀ v : realFrameSpace, ⟪w, S.expVec (configuration v)⟫_ℂ =
      (⟪h, v⟫_ℝ : ℂ) * Complex.exp (⟪u, v⟫_ℝ : ℂ))
    (v : realFrameSpace) (n : ℕ) :
    ⟪w, orderedPower S n v⟫_ℂ = match n with
      | 0 => 0
      | k+1 => (⟪h, v⟫_ℝ : ℂ) * ⟪S.expVec (configuration u), orderedPower S k v⟫_ℂ := by
  let c : ℂ := ⟪h, v⟫_ℝ
  let d : ℂ := ⟪u, v⟫_ℝ
  let a (k : ℕ) := ⟪w, orderedPower S k v⟫_ℂ
  let b (k : ℕ) := ⟪S.expVec (configuration u), orderedPower S k v⟫_ℂ
  let e : ℕ → ℂ
    | 0 => 0
    | k+1 => c * b k
  have hScale (x : realFrameSpace) (t : ℝ) :
      (⟪x, t • v⟫_ℝ : ℂ) = (t : ℂ) * (⟪x, v⟫_ℝ : ℂ) := calc
    _ = pairAmp (configuration x) (configuration (t • v)) := (config_pair x (t • v)).symm
    _ = pairAmp (configuration x) ((t : ℂ) • configuration v) :=
      realFrame_pair_congr Filter.EventuallyEq.rfl (config_smul t v)
    _ = _ := by rw [pair_smul_right, config_pair]
  have ha (t : ℝ) : HasSum (fun k => a k * (t : ℂ)^k) ((t : ℂ) * c * Complex.exp ((t : ℂ) * d)) := by
    have hs : HasSum (fun k => a k * (t : ℂ)^k) ⟪w, S.expVec (configuration (t • v))⟫_ℂ := by
      refine ((orderedPower_sum S t v).mapL (innerSL ℂ w)).congr_fun fun k => ?_
      simp only [map_smul, innerSL_apply_apply, smul_eq_mul, a]
      exact mul_comm _ _
    have hPair := (hw (t • v)).trans
      (congrArg₂ (fun x y : ℂ => x * Complex.exp y) (hScale h t) (hScale u t))
    rwa [hPair] at hs
  have he (t : ℝ) : HasSum (fun k => e k * (t : ℂ)^k) ((t : ℂ) * c * Complex.exp ((t : ℂ) * d)) := by
    have hb : HasSum (fun k => (t : ℂ)^k * b k)
        ⟪S.expVec (configuration u), S.expVec (configuration (t • v))⟫_ℂ := by
      simpa only [map_smul, innerSL_apply_apply, smul_eq_mul, b] using
        (orderedPower_sum S t v).mapL (innerSL ℂ (S.expVec (configuration u)))
    have hPair := (S.coherent_pair (config_valid u) (config_valid (t • v))).trans
      (congrArg Complex.exp ((config_pair u (t • v)).trans (hScale u t)))
    rw [hPair] at hb
    have hTail : HasSum (fun k => e (k+1) * (t : ℂ)^(k+1))
        ((t : ℂ) * c * Complex.exp ((t : ℂ) * d)) := by
      refine (hb.mul_left ((t : ℂ) * c)).congr_fun fun k => ?_
      simp only [e, pow_succ]
      ring
    simpa only [Finset.sum_range_one, e, zero_mul, add_zero] using
      (hasSum_nat_add_iff (f := fun k => e k * (t : ℂ)^k) 1).mp hTail
  exact sub_eq_zero.mp (complex_coeff_real_power_zero (a := fun k => a k - e k)
    (fun t => by simpa only [sub_mul, sub_self] using (ha t).sub (he t)) n)

/-- On the finite occupation domain, moving the lowering map to the first
slot gives the coherent tangent. -/
theorem orderedLower_pair {N : ℕ} (u h : realFrameSpace) {w : H.E}
    (hw : ∀ v : realFrameSpace, ⟪w, S.expVec (configuration v)⟫_ℂ =
      (⟪h, v⟫_ℝ : ℂ) * Complex.exp (⟪u, v⟫_ℝ : ℂ))
    {z : H.E} (hz : z ∈ orderedLow S N) :
    ⟪S.expVec (configuration u), orderedLower S N h z⟫_ℂ = ⟪w, z⟫_ℂ := by
  let T := (innerSL ℂ (S.expVec (configuration u))).comp (orderedLower S N h) - innerSL ℂ w
  have hPower (k : ℕ) (hk : k ≤ N) (v : realFrameSpace) :
      orderedPower S k v ∈ T.ker := by
    apply sub_eq_zero.mpr
    change ⟪S.expVec (configuration u), orderedLower S N h (orderedPower S k v)⟫_ℂ =
      ⟪w, orderedPower S k v⟫_ℂ
    rw [orderedLower_tangent_coeff S u h hw v k]
    cases k with
    | zero => rw [orderedPower_zero, orderedLower_vac, inner_zero_right]
    | succ k => rw [orderedLower_power S (Nat.le_of_succ_le hk), inner_smul_right]
  have hKer : z ∈ T.ker := by
    rw [← orderedLow_sum S hz]
    refine Submodule.sum_mem _ fun k hk => ?_
    have hSpan : Submodule.span ℂ (Set.range (orderedPower S k)) ≤ T.ker :=
      Submodule.span_le.mpr (by
        rintro _ ⟨v, rfl⟩
        exact hPower k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) v)
    exact closure_minimal hSpan T.isClosed_ker (orderedPower_span S k z)
  exact sub_eq_zero.mp hKer

end QG.Scalar.Scattering
