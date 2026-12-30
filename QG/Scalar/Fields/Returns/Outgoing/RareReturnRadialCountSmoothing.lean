import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialWidthCommutator
import QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

/-! Summation of occupation widths against a symmetric column of linear count growth. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Scattering Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

private def rareReturn_countSlice (n : ℕ) : Op x.H := x.F.number.P {(n : ℝ)}

private theorem rareReturn_countSlice_norm (n : ℕ) (u : x.H.E) :
    ‖rareReturn_countSlice n u‖ ≤ ‖u‖ :=
  (fromSpectral x.F.number).toEvents.contract (measurableSet_singleton (n : ℝ)) u

private theorem rareReturn_countSlice_wave (n m : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave m (rareReturn_countSlice n u) k =
      if m = n then x.F.wave m u k else 0 := by
  simpa only [rareReturn_countSlice, mem_singleton_iff, Nat.cast_inj] using
    x.F.count {(n : ℝ)} (measurableSet_singleton (n : ℝ)) m u

private theorem rareReturn_countSlice_sq (n : ℕ) (v : x.H.E) :
    ‖rareReturn_countSlice n v‖^2 = (sectorInner (x.F.wave n v) (x.F.wave n v)).re := by
  have h := fock_sector_diagonal_hasSum x.F (rareReturn_countSlice n v)
  have he (m : ℕ) : (sectorInner (x.F.wave m (rareReturn_countSlice n v))
      (x.F.wave m (rareReturn_countSlice n v))).re =
        if m = n then (sectorInner (x.F.wave n v) (x.F.wave n v)).re else 0 := by
    by_cases hm : m = n
    · subst m
      rw [ite_eq_left rfl, Boson.sectorInner_congr
        ((rareReturn_countSlice_wave n n v).mono fun _ h => h.trans (ite_eq_left rfl))
        ((rareReturn_countSlice_wave n n v).mono fun _ h => h.trans (ite_eq_left rfl))]
    · rw [ite_eq_right hm, Boson.sectorInner_congr
        ((rareReturn_countSlice_wave n m v).mono fun _ h => h.trans (ite_eq_right hm))
        ((rareReturn_countSlice_wave n m v).mono fun _ h => h.trans (ite_eq_right hm))]
      simp [sectorInner]
  rw [← h.tsum_eq, tsum_congr he, tsum_ite_eq]

private theorem rareReturn_countSlice_sum (v : x.H.E) :
    HasSum (fun n : ℕ => rareReturn_countSlice n v) v := by
  let D : Set ℝ := ⋃ n : ℕ, ({(n : ℝ)} : Set ℝ)
  have hd : Pairwise (fun m n : ℕ => Disjoint ({(m : ℝ)} : Set ℝ) {(n : ℝ)}) :=
    fun _ _ h => Set.disjoint_singleton.mpr fun he => h (Nat.cast_injective he)
  have hD : MeasurableSet D := MeasurableSet.iUnion fun _ => measurableSet_singleton _
  have hv : x.F.number.P D v = v := by
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.count D hD n v] with k hk
    have hn : (n : ℝ) ∈ D := Set.mem_iUnion.mpr ⟨n, rfl⟩
    exact hk.trans (ite_eq_left hn)
  have hs : HasSum (fun n : ℕ => rareReturn_countSlice n v) (x.F.number.P D v) :=
    x.F.number.add _ (fun _ => measurableSet_singleton _) hd v
  rwa [hv] at hs

private theorem rareReturn_countSlice_core (n : ℕ) (u : collisionCoreSubmodule x) :
    rareReturn_countSlice n u ∈ collisionCore x ∧ finiteCount x n (rareReturn_countSlice n u) := by
  have hcnt : finiteCount x n (rareReturn_countSlice n u) := by
    apply (finiteCount_iff n _).mpr
    intro m hm
    filter_upwards [rareReturn_countSlice_wave n m (u : x.H.E)] with k hk
    exact hk.trans (ite_eq_right hm.ne')
  obtain ⟨_, B, hB, _⟩ := u.property
  refine ⟨⟨n, B, ?_, hcnt⟩, hcnt⟩
  apply (boundedEnergy_iff B _).mpr
  intro m
  filter_upwards [rareReturn_countSlice_wave n m (u : x.H.E),
    (boundedEnergy_iff B (u : x.H.E)).mp hB m] with k hk he hgt
  rw [hk, he hgt, ite_self]

private theorem rareReturn_countSlice_zero_of_lt {N n : ℕ} {v : x.H.E}
    (hv : finiteCount x N v) (hn : N < n) : rareReturn_countSlice n v = 0 := by
  apply Boson.wave_eq_zero x.F
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [rareReturn_countSlice_wave n n v, (finiteCount_iff N v).mp hv n hn]
      with k hk hvk
    exact (hk.trans (ite_eq_left rfl)).trans hvk
  · filter_upwards [rareReturn_countSlice_wave n m v] with k hk
    exact hk.trans (ite_eq_right hm)

private theorem rareReturn_countSlice_finite_sum (v : x.H.E) {N : ℕ}
    (hN : finiteCount x N v) :
    ∑ n ∈ Finset.range (N+1), rareReturn_countSlice n v = v := by
  symm
  conv_lhs => rw [← (rareReturn_countSlice_sum v).tsum_eq]
  apply tsum_eq_sum
  intro n hn
  exact rareReturn_countSlice_zero_of_lt hN (by simpa only [Finset.mem_range, Nat.lt_succ_iff, not_le] using hn)

private theorem rareReturn_countSlice_selfAdjoint (n : ℕ) :
    (rareReturn_countSlice n : Op x.H).adjoint = rareReturn_countSlice n :=
  (x.F.number.symm _ (measurableSet_singleton _)).adjoint_eq

private theorem rareReturn_countSlice_idem (n : ℕ) (u : x.H.E) :
    rareReturn_countSlice n (rareReturn_countSlice n u) = rareReturn_countSlice n u := by
  have h := (x.F.number.inter {(n : ℝ)} {(n : ℝ)} (measurableSet_singleton _)
    (measurableSet_singleton _)).symm
  rw [inter_self] at h
  exact DFunLike.congr_fun h u

private theorem rareReturn_countSlice_symmetric_bound
    (K : collisionCoreSubmodule x →ₗ[ℂ] x.H.E)
    (hK : ∀ u v : collisionCoreSubmodule x, ⟪K u, (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), K v⟫_ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x), finiteCount x n u → ‖K u‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖)
    (n : ℕ) (u : collisionCoreSubmodule x) :
    ‖rareReturn_countSlice n (K u)‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖ := by
  let P : Op x.H := rareReturn_countSlice n
  have hbound (v : collisionCoreSubmodule x) : ‖⟪(v : x.H.E), P (K u)⟫_ℂ‖ ≤
      ‖(v : x.H.E)‖ * (M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) := by
    let a : collisionCoreSubmodule x := ⟨P v, (rareReturn_countSlice_core n v).1⟩
    calc
      _ = ‖⟪K a, (u : x.H.E)⟫_ℂ‖ := by
        rw [hK a u, ← P.adjoint_inner_right, rareReturn_countSlice_selfAdjoint]
      _ ≤ ‖K a‖ * ‖(u : x.H.E)‖ := norm_inner_le_norm _ _
      _ ≤ (M * ((n : ℝ)+1) * ‖(a : x.H.E)‖) * ‖(u : x.H.E)‖ :=
        mul_le_mul_of_nonneg_right (hprice n a (rareReturn_countSlice_core n v).2) (norm_nonneg _)
      _ ≤ (M * ((n : ℝ)+1) * ‖(v : x.H.E)‖) * ‖(u : x.H.E)‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (rareReturn_countSlice_norm n (v : x.H.E)) (by positivity)) (norm_nonneg _)
      _ = _ := by ring
  have hall (v : x.H.E) : ‖⟪v, P (K u)⟫_ℂ‖ ≤ ‖v‖ * (M * ((n : ℝ)+1) * ‖(u : x.H.E)‖) := by
    have hc : Continuous (fun v : x.H.E => ⟪v, P (K u)⟫_ℂ) := continuous_id.inner continuous_const
    exact closure_minimal (fun v hv => hbound ⟨v, hv⟩)
      (isClosed_le hc.norm (continuous_norm.mul continuous_const)) (dense_collisionCore x v)
  have h := hall (P (K u))
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  have hn := norm_nonneg (P (K u))
  by_cases hz : ‖P (K u)‖ = 0
  · change ‖P (K u)‖ ≤ _
    rw [hz]
    positivity
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne hn (Ne.symm hz))).mp (by simpa only [pow_two] using h)

private theorem rareReturn_summable_count_width :
    Summable (fun n : ℕ => ((n : ℝ)+1) * (1/2 : ℝ)^n) := by
  have ht : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  simpa only [add_mul, pow_zero, pow_one, one_mul] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 ht).add
      (summable_pow_mul_geometric_of_norm_lt_one 0 ht)

/-- In either order the linear count loss from a symmetric core column
is summable against the sectorwise relative width. The second order uses
symmetry to place the count projection on the test vector. -/
theorem rareReturn_count_width_compositions
    (W J : Op x.H) (K : collisionCoreSubmodule x →ₗ[ℂ] x.H.E)
    (Wc Jc : collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x)
    (hWc : ∀ u, (Wc u : x.H.E) = W u) (hJc : ∀ u, (Jc u : x.H.E) = J u)
    (hcomm : ∀ u, W (K u) = K (Wc u))
    (hK : ∀ u v : collisionCoreSubmodule x, ⟪K u, (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), K v⟫_ℂ)
    {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hprice : ∀ n (u : collisionCoreSubmodule x), finiteCount x n u → ‖K u‖ ≤ M * ((n : ℝ)+1) * ‖(u : x.H.E)‖)
    (hwidth : ∀ n v, ‖rareReturn_countSlice n (J v)‖ ≤
      A * (1/2 : ℝ)^n * ‖rareReturn_countSlice n (W v)‖)
    (u : collisionCoreSubmodule x) :
    let C := A * M * ∑' n : ℕ, ((n : ℝ)+1) * (1/2 : ℝ)^n
    ‖K (Jc u)‖ ≤ C * ‖W u‖ ∧ ‖J (K u)‖ ≤ C * ‖W u‖ := by
  intro C
  let a (n : ℕ) := ((n : ℝ)+1) * (1/2 : ℝ)^n
  let b (n : ℕ) := A * M * a n * ‖W u‖
  have hs : Summable b := (rareReturn_summable_count_width.mul_left (A*M)).mul_right _
  have hbn (n : ℕ) : 0 ≤ b n := by dsimp [b, a]; positivity
  have hsum : (∑' n, b n) = C * ‖W u‖ := by
    exact ((rareReturn_summable_count_width.hasSum.mul_left (A*M)).mul_right ‖W u‖).tsum_eq
  constructor
  · obtain ⟨N, _, _, hN⟩ := (Jc u).property
    let v (n : ℕ) : collisionCoreSubmodule x :=
      ⟨rareReturn_countSlice n (Jc u : x.H.E), (rareReturn_countSlice_core n (Jc u)).1⟩
    have hv : ∑ n ∈ Finset.range (N+1), v n = Jc u := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using rareReturn_countSlice_finite_sum (Jc u : x.H.E) hN
    have hp (n : ℕ) : ‖K (v n)‖ ≤ b n := by
      refine (hprice n (v n) (rareReturn_countSlice_core n (Jc u)).2).trans ?_
      have h₁ : ‖(v n : x.H.E)‖ ≤ A * (1/2 : ℝ)^n * ‖W u‖ := by
        change ‖rareReturn_countSlice n (Jc u : x.H.E)‖ ≤ _
        rw [hJc]
        exact (hwidth n u).trans (mul_le_mul_of_nonneg_left (rareReturn_countSlice_norm n (W u)) (by positivity))
      refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
      dsimp only [b, a]
      ring
    rw [← hv, map_sum, ← hsum]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => hp n)).trans
      (hs.sum_le_tsum _ (fun n _ => hbn n)))
  · have hp (n : ℕ) : ‖rareReturn_countSlice n (J (K u))‖ ≤ b n := by
      refine (hwidth n (K u)).trans ?_
      rw [hcomm]
      have hn := rareReturn_countSlice_symmetric_bound K hK hM hprice n (Wc u)
      rw [hWc] at hn
      refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_
      dsimp only [b, a]
      ring
    have hz := hs.of_nonneg_of_le (fun n => norm_nonneg (rareReturn_countSlice n (J (K u)))) hp
    conv_lhs => rw [← (rareReturn_countSlice_sum (J (K u))).tsum_eq]
    rw [← hsum]
    exact (norm_tsum_le_tsum_norm hz).trans (hz.tsum_le_tsum hp hs)

end QG.Scalar.Fields
