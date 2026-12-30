import QG.Scalar.Scattering.UpperClock.Operators.UpperFrozenProjection
import QG.Scalar.Scattering.UpperClock.Operators.UpperDelayProtection

/-! Frozen-count events with a low-count plateau reduce the upper compression. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass Canonical.RadialDelay Canonical.UpperClock

open private reserveDataLane reserveDataLane_count
  from QG.Scalar.Scattering.Reserves.ReserveDataDecay
open private CellReserve.Data.spaceComplete from QG.Canonical.CellReserve

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff}
variable {V : CellReserve.Data x M ϑ} {X : Op x.H}

private theorem upperFrozenCount_le_sector (c : Constants) (u : ℝ) {n : ℕ} (p : Shell n) :
    upperFrozenCount c u p ≤ n := by
  unfold upperFrozenCount
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin n))

private theorem upperFrozenSpectral_numberCut (x : Realized c) (u : ℝ) (K : ℕ) (S : Set ℕ)
    (hS : ∀ n ≤ K, n ∈ S ↔ 0 ∈ S) :
    (upperFrozenSpectral x u).P S * x.F.number.P (Iic (K : ℝ)) =
      if 0 ∈ S then x.F.number.P (Iic (K : ℝ)) else 0 := by
  let E := (upperFrozenSpectral x u).P S
  let N := x.F.number.P (Iic (K : ℝ))
  apply ContinuousLinearMap.ext
  intro v
  change E (N v) = (if 0 ∈ S then N else 0) v
  have hw (n : ℕ) : x.F.wave n (E (N v)) =ᵐ[volume] fun k =>
      if 0 ∈ S then x.F.wave n (N v) k else 0 := by
    filter_upwards [upperFrozenSpectral_wave x u S n (N v),
      x.F.count _ measurableSet_Iic n v] with k he hnwave
    rw [he]
    by_cases hn : n ≤ K
    · rw [hS _ ((upperFrozenCount_le_sector c u (c.hbar • k)).trans hn)]
    · have hn' : ¬ (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hn
      change x.F.wave n (N v) k =
        (if (n : ℝ) ≤ (K : ℝ) then x.F.wave n v k else 0) at hnwave
      rw [ite_eq_right hn'] at hnwave
      simp only [hnwave, ite_self]
  by_cases h0 : 0 ∈ S
  · rw [ite_eq_left h0]
    exact wave_extensionality x.F fun n => (hw n).mono fun k hk => by simpa only [h0, ite_true] using hk
  · rw [ite_eq_right h0]
    change E (N v) = 0
    exact Boson.wave_eq_zero x.F _ fun n => (hw n).mono fun k hk => by
      simpa only [h0, ite_false, Pi.zero_apply] using hk

private theorem upperFrozenSpectral_commute_of_numberCut (x : Realized c) (u : ℝ) (K : ℕ)
    (S : Set ℕ) (hS : ∀ n ≤ K, n ∈ S ↔ 0 ∈ S) {A : Op x.H}
    (hA : IsSelfAdjoint A) (hAN : A * x.F.number.P (Iic (K : ℝ)) = A) :
    Commute A ((upperFrozenSpectral x u).P S) := by
  let E := (upperFrozenSpectral x u).P S
  let N := x.F.number.P (Iic (K : ℝ))
  have hNE : N * E = E * N :=
    (upperFrozenSpectral_number_commute x u S measurableSet_Iic).symm.eq
  have hr : A * E = if 0 ∈ S then A else 0 := calc
    _ = A * (N * E) := by rw [← mul_assoc, hAN]
    _ = _ := by
      rw [hNE, upperFrozenSpectral_numberCut x u K S hS]
      split <;> simp [hAN]
  have hl := congrArg star hr
  have hE : IsSelfAdjoint E := (upperFrozenSpectral x u).symm S MeasurableSet.of_discrete
  rw [star_mul, hE.star_eq, hA.star_eq] at hl
  change A * E = E * A
  rw [hr, hl]
  split <;> simp [hA.star_eq]

private theorem numberCut_right_of_numberAt (x : Realized c) {K n : ℕ} (hn : n ≤ K)
    {A : Op x.H} (hA : IsSelfAdjoint A) (hNA : CellFrame.numberAt x n * A = A) :
    A * x.F.number.P (Iic (K : ℝ)) = A := by
  let Q := CellFrame.numberAt x n
  let N := x.F.number.P (Iic (K : ℝ))
  have hAQ : A * Q = A := by
    have hQ : IsSelfAdjoint Q := x.F.number.symm _ (measurableSet_singleton (n : ℝ))
    change Q * A = A at hNA
    simpa only [star_mul, hA.star_eq, hQ.star_eq] using congrArg star hNA
  have hQN : Q * N = Q := by
    change x.F.number.P {(n : ℝ)} * x.F.number.P (Iic (K : ℝ)) = _
    have hsub : ({(n : ℝ)} : Set ℝ) ⊆ Iic (K : ℝ) := by
      rw [singleton_subset_iff, mem_Iic]
      exact_mod_cast hn
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Iic,
      inter_eq_left.mpr hsub]
    rfl
  calc
    A * N = (A * Q) * N := by rw [hAQ]
    _ = A := by rw [mul_assoc, hQN, hAQ]

private theorem upperFrozenSpectral_cell_commute (x : Realized c) (M : UpperMesh)
    (j : ℕ) (u : ℝ) (S : Set ℕ) :
    Commute (cellProjection x M j) ((upperFrozenSpectral x u).P S) := by
  have he := upperFrozenSpectral_charge_commute x u S
    (measurable_fst (cellEvent_measurable c M j))
  rw [← x.F.totalEnergy (cellEvent c M j) (cellEvent_measurable c M j)] at he
  exact he.symm

private theorem upperFrozenSpectral_reserve_commute (V : CellReserve.Data x M ϑ)
    (j K : ℕ) (S : Set ℕ) (hS : ∀ n ≤ K, n ∈ S ↔ 0 ∈ S) (hK : 4 ≤ K)
    (hhigh : 16 ≤ M.edge j)
    (hwidth : M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4) :
    Commute (V.R j) ((upperFrozenSpectral x (M.edge (j+1))).P S) := by
  let u := M.edge (j+1)
  let E := (upperFrozenSpectral x u).P S
  let L := V.space j
  have hE : E.adjoint = E := ((upperFrozenSpectral x u).symm S MeasurableSet.of_discrete).adjoint_eq
  have hInv : ∀ v ∈ L, E v ∈ L := by
    let P := L.comap E.toLinearMap
    have hclosed : IsClosed (P : Set x.H.E) :=
      (Submodule.isClosed_topologicalClosure _).preimage E.continuous
    apply show L ≤ P from ?_
    change V.space j ≤ P
    rw [CellReserve.Data.space]
    apply Submodule.topologicalClosure_minimal _ _ hclosed
    apply sup_le
    · intro v hv
      have hle : V.fourSpace j ≤ V.fourSpace j ⊔ ⨆ m, V.largeSpace j m := le_sup_left
      have hvL : v ∈ L := Submodule.le_topologicalClosure _ (hle hv)
      have hvLane : v ∈ reserveDataLane V j 4 := by
        simpa only [reserveDataLane, ite_true] using hv
      have hvK : finiteCount x K v := (finiteCount_iff (x := x) K v).2 fun n hn =>
        reserveDataLane_count V j 4 hvLane n (by omega)
      have hEv : E v = if 0 ∈ S then v else 0 := by
        have he := DFunLike.congr_fun (upperFrozenSpectral_numberCut x u K S hS) v
        change E (x.F.number.P (Iic (K : ℝ)) v) =
          (if 0 ∈ S then x.F.number.P (Iic (K : ℝ)) else (0 : Op x.H)) v at he
        change x.F.number.P (Iic (K : ℝ)) v = v at hvK
        rw [hvK] at he
        by_cases h0 : 0 ∈ S <;> simpa [h0, hvK] using he
      change E v ∈ L
      rw [hEv]
      split
      · exact hvL
      · exact L.zero_mem
    · apply iSup_le
      intro m v hv
      have hle : (⨆ k, V.largeSpace j k) ≤ V.fourSpace j ⊔ ⨆ k, V.largeSpace j k :=
        le_sup_right
      have hvL : v ∈ L := Submodule.le_topologicalClosure _
        (hle (le_iSup (V.largeSpace j) m hv))
      change E v ∈ L
      rw [show E v = _ from upperFrozenSpectral_largeSpace V j m S hv hhigh hwidth]
      split
      · exact hvL
      · exact L.zero_mem
  apply ContinuousLinearMap.ext
  intro v
  change L.starProjection (E v) = E (L.starProjection v)
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hInv _ (L.starProjection_apply_mem v))
  intro w hw
  rw [← map_sub, ← hE, ContinuousLinearMap.adjoint_inner_left]
  exact L.starProjection_inner_eq_zero v _ (hInv w hw)

theorem upperFrozenSpectral_compress_commute (d : Design c M) (V : CellReserve.Data x M ϑ)
    (F : CellFrame.Data x M X) (j : ℕ) (S : Set ℕ)
    (hhigh : 16 ≤ M.edge j)
    (hwidth : M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4)
    (hS : ∀ n ≤ ⌈(1 + M.edge (j+1))^66⌉₊, n ∈ S ↔ 0 ∈ S) :
    Commute ((upperFrozenSpectral x (M.edge (j+1))).P S) (compress d V F j) := by
  let u := M.edge (j+1)
  let K := ⌈(1+u)^66⌉₊
  let E := (upperFrozenSpectral x u).P S
  let P := cellProjection x M j
  have hu : 16 ≤ u := hhigh.trans (M.ordered.monotone (Nat.le_succ j))
  have hbase : 1 ≤ 1+u := by linarith
  have h4 : 4 ≤ K := by
    have hreal : (4 : ℝ) ≤ (K : ℝ) := calc
      _ ≤ 1+u := by linarith
      _ ≤ (1+u)^66 := by simpa only [pow_one] using
        (pow_le_pow_right₀ hbase (show 1 ≤ (66 : ℕ) by norm_num))
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hreal
  have hpow : ⌊(1+u)^4⌋₊ ≤ K := by
    have hreal : (⌊(1+u)^4⌋₊ : ℝ) ≤ (K : ℝ) := calc
      _ ≤ (1+u)^4 := Nat.floor_le (by positivity)
      _ ≤ (1+u)^66 := pow_le_pow_right₀ hbase (by norm_num)
      _ ≤ _ := Nat.le_ceil _
    exact_mod_cast hreal
  have hP : Commute P E := upperFrozenSpectral_cell_commute x M j u S
  have ha : Commute F.Pa E :=
    upperFrozenSpectral_commute_of_numberCut x u K S hS F.activeProjection.1
      (numberCut_right_of_numberAt x (by omega : 3 ≤ K) F.activeProjection.1 F.activeCount)
  have hb : Commute F.Pb E :=
    upperFrozenSpectral_commute_of_numberCut x u K S hS F.pairProjection.1
      (numberCut_right_of_numberAt x (by omega : 2 ≤ K) F.pairProjection.1 F.pairCount)
  have hprotected : Commute (protectedSpace V F j) E :=
    (hP.mul_left (ha.add_left hb)).add_left
      (upperFrozenSpectral_reserve_commute V j K S hS h4 hhigh hwidth)
  have hdelay : Commute (LI x d j) E := by
    unfold LI
    apply (hP.mul_left (Commute.sum_left _ _ E ?_)).mul_left hP
    intro n hn
    apply upperFrozenSpectral_commute_of_numberCut x u K S hS (delayB_selfAdjoint x d.g n (d.D n))
    have hnk : (n : ℝ) ∈ Iic (K : ℝ) := by
      rw [mem_Iic]
      exact_mod_cast (Finset.mem_Icc.mp hn).2.trans hpow
    rw [delayB_number x d.g n (d.D n) measurableSet_Iic, ite_eq_left hnk]
  exact (((Commute.one_left E).sub_left hdelay).mul_left
    ((Commute.one_left E).sub_left hprotected)).symm

/-- Every upper mesh eventually has the height and width needed for the frozen events. -/
theorem upperFrozenCompression_eventually_cell (M : UpperMesh) :
    ∀ᶠ j in atTop, 16 ≤ M.edge j ∧
      M.edge (j+1) - M.edge j ≤ (1 + M.edge (j+1))^(-64 : ℤ) / 4 := by
  filter_upwards [tendsto_atTop.mp M.unbounded 16, M.fineWidth] with j hj hw
  refine ⟨hj, hw.trans ?_⟩
  let a : ℝ := 1 + M.edge (j+1)
  have hu : 16 ≤ M.edge (j+1) := hj.trans (M.ordered.monotone (Nat.le_succ j))
  have ha : 4 ≤ a := by dsimp [a]; linarith
  have hbase : 1 ≤ a := by linarith
  have hpos : 0 < a := by linarith
  have hpower : 4 * a^64 ≤ a^501 := calc
    _ ≤ a * a^64 := mul_le_mul_of_nonneg_right ha (pow_nonneg hpos.le _)
    _ = a^65 := (pow_succ' a 64).symm
    _ ≤ _ := pow_le_pow_right₀ hbase (by norm_num)
  have hle_exp : a^501 ≤ Real.exp (a^501) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  change Real.exp (-Real.exp (a^501)) ≤ a^(-64 : ℤ) / 4
  calc
    _ ≤ Real.exp (-(a^501)) := Real.exp_le_exp.mpr (neg_le_neg hle_exp)
    _ = (Real.exp (a^501))⁻¹ := Real.exp_neg _
    _ ≤ (4 * a^64)⁻¹ := (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (hpower.trans hle_exp)
    _ = _ := by
      rw [zpow_neg, mul_inv_rev, div_eq_mul_inv]
      rfl

end QG.Scalar.Scattering
