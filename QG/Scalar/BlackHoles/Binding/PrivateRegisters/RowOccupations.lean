import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowEnergy
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyPatchBanks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The calibrated row budget forces the occupation to grow. In particular
the physical five- and six-particle vacancies remain orthogonal to all
canonical rows above a common scale floor. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan Vacancy)
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Binding.RowOccupations

variable {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c)

private theorem bandSum_le {n : ℕ} (k : Shell n) {S : Set ℝ}
    (hS : ∀ d ∈ S, d ≤ 1) : Body.bandSum c k S ≤ n := by
  unfold Body.bandSum
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · exact hS _ h
      · exact zero_le_one
    _ = _ := by simp

private theorem budget_upper {n : ℕ} {a : ℝ} (ha : 1 ≤ a) (hard : Bool) (k : Shell n) :
    rowBudget c a hard k ≤ 2 * n := by
  have hl : Body.bandSum c k (Body.low a) ≤ n :=
    bandSum_le k fun _ hd => hd.2.trans ((Real.rpow_le_rpow_of_exponent_le ha
      (by norm_num : (-3/4 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero a))
  have hf : Body.bandSum c k (Body.filling a) ≤ n :=
    bandSum_le k fun _ hd => hd.2.trans ((Real.rpow_le_rpow_of_exponent_le ha
      (by norm_num : (-1/4 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero a))
  cases hard <;> simp only [rowBudget, Bool.false_eq_true, ↓reduceIte] <;> linarith

/-- A uniform lower bound on residual occupation at large calibrated scales.
It holds in both copies and on both the hard and static rows. -/
theorem eventually_residual_large (N : ℕ) :
    ∀ᶠ a : ℝ in atTop, ∀ {n : ℕ} {copy hard : Bool} {q : Space3}
      {k : Shell n} {σ : Spins n}, Body.row p c a copy hard q k σ → N < n := by
  let z := p.κ ^ (-8/3 : ℝ)
  have hz : 0 < z := Real.rpow_pos_of_pos p.price.1 _
  have hg : Tendsto (fun a : ℝ => a ^ (5/3 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_row_budget_bounds p c,
    hg.eventually_gt_atTop (8 * (N : ℝ) / z)] with a ha hb hg
  intro n copy hard q k σ hr
  have h₁ := (hb hr).1
  have h₂ := budget_upper (c := c) ha hard k
  have h₃ := (div_lt_iff₀ hz).1 hg
  have h₄ : (N : ℝ) < n := by
    change z * a ^ (5/3 : ℝ) / 4 ≤ rowBudget c a hard k at h₁
    rw [mul_comm] at h₃
    linarith only [h₁, h₂, h₃]
  exact_mod_cast h₄

private theorem zero_wave (n : ℕ) : x.F.wave n 0 =ᵐ[volume] 0 := by
  have h := (RowTableSpectrum.sectors x).wave_smul n 0 0
  change x.F.wave n ((0 : ℂ) • (0 : x.H.E)) =ᵐ[volume] (0 : ℂ) • x.F.wave n 0 at h
  simpa only [zero_smul] using h

private theorem scale_tendsto : Tendsto scale atTop atTop := by
  unfold scale
  exact (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop

/-- Every canonical filtered row eventually lies above each bounded
occupation cutoff, with one floor for all price filters. -/
theorem eventually_rowSpan_few_zero (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (copy : Bool) (U : Set ℝ) {v : x.H.E},
      v ∈ rowSpan x p m copy U → x.F.number.P (Iic (N : ℝ)) v = 0 := by
  filter_upwards [scale_tendsto.eventually (eventually_residual_large (c := c) p N)] with m hm
  intro copy U v hv
  let L := RowTableSpectrum.rowSubmodule p x m copy U
  let C := x.F.number.P (Iic (N : ℝ))
  have hl : L ≤ C.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ C.isClosed_ker
    apply Submodule.span_le.mpr
    rintro w ⟨n, g, hard, hz, hw⟩
    change C w = 0
    apply (RowTableSpectrum.sectors x).ext
    intro k
    change x.F.wave k (C w) =ᵐ[volume] x.F.wave k 0
    have hc := x.F.count (Iic (N : ℝ)) measurableSet_Iic k w
    by_cases hk : k = n + 3
    · subst k
      filter_upwards [hc, hw, zero_wave x (n + 3)] with q hC hW h0
      rw [hC, hW, h0]
      funext σ
      by_cases hsmall : ((n + 3 : ℕ) : ℝ) ∈ Iic (N : ℝ)
      · rw [ite_eq_left hsmall]
        have hsmallNat : n + 3 ≤ N := by exact_mod_cast (show ((n + 3 : ℕ) : ℝ) ≤ N from hsmall)
        by_contra hne
        obtain ⟨τ, _, hrow, _⟩ := MarkerRows.sectionWave_witness p hne
        exact (not_lt_of_ge (show n ≤ N by omega)) (hm hrow)
      · simp only [ite_eq_right hsmall, Pi.zero_apply]
    · filter_upwards [hc, hz k hk, zero_wave x k] with q hC hZ h0
      simpa only [hZ, h0, Pi.zero_apply, ite_self] using hC
  apply hl
  change v ∈ (RowTableSpectrum.rowSubmodule p x m copy U : Set x.H.E)
  rwa [RowTableSpectrum.rowSubmodule_coe p x m copy U]

/-- At all sufficiently large scales the body rows are orthogonal to every
physical five/six vacancy in any strip, uniformly over copies and price cuts. -/
theorem eventually_rowSpan_orthogonal_vacancy :
    ∀ᶠ m : ℕ in atTop, ∀ (copy : Bool) (U : Set ℝ) {v : x.H.E},
      v ∈ rowSpan x p m copy U → ∀ {I : Set ℝ} (V : Vacancy x I) {w : x.H.E},
        V.reads w → ⟪v, w⟫_ℂ = 0 := by
  filter_upwards [eventually_rowSpan_few_zero p x 6] with m hm
  intro copy U v hv I V w hw
  have hz : x.F.number.P (Iic (6 : ℝ)) v = 0 := hm copy U hv
  have hsmall (n : ℕ) (hn : n ≤ 6) : x.F.wave n v =ᵐ[volume] 0 := by
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    filter_upwards [x.F.count (Iic (6 : ℝ)) measurableSet_Iic n v, zero_wave x n] with k hk h0
    rw [mem_Iic, ite_eq_left hn', hz] at hk
    exact hk.symm.trans h0
  rw [← (x.F.inner v w).tsum_eq]
  have he (n : ℕ) : sectorInner (x.F.wave n v) (x.F.wave n w) = 0 := by
    by_cases hn : n ≤ 6
    · rw [QG.Boson.sectorInner_congr (hsmall n hn) EventuallyEq.rfl]
      simp [sectorInner]
    · rw [QG.Boson.sectorInner_congr EventuallyEq.rfl (hw.1 n (by omega) (by omega))]
      simp [sectorInner]
  simp only [he, tsum_zero]

end QG.Scalar.Binding.RowOccupations
