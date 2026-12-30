import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftGate

/-! Fixed-count homogeneous bounds in both orientations on the
original Fock carrier. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Scattering Canonical Canonical.HardShift

open private gatedShiftBlock gatedShiftBlock_zero hardShiftGatedRaising_series
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private rareReturn_shiftPrice rareReturn_shiftPrice_nonneg rareReturn_cut_bounded_of_bounded
  rareReturn_shiftIntegral_sharp from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftGate
open private hardShiftHomogeneousGraph_of_cut from QG.Scalar.Scattering.Shifts.HardShiftReverseEnergy

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem rareReturn_shiftBlock_zero_source (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {N n : ℕ} (hn : N < 2+n) {u : x.H.E} (hu : finiteCount x N u) (v : x.H.E) :
    gatedShiftBlock hB hsmall n u v = 0 := by
  let P := LowerClock.cut x B (n+3)
  have hz : x.F.wave (2+n) (P u) =ᵐ[volume] 0 := by
    filter_upwards [LowerClock.cut_wave x B (n+3) (2+n) u, (finiteCount_iff N u).mp hu _ hn]
      with k hk hu₀
    simp only [P, hk, show x.F.wave (2+n) u k = 0 from hu₀, ite_self]
    rfl
  unfold gatedShiftBlock RadialForms.lifted
  have hz' (a : Spins n) :
      (∫ k, LowerClock.shiftPair (hardShiftData c hB hsmall) (spectator x (P u) k a)
          (spectator x (P v) k a)) = 0 := by
    rw [← integral_zero (μ := (volume : Measure (Shell n))) (G := ℂ)]
    apply integral_congr_ae
    filter_upwards [spectator_ae_zero (P u) hz a] with k hk
    rw [lowerClock_shiftPair_congr (hardShiftData c hB hsmall) hk EventuallyEq.rfl]
    rw [← zero_smul ℂ (0 : Sector 2), lowerClock_shiftPair_smul_left, zero_mul]
  change (RadialForms.coefficient 2 3 n : ℂ) * (∑ a : Spins n, ∫ k,
    LowerClock.shiftPair (hardShiftData c hB hsmall) (spectator x (P u) k a)
      (spectator x (P v) k a)) = 0
  simp only [hz', Finset.sum_const_zero, mul_zero]

private theorem rareReturn_shift_entry_sharp (c : Constants) :
    ∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {x : Realized c} {B D : ℝ} (hB : 0 < B) (hsmall : B ≤ c.mass / 2),
        0 < D → D ≤ c.mass → ∀ (u v : x.H.E),
        (finiteCount x N u ∨ finiteCount x N v) → boundedEnergy x D v →
        ‖⟪v, hardShiftGatedRaising hB hsmall u⟫_ℂ‖ ≤
          K * rareReturn_shiftPrice c D * ‖u‖ * ‖v‖ := by
  intro N
  obtain ⟨C,hC,hBound⟩ := rareReturn_shiftIntegral_sharp c
  let A (n : ℕ) := RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ)
  have hA (n : ℕ) : 0 ≤ A n := by dsimp [A, RadialForms.coefficient]; positivity
  let K := (∑ n ∈ Finset.range (N+1), A n) * C
  refine ⟨K, mul_nonneg (Finset.sum_nonneg fun n _ => hA n) hC, ?_⟩
  intro x B D hB hsmall hD hDc u v hc hv
  have hp := rareReturn_shiftPrice_nonneg c hD.le
  have hb (n : ℕ) : ‖gatedShiftBlock hB hsmall n u v‖ ≤
      A n * (C * rareReturn_shiftPrice c D * ‖u‖ * ‖v‖) := by
    let P := LowerClock.cut x B (n+3)
    have hP (w : x.H.E) : ‖P w‖ ≤ ‖w‖ := by
      unfold P
      rw [LowerClock.cut_apply_eq_gate]
      exact (lowerClock_gate_contract B _).trans
        ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic _)
    have h₀ : 0 ≤ RadialForms.coefficient 2 3 n := by unfold RadialForms.coefficient; positivity
    have hh : boundedEnergy x D (P v) := rareReturn_cut_bounded_of_bounded (n+3) hv
    unfold gatedShiftBlock RadialForms.lifted
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
    calc
      _ ≤ RadialForms.coefficient 2 3 n * ∑ a : Spins n, ‖∫ k,
          LowerClock.shiftPair (hardShiftData c hB hsmall) (spectator x (P u) k a)
            (spectator x (P v) k a)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) h₀
      _ ≤ RadialForms.coefficient 2 3 n *
          ∑ _a : Spins n, C * rareReturn_shiftPrice c D * ‖u‖ * ‖v‖ := by
        apply mul_le_mul_of_nonneg_left _ h₀
        apply Finset.sum_le_sum
        intro a _
        refine (hBound hB hsmall hD hDc n (P u) (P v) a hh).trans ?_
        gcongr
        · exact hP u
        · exact hP v
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [A]; ring
  rw [hardShiftGatedRaising_series, tsum_eq_sum (s := Finset.range (N+1))]
  · calc
      _ ≤ ∑ n ∈ Finset.range (N+1), ‖gatedShiftBlock hB hsmall n u v‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range (N+1), A n * (C * rareReturn_shiftPrice c D * ‖u‖ * ‖v‖) :=
        Finset.sum_le_sum (fun n _ => hb n)
      _ = _ := by rw [← Finset.sum_mul]; dsimp [K]; ring
  · intro n hn
    have hN : N+1 ≤ n := by simpa using hn
    rcases hc with hu | hv
    · exact rareReturn_shiftBlock_zero_source hB hsmall (by omega) hu v
    · exact gatedShiftBlock_zero hB hsmall (by omega) u hv

private theorem rareReturn_norm_le_of_inner {w : x.H.E} {C : ℝ} (hC : 0 ≤ C)
    (h : ‖⟪w,w⟫_ℂ‖ ≤ C * ‖w‖) : ‖w‖ ≤ C := by
  by_cases hz : w = 0
  · simpa [hz] using hC
  · rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

/-- At each fixed count, the exact raising block and its Hilbert adjoint
have a sharp low-energy Hilbert price and a homogeneous graph bound.
Both use the same lab free-energy law as the physical gate. -/
theorem rareReturn_hardShift_gated_homogeneous (c : Constants) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : Realized c} {B D q : ℝ}
      (hB : 0 < B) (hsmall : B ≤ c.mass / 2),
      0 < D → 2*D ≤ c.mass → 0 ≤ q →
      ∀ {u : x.H.E}, boundedEnergy x D u → finiteCount x N u →
      let R := hardShiftGatedRaising (x := x) hB hsmall
      (‖R u‖ ≤ C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖ ∧
       ‖R.adjoint u‖ ≤ C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖) ∧
      ∃ zr zl,
        Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R u) zr ∧
        Graph (x.F.energy.mult (radialFockEnergySymbol 0 q)) (R.adjoint u) zl ∧
        ‖zr‖ ≤ (2*D)^q * (C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖) ∧
        ‖zl‖ ≤ (2*D)^q * (C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖) := by
  obtain ⟨K,hK,hBound⟩ := rareReturn_shift_entry_sharp c N
  let C := K * (1 + Real.log 2)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC : 0 ≤ C := mul_nonneg hK (by positivity)
  refine ⟨C,hC,?_⟩
  intro x B D q hB hsmall hD hDc hq u he hn R
  obtain ⟨hr,hl⟩ := rareReturn_hardShift_gated_boundedEnergy hB hsmall he
  have hPriceR : rareReturn_shiftPrice c (2*D) ≤
      (1 + Real.log 2) * D * (1 + |Real.log (D/c.mass)|) := by
    have hlog : |Real.log (2 * D / c.mass)| ≤ Real.log 2 + |Real.log (D/c.mass)| := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (div_ne_zero hD.ne' (planck_pos c).ne')]
      exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg h2])
    unfold rareReturn_shiftPrice
    rw [show 2*D/2 = D by ring]
    have hE := mul_le_mul_of_nonneg_left (add_le_add_right hlog 1) hD.le
    refine hE.trans ?_
    calc
      _ = D * (1 + Real.log 2 + |Real.log (D / c.mass)|) := by ring
      _ ≤ _ := by
        nlinarith only [mul_nonneg (mul_nonneg hD.le h2) (abs_nonneg (Real.log (D/c.mass)))]
  have hPriceL : rareReturn_shiftPrice c D ≤
      (1 + Real.log 2) * D * (1 + |Real.log (D/c.mass)|) := by
    unfold rareReturn_shiftPrice
    have h : D/2 ≤ (1 + Real.log 2) * D := by nlinarith [mul_nonneg hD.le h2]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  let M := C * D * (1 + |Real.log (D/c.mass)|) * ‖u‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hR : ‖R u‖ ≤ M := by
    apply rareReturn_norm_le_of_inner hM
    refine (hBound hB hsmall (by positivity) hDc u (R u) (Or.inl hn) hr).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hPriceR hK).trans_eq (by dsimp [C]; ring))
        (norm_nonneg _)) (norm_nonneg _)
  have hL : ‖R.adjoint u‖ ≤ M := by
    apply rareReturn_norm_le_of_inner hM
    rw [R.adjoint_inner_right, ← inner_conj_symm (R (R.adjoint u)) u, RCLike.norm_conj]
    refine (hBound hB hsmall hD (by linarith) (R.adjoint u) u (Or.inr hn) he).trans ?_
    calc
      _ = K * rareReturn_shiftPrice c D * ‖u‖ * ‖R.adjoint u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hPriceL hK).trans_eq (by dsimp [C]; ring))
          (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨zr,hzr,hr'⟩ := hardShiftHomogeneousGraph_of_cut (by positivity) hq hr
  obtain ⟨zl,hzl,hl'⟩ := hardShiftHomogeneousGraph_of_cut (by positivity) hq hl
  have hp : 0 ≤ (2*D)^q := Real.rpow_nonneg (by positivity) _
  exact ⟨⟨hR,hL⟩,zr,zl,hzr,hzl,hr'.trans (mul_le_mul_of_nonneg_left hR hp),
    hl'.trans (mul_le_mul_of_nonneg_left hL hp)⟩

/-- Vectors through count two contribute only the zero-spectator
raising entry, with the exact count and energy cut on both slots. -/
theorem rareReturn_hardShift_countTwo_raising_entry (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {u : x.H.E} (hu : finiteCount x 2 u) (v : x.H.E) :
    ⟪v, hardShiftGatedRaising hB hsmall u⟫_ℂ =
      RadialForms.lifted x (LowerClock.shiftPair (hardShiftData c hB hsmall)) 0
        (LowerClock.cut x B 3 u) (LowerClock.cut x B 3 v) := by
  rw [hardShiftGatedRaising_series, tsum_eq_single 0]
  · rfl
  · intro n hn
    exact rareReturn_shiftBlock_zero_source hB hsmall (by omega) hu v

/-- On a vector supported through count two the lowering half vanishes. -/
theorem rareReturn_hardShift_countTwo_adjoint_zero (hB : 0 < B) (hsmall : B ≤ c.mass / 2)
    {u : x.H.E} (hu : finiteCount x 2 u) :
    (hardShiftGatedRaising hB hsmall).adjoint u = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_zero_right, adjoint_inner_right,
    ← inner_conj_symm (hardShiftGatedRaising hB hsmall v) u,
    hardShiftGatedRaising_entry hB hsmall v u hu]
  simp [LowerClock.raising]

end QG.Scalar.Fields
