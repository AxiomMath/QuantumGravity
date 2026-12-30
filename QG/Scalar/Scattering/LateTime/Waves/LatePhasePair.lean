import QG.Scalar.Scattering.LateTime.Waves.LatePhaseRow
import QG.Scalar.Scattering.LateTime.Waves.LateSplitModulus
import QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear

/-! A pairing of finite phase rows when one arm is a late split. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel

open private sector_memLp_sum sectorInner_sum_left sectorInner_sum_right
  from QG.Scalar.Scattering.Radial.RadialShiftMotionSumLinear

private theorem latePhasePair_continuous {n : ℕ} {L : ℝ} {f : Shell n → ℂ}
    (hL : 0 ≤ L) (h : ∀ k l, ‖f k - f l‖ ≤ L*‖k-l‖) :
    Continuous f := by
  have hLip : LipschitzWith ⟨L, hL⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact h x y
  exact hLip.continuous

private theorem latePhasePair_mem {n : ℕ} {split : Bool} (c : Constants) (t : ℝ)
    (p : LatePhaseIndex n split) (w : Sector n) (a : Spins n)
    (hc : Continuous (fun k => w k a)) (hzero : ∀ k, 1 < ‖k‖ → w k a = 0) :
    MemLp (fun k => latePhaseTerm c t p w k a) 2 volume := by
  have hPhase : Continuous (fun k : Shell n => cis (t * splitGap c p.val k)) := by
    unfold cis
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul (splitGap_continuous c p.val))))
  refine (hPhase.mul hc).memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : Shell n) 1) fun k hk => ?_)
  have hk' : 1 < ‖k‖ := lt_of_not_ge fun h => hk (mem_closedBall_zero_iff.mpr h)
  change cis (t * splitGap c p.val k) * w k a = 0
  simp only [hzero k hk', mul_zero]

/-- A late date on a split arm gives an `η` gain for the Lebesgue shell
pairing of two finite phase rows, with a constant depending only on arity. -/
theorem late_phase_pair (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {c : Constants} {i j : Bool} {t s T η D L : ℝ} {u v : Sector n},
      t ≤ 0 → 0 ≤ s → 0 < T → η ∈ Ioc (0 : ℝ) 1 → 1 ≤ T*η^6 →
      0 ≤ D → 0 ≤ L → L*(1/(T*η^5)) ≤ D*η →
      ((i = true ∧ T ≤ -t) ∨ (j = true ∧ T ≤ s)) →
      LatePhaseRow c i t D L u → LatePhaseRow c j s D L v →
      ‖sectorInner v u‖ ≤ C*D^2*η := by
  classical
  obtain ⟨A, hA, hPair⟩ := late_split_modulus n
  let N := (Fintype.card (SignedPhasePartition n) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hCard (b : Bool) : (Fintype.card (LatePhaseIndex n b) : ℝ) ≤ N := by
    change (Fintype.card (LatePhaseIndex n b) : ℝ) ≤ (Fintype.card (SignedPhasePartition n) : ℝ)
    exact Nat.cast_le.mpr (Fintype.card_subtype_le
      (fun p : SignedPhasePartition n => IsSignedPhasePartition p ∧ (b = true → IsSplitPartition p)))
  refine ⟨A*N^2, mul_nonneg hA (sq_nonneg N), ?_⟩
  intro c i j t s T η D L u v ht hs hT hη hScale hD hL hCost hDate hu hv
  obtain ⟨f, hf, hu⟩ := hu
  obtain ⟨g, hg, hv⟩ := hv
  have hfCont (p : LatePhaseIndex n i) (a : Spins n) : Continuous (fun k => f p k a) :=
    latePhasePair_continuous hL (hf p a).2.2
  have hgCont (q : LatePhaseIndex n j) (a : Spins n) : Continuous (fun k => g q k a) :=
    latePhasePair_continuous hL (hg q a).2.2
  let U (p : LatePhaseIndex n i) := latePhaseTerm c t p (f p)
  let V (q : LatePhaseIndex n j) := latePhaseTerm c s q (g q)
  have hUMem (p : LatePhaseIndex n i) (a : Spins n) : MemLp (fun k => U p k a) 2 volume :=
    latePhasePair_mem c t p (f p) a (hfCont p a) (hf p a).2.1
  have hVMem (q : LatePhaseIndex n j) (a : Spins n) : MemLp (fun k => V q k a) 2 volume :=
    latePhasePair_mem c s q (g q) a (hgCont q a) (hg q a).2.1
  have hMod {w : Shell n → ℂ} (h : ∀ k l, ‖w k - w l‖ ≤ L*‖k-l‖)
      (r : ℝ) (hr : r ∈ Icc 1 (1 + 1/(T*η^5))) (k : Shell n) (hk : ‖k‖ ≤ 1) :
      ‖w (r • k) - w k‖ ≤ D*η := by
    have hr₀ : 0 ≤ r-1 := sub_nonneg.mpr hr.1
    calc
      _ ≤ L*‖r • k-k‖ := h (r • k) k
      _ = L*((r-1)*‖k‖) := by
        rw [show r • k-k = (r-1) • k by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg hr₀]
      _ ≤ L*(r-1) := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr₀ hk) hL
      _ ≤ L*(1/(T*η^5)) := mul_le_mul_of_nonneg_left (by linarith only [hr.2]) hL
      _ ≤ _ := hCost
  have hTerm (q : LatePhaseIndex n j) (p : LatePhaseIndex n i) :
      ‖sectorInner (V q) (U p)‖ ≤ A*D^2*η := by
    have hSplit : (IsSplitPartition p.val ∧ T ≤ -t) ∨ (IsSplitPartition q.val ∧ T ≤ s) :=
      hDate.imp (fun h => ⟨p.property.2 h.1, h.2⟩) (fun h => ⟨q.property.2 h.1, h.2⟩)
    apply hPair c p.val q.val p.property.1 q.property.1 t s T η D ht hs hT hη hScale hD
      hSplit (f p) (g q)
    intro w hw a
    rcases mem_insert_iff.mp hw with rfl | hw
    · exact ⟨(hfCont p a).measurable, (hf p a).1, (hf p a).2.1, hMod (hf p a).2.2⟩
    · obtain rfl := mem_singleton_iff.mp hw
      exact ⟨(hgCont q a).measurable, (hg q a).1, (hg q a).2.1, hMod (hg q a).2.2⟩
  have hSum : sectorInner v u = ∑ q, ∑ p, sectorInner (V q) (U p) := by
    rw [Boson.sectorInner_congr hv hu, sectorInner_sum_left V _ hVMem (sector_memLp_sum U hUMem)]
    exact Finset.sum_congr rfl fun q _ => sectorInner_sum_right (V q) U (hVMem q) hUMem
  rw [hSum]
  calc
    _ ≤ ∑ _q : LatePhaseIndex n j, ∑ _p : LatePhaseIndex n i, A*D^2*η :=
      norm_sum_le_of_le _ fun q _ => norm_sum_le_of_le _ fun p _ => hTerm q p
    _ = (Fintype.card (LatePhaseIndex n j) : ℝ) * Fintype.card (LatePhaseIndex n i) *
        (A*D^2*η) := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ N*N*(A*D^2*η) := mul_le_mul_of_nonneg_right
      (mul_le_mul (hCard j) (hCard i) (Nat.cast_nonneg _) hN)
      (mul_nonneg (mul_nonneg hA (sq_nonneg D)) hη.1.le)
    _ = _ := by ring

end QG.Scalar.Scattering
