import QG.Scalar.Scattering.DatedPackets.DatedGapEntries

/-! The signed gap generator has a bounded representative realizing
all fixed-count upward and downward spectator blocks on one low interval. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {i : Fin 2} {U : ℕ → Op x.H} {G : Spectrum x.H}

open private power_leg_fixed model_entries from QG.Scalar.Scattering.DatedPackets.DatedGapEntries

/-- The radius is chosen once for all spectators up to M. Within the
smaller energy interval the compression agrees with the generator. -/
theorem datedGap_model (p : Packets x) (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : w.DatedWindow C (ramp c) (profile c) S U)
    (hLimit : w.DatedLimit x S i U G)
    (hG : DatedColourStep x S G) (M : ℕ) :
    ∃ E > (0 : ℝ), ∃ B : Op x.H, DatedGapModel x S G M E B := by
  let N := 2+M
  let K := (N : ℝ)
  have hK : 0 < K := by unfold K N; positivity
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  have hall := (eventually_all_finset (Finset.range (M+1))).mpr fun m _ =>
    datedGap_physical h hF hU hLimit m
  have hcomp := (tendsto_id.atTop_div_const hK).eventually (hG.compression hF N hhalf)
  obtain ⟨L,hl,⟨A,_,hA⟩,hL⟩ := (hall.and (hcomp.and (eventually_gt_atTop (0 : ℝ)))).exists
  let R := 1/L
  let P := datedFlightLegCut S R
  let B := P ∘L A ∘L P
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨hadj,hid,_,_,hfixed,henergy⟩ := datedFlight_leg_cut p S hF hR.le
  have hE (v : x.H.E) (hv : v ∈ orderedLow S N) (hP : P v = v) :
      boundedEnergy x (c.hbar * (1/(L/K))) v := by
    rw [one_div_div, show c.hbar * (K/L) = K * (c.hbar * R) by unfold R; ring]
    exact henergy N v hv hP
  have hB (u v : x.H.E) (hu : P u = u) (hv : P v = v) :
      ⟪u,B v⟫_ℂ = ⟪u,A v⟫_ℂ := by
    change ⟪u,P (A (P v))⟫_ℂ = _
    rw [hv, ← P.adjoint_inner_left, show P.adjoint = P from hadj, hu]
  have hcomm (v) : P (B v) = B (P v) := by
    change P (P (A (P v))) = P (A (P (P v)))
    rw [show ∀ u, P (P u) = P u from hid, show ∀ u, P (P u) = P u from hid]
  have hpower {f : Amp} (hf : Amplitude f) (hSupp : ∀ k, R < ‖k‖ → f k = 0)
      {n : ℕ} (hn : n ≤ N) :
      datedColourApply G (datedGapPower S n f) = A (datedGapPower S n f) := by
    have hn' : datedGapPower S n f ∈ orderedLow S N := by
      apply orderedLow_of_count S hn
      rw [datedGapPower, orderedCount_count, ite_eq_left rfl]
    exact datedColourApply_eq (hA _ hn' (hE _ hn' (power_leg_fixed hf hSupp n)))
  have hblocks (m : ℕ) (hm : m ≤ M) (v : x.H.E) (hv : P v = v) :
      (orderedCount S (1+m) v = v →
        orderedCount S (2+m) (B v) = datedGapBlock S m B v) ∧
      (orderedCount S (2+m) v = v →
        orderedCount S (1+m) (B v) = (datedGapBlock S m B).adjoint v) := by
    have hlift : DatedGapLiftOnBall S m R B B := by
      intro f g hf hg h₁ h₂
      rw [hB _ _ (power_leg_fixed hf h₁ _) (power_leg_fixed hg h₂ _),
        hB _ _ (power_leg_fixed hf h₁ _) (power_leg_fixed hg h₂ _)]
      have hmat := hl m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) f g hf hg h₁ h₂
      rwa [hpower hg h₂ (show 1+m ≤ N by unfold N; omega),
        hpower hg h₂ (show 1 ≤ N by unfold N; omega)] at hmat
    refine model_entries p hF hR.le m B hlift hcomm ?_ v hv
    intro a b ha hb hn hn'
    have ha' := orderedLow_of_count S (show 2+m ≤ N by unfold N; omega) hn
    have hb' := orderedLow_of_count S (show 1+m ≤ N by unfold N; omega) hn'
    rw [hB a b ha hb, ← inner_conj_symm (B a) b, hB b a hb ha, inner_conj_symm]
    exact DatedColourStep.compression_symmetric hA ha' (hE a ha' ha) hb' (hE b hb' hb)
  have hsmall : Tendsto (fun D : ℝ => D ^ (-1+(1/2 : ℝ))) atTop (𝓝 0) := by
    rw [show (-1+(1/2 : ℝ)) = -(1/2 : ℝ) by norm_num]
    exact tendsto_rpow_neg_atTop hhalf
  obtain ⟨D,hstep,hD,hsize⟩ := ((hG N _ hhalf).and ((eventually_ge_atTop L).and
    (hsmall.eventually (ge_mem_nhds hR)))).exists
  have hD' := hL.trans_le hD
  have hfix (v) (hv : boundedEnergy x (c.hbar * (1/D)) v) : P v = v :=
    hfixed v (boundedEnergy_mono
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hL hD) c.quantum.le) hv)
  refine ⟨c.hbar * (1/D), by positivity [c.quantum], B, ?_, ?_, ?_⟩
  · intro v hn hv
    have hp := hfix v hv
    have he := hA v hn (hE v hn hp)
    have hOut : P (A v) = A v := by
      rw [← datedColourApply_eq he]
      exact hfixed _ (boundedEnergy_mono
        (mul_le_mul_of_nonneg_left hsize c.quantum.le) (hstep v hn hv).2.2.1)
    change Graph G.operator v (P (A (P v)))
    rwa [hp, hOut]
  · intro m hm v hv
    exact (hblocks m hm v (hfix v hv)).1
  · intro m hm v hv
    exact (hblocks m hm v (hfix v hv)).2

end QG.Scalar.Scattering
