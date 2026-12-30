import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence

/-! Transport of admissible broad inputs, cofinal reindexing and scalar phases. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false

theorem BroadInputs.transport {c : Constants} {x : Realized c} {L R D : ℕ → ℝ}
    {v : ℕ → x.H.E} {V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (h : BroadInputs x L R D v)
    (hV : BroadTransport x L V) {ξ : ℝ} (hξ : 0 < ξ) :
    BroadInputs x L R (fun n => L n ^ ξ * D n) (fun n => V n (v n)) := by
  have hIncident : ∀ᶠ n in atTop,
      1 ≤ R n ∧ R n ≤ (L n) ^ (41/100 : ℝ) ∧ ‖V n (v n)‖ ≤ L n ^ ξ * D n := by
    filter_upwards [h.1, hL.eventually_ge_atTop 1] with n ⟨hR, hRange, hD⟩ hn
    refine ⟨hR, hRange, ?_⟩
    rw [LinearIsometryEquiv.norm_map]
    exact hD.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hD)
      (Real.one_le_rpow hn hξ.le))
  refine ⟨hIncident, ?_⟩
  intro m
  cases m with
  | zero =>
    filter_upwards [hIncident] with n hn
    refine ⟨V n (v n), ?_, ?_⟩
    · simpa only [Nat.cast_zero] using
        (powerZero x.F.energy (V n (v n)) (V n (v n))).mpr rfl
    · simpa only [pow_zero, mul_one] using
        hn.2.2.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hn.2.2)
          (by norm_num : (1 : ℝ) ≤ 2))
  | succ m =>
    obtain ⟨k, _, hGraph⟩ := hV (m + 1) (Nat.succ_pos m) ξ hξ
    filter_upwards [h.1, h.2 k, hGraph] with n ⟨hR, hRange, hD⟩ hk hGraph
    have hD₂ : ‖v n‖ ≤ 2 * D n :=
      hD.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hD) (by norm_num))
    simpa only [mul_left_comm (L n ^ ξ) 2] using hGraph hR hRange hD₂ hk

theorem BroadTransport.comp {c : Constants} {x : Realized c} {L : ℕ → ℝ}
    {V : ℕ → Unitary x.H x.H} (hV : BroadTransport x L V) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : BroadTransport x (L ∘ φ) (V ∘ φ) := by
  intro m hm ξ hξ
  obtain ⟨k, hk, hGraph⟩ := hV m hm ξ hξ
  exact ⟨k, hk, hφ.eventually hGraph⟩

theorem broad_transport_congr {c : Constants} {x : Realized c} {L : ℕ → ℝ}
    {U V : ℕ → Unitary x.H x.H} {θ : ℕ → ℝ} (hV : BroadTransport x L V)
    (h : ∀ᶠ n in atTop, ∀ v, U n v = cis (θ n) • V n v) :
    BroadTransport x L U := by
  intro m hm ξ hξ
  obtain ⟨k, hk, hGraph⟩ := hV m hm ξ hξ
  refine ⟨k, hk, ?_⟩
  filter_upwards [h, hGraph] with n hPhase hGraph
  intro R hR hRange v D hD hv
  obtain ⟨z, hz, hNorm⟩ := hGraph hR hRange hD hv
  rw [hPhase v]
  refine ⟨cis (θ n) • z, ?_, ?_⟩
  · exact graphMem.mpr ((x.F.energy.power m).graph.smul_mem _ (graphMem.mp hz))
  · rw [norm_smul, show ‖cis (θ n)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
    exact hNorm

end QG.Scalar.Dynamics.Radiation
