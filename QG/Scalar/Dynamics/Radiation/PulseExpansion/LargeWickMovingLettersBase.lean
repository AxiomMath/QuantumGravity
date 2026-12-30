import QG.Scalar.Dynamics.Radiation.Counting.PulseJetSamples

/-! Graph transport of consecutive moving pulse letters. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

variable {c : Constants} {H : Hilbert}

/-- Translate the incoming and outgoing frames at the two ends of a letter. -/
def pulseMovingLetter (S : Sectors H) (U : Unitary H H) (f g : Amp) : Unitary H H :=
  ((S.displacement f).trans U).trans (S.displacement g).symm

/-- At any fixed output order the letter costs an arbitrarily small power
of the dilation, at the expense of a higher input order. -/
def PulseTransport (x : Realized c) (L : ℕ → ℝ) (U : ℕ → Unitary x.H x.H) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ ξ : ℝ, 0 < ξ → ∃ k : ℕ, m ≤ k ∧
    ∀ᶠ n in atTop, ∀ {R : ℝ}, 1 ≤ R → R ≤ (L n)^(9/10 : ℝ) →
      ∀ {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B → x.F.energy.graphBound k v (B*R^k) →
        x.F.energy.graphBound m (U n v) ((L n)^ξ*B*R^m)

theorem PulseTransport.trans {x : Realized c} {L : ℕ → ℝ} {U V : ℕ → Unitary x.H x.H}
    (hL : Tendsto L atTop atTop) (hU : PulseTransport x L U) (hV : PulseTransport x L V) :
    PulseTransport x L (fun n => (U n).trans (V n)) := by
  intro m hm ξ hξ
  obtain ⟨j, hj, hV⟩ := hV m hm (ξ/2) (half_pos hξ)
  obtain ⟨k, hk, hU⟩ := hU j (hm.trans hj) (ξ/2) (half_pos hξ)
  refine ⟨k, hj.trans hk, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hU, hV] with n hn hUn hVn
  intro R hR hRange v B hB hv
  have hB₀ := (norm_nonneg v).trans hB
  have hOne : 1 ≤ (L n)^(ξ/2) := Real.one_le_rpow hn (half_pos hξ).le
  have hNorm : ‖U n v‖ ≤ (L n)^(ξ/2)*B := by
    rw [LinearIsometryEquiv.norm_map]
    exact hB.trans (le_mul_of_one_le_left hB₀ hOne)
  have h := hVn hR hRange hNorm (hUn hR hRange hB hv)
  change x.F.energy.graphBound m (V n (U n v)) _
  convert h using 1
  calc
    (L n)^ξ*B*R^m = ((L n)^(ξ/2) * (L n)^(ξ/2))*B*R^m := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]
    _ = (L n)^(ξ/2)*((L n)^(ξ/2)*B)*R^m := by ring

end QG.Scalar.Dynamics.Radiation
