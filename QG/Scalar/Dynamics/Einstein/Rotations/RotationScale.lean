import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! A common vanishing strength for all fixed weighted opening bounds. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Radiation

set_option autoImplicit false

/-- A full sequence of vanishing weighted amplitudes admits a single
positive strength tending to zero. Each fixed weight is eventually bounded
by that strength. -/
theorem rotation_scale_of_vanishing {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hx : ∀ n, Amplitude (x n))
    (hw : ∀ n m, Amplitude (weightAmp (labelWeight m) (x n)))
    (h : ∀ m, Tendsto (fun n => normAmp (weightAmp (labelWeight m) (x n))) atTop (𝓝 0))
    (hI : OpeningIntervals c L x) : ∃ b : ℕ → ℝ, SmallSignal L b ∧ BroadEntry c L b x := by
  classical
  let ε (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  let ready (n k : ℕ) :=
    ∀ m : Fin (k + 1), normAmp (weightAmp (labelWeight m) (x n)) ≤ ε k
  have hReady (k : ℕ) : ∀ᶠ n in atTop, ready n k :=
    eventually_all.mpr fun m => (h m).eventually_le_const (hε k)
  let k (n : ℕ) := Nat.findGreatest (ready n) n
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m, hReady m] with n hn hm
    exact Nat.le_findGreatest hn hm
  have hSelected : ∀ᶠ n in atTop, ready n (k n) :=
    (hReady 0).mono fun n hn => Nat.findGreatest_spec (Nat.zero_le n) hn
  let b (n : ℕ) := ε (k n)
  have hb (n : ℕ) : 0 < b n := hε (k n)
  have hbLim : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  refine ⟨b, ⟨hL, tendsto_nhdsWithin_iff.mpr ⟨hbLim, .of_forall fun n => (hb n).ne'⟩⟩,
    ⟨⟨hx, hw, ?_⟩, hI⟩⟩
  intro m
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [hSelected, hk.eventually_ge_atTop m] with n hSelected hn
  simpa only [one_mul, abs_of_pos (hb n)] using hSelected ⟨m, Nat.lt_succ_of_le hn⟩

end QG.Scalar.Dynamics.Einstein
