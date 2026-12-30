import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadClock
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftChargeTransport

/-! Uniform broad time insertion from the sequential action on admissible columns. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

def BroadTimeSteps (f : Factors x) (S : Sectors x.H) (L b : ℕ → ℝ)
    (y g : ℕ → Amp) (a : ℕ → ℝ) : Prop :=
  ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ R D : ℕ → ℝ, ∀ v : ℕ → x.H.E,
    BroadInputs x (L ∘ φ) R D v → ∀ m : ℕ, ∀ᶠ n in atTop, m = 0 ∨ R n = 1 →
      ClockRawTimeComparison f S (L (φ n)) (b (φ n)) (y (φ n)) (g (φ n)) (a (φ n))
        (v n) m ((L (φ n))^(-31/32:ℝ)*R n*D n)

theorem BroadTimeSteps.prices {f : Factors x} {S : Sectors x.H} {L b : ℕ → ℝ}
    {y g : ℕ → Amp} {a : ℕ → ℝ} (hF : x.F = S.fock c.hbar) (hL : Tendsto L atTop atTop)
    (h : BroadTimeSteps f S L b y g a) :
    (∃ k : ℕ, ∀ᶠ n in atTop, BroadTimeBand f S (L n) (b n) (y n) (g n) (a n) k) ∧
      ∀ m : ℕ, ∃ k : ℕ, ∀ᶠ n in atTop, BroadTimeGraph f S (L n) (b n) (y n) (g n) (a n) m k := by
  have hUniform (m : ℕ) := broad_diagonal x L
    (fun n R D v => m = 0 ∨ R = 1 →
      ClockRawTimeComparison f S (L n) (b n) (y n) (g n) (a n) v m ((L n)^(-31/32:ℝ)*R*D))
    (fun φ hφ R D v hv => h φ hφ R D v hv m) 0
  constructor
  · obtain ⟨k, _, hk⟩ := hUniform 0
    refine ⟨k, ?_⟩
    filter_upwards [hk, hL.eventually_ge_atTop 1] with n hn hLn
    intro R hR hRange v D hD hTop
    rw [← hF] at hTop
    have hRaw := hn hR hRange hD hTop (Or.inl rfl)
    have hPrice : (L n)^(-31/32:ℝ)*R*D ≤ R*D := calc
      _ = (L n)^(-31/32:ℝ)*(R*D) := by ring
      _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (zero_le_one.trans hR) ((norm_nonneg _).trans hD))
        (Real.rpow_le_one_of_one_le_of_nonpos hLn (by norm_num))
    exact softCharge_raw_mono hPrice hRaw
  · intro m
    obtain ⟨k, _, hk⟩ := hUniform m
    refine ⟨k, ?_⟩
    filter_upwards [hk, hL.eventually_ge_atTop 1] with n hn hLn
    intro v D hTop
    rw [← hF] at hTop
    obtain ⟨z, hz, hzN⟩ := hTop
    obtain ⟨w, hw, hwN⟩ := powerMono (freeOrbit x.F c.quantum).positive (Nat.cast_nonneg k) hz
    have hvw := (powerZero x.F.energy v w).mp hw
    have hD : ‖v‖ ≤ D := hvw.symm ▸ hwN.trans hzN
    have hTop₁ : x.F.energy.graphBound k v (D*(1:ℝ)^k) :=
      ⟨z, hz, by simpa only [one_pow, mul_one] using hzN⟩
    have hRange : (1:ℝ) ≤ (L n)^(41/100:ℝ) := Real.one_le_rpow hLn (by norm_num)
    have hRaw := hn le_rfl hRange hD hTop₁ (Or.inr rfl)
    have hPrice : (L n)^(-31/32:ℝ)*(1:ℝ)*D ≤ (L n)^(-1+1/16:ℝ)*D := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hLn (by norm_num))
        ((norm_nonneg _).trans hD)
    exact softCharge_raw_mono hPrice hRaw

end QG.Scalar.Dynamics.Radiation
