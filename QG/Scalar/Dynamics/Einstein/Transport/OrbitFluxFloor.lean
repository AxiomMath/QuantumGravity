import QG.Scalar.Dynamics.Einstein.Transport.OrbitConeLimit

/-! A positive free cone gap above a uniform amplitude floor. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson

set_option autoImplicit false

/-- A totally bounded amplitude family with a positive norm floor stays away from the cone
boundary. -/
theorem orbit_flux_floor {y : ℕ → Amp} (hy : ∀ n, Amplitude (y n))
    (hCompact : TotallyBounded (Set.range fun n => ampLp (y n)))
    (hFloor : ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε ≤ normAmp (y n)) :
    ∃ η > (0 : ℝ), ∀ᶠ n in atTop, η ≤ xNorm 0 (y n)^2 - ‖flux (y n)‖ := by
  obtain ⟨ε, hε, hNorm⟩ := hFloor
  by_contra hNot
  let L (n : ℕ) := (n : ℝ) + 1
  have hLPos (n : ℕ) : 0 < L n := by dsimp only [L]; positivity
  have hL : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let gap (n : ℕ) := xNorm 0 (y n)^2 - ‖flux (y n)‖
  have hBad (n : ℕ) : ∃ j, n ≤ j ∧ gap j < L n ^ (-(5/100) : ℝ) := by
    have hFreq : ∃ᶠ j in atTop, gap j < L n ^ (-(5/100) : ℝ) := by
      have hNotEv : ¬ ∀ᶠ j in atTop, L n ^ (-(5/100) : ℝ) ≤ gap j := by
        intro hEv
        exact hNot ⟨_, Real.rpow_pos_of_pos (hLPos n) _, hEv⟩
      exact (not_eventually.mp hNotEv).mono fun _ hj => lt_of_not_ge hj
    exact frequently_atTop.mp hFreq n
  choose φ hIndex hGap using hBad
  have hTop : Tendsto φ atTop atTop := tendsto_atTop_mono hIndex tendsto_id
  have hSubCompact : TotallyBounded (Set.range fun n => ampLp ((y ∘ φ) n)) := by
    apply hCompact.subset
    rintro _ ⟨n, rfl⟩
    exact Set.mem_range_self (φ n)
  have hScaled : ∀ᶠ n in atTop,
      L n * xNorm 0 ((y ∘ φ) n)^2 - ‖L n • flux ((y ∘ φ) n)‖ ≤ L n ^ (95/100 : ℝ) := by
    apply Filter.Eventually.of_forall
    intro n
    rw [norm_smul, Real.norm_of_nonneg (hLPos n).le, ← mul_sub]
    calc
      L n * gap (φ n) ≤ L n * L n ^ (-(5/100) : ℝ) :=
        mul_le_mul_of_nonneg_left (hGap n).le (hLPos n).le
      _ = L n ^ (1 : ℝ) * L n ^ (-(5/100) : ℝ) := by rw [Real.rpow_one]
      _ = L n ^ (95/100 : ℝ) := by rw [← Real.rpow_add (hLPos n)]; norm_num
  have hZero := orbit_cone_limit hL (fun n => hy (φ n)) hSubCompact hScaled
  obtain ⟨n, hAbove, hBelow⟩ := ((hTop.eventually hNorm).and (hZero.eventually_lt_const hε)).exists
  exact (not_lt_of_ge hAbove) hBelow

end QG.Scalar.Dynamics.Einstein
