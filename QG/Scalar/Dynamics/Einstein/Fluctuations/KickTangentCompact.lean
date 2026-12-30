import QG.Scalar.Dynamics.Einstein.Fluctuations.KickTangentDifference

/-! Total boundedness of sheared labels through approximating sequences. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Total boundedness of arbitrarily close approximating ranges gives a
finite net for the sequence, with its finitely many early terms added. -/
theorem totallyBounded_range_of_eventual_approx {E : Type*} [PseudoMetricSpace E] (u : ℕ → E)
    (h : ∀ ε > (0 : ℝ), ∃ v : ℕ → E, TotallyBounded (range v) ∧
      ∀ᶠ n in atTop, dist (u n) (v n) ≤ ε) : TotallyBounded (range u) := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨v,hv,hClose⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨S,hS,hCover⟩ := Metric.totallyBounded_iff.mp hv (ε / 2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hClose
  refine ⟨u '' Iio N ∪ S, ((finite_Iio N).image u).union hS, ?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases hn : N ≤ n
  · obtain ⟨a,ha,hNear⟩ := mem_iUnion₂.mp (hCover (mem_range_self n))
    refine mem_iUnion₂.mpr ⟨a,Or.inr ha,Metric.mem_ball.mpr ?_⟩
    exact (dist_triangle _ (v n) _).trans_lt
      ((add_lt_add_of_le_of_lt (hN n hn) (Metric.mem_ball.mp hNear)).trans_eq (add_halves ε))
  · refine mem_iUnion₂.mpr ⟨u n,Or.inl ⟨n,lt_of_not_ge hn,rfl⟩,?_⟩
    exact Metric.mem_ball_self hε

/-- Bounded physical centres and directions admit total boundedness of
the sheared direction whenever close approximants have that property. -/
theorem kick_tangent_compact {c : Constants} (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    {y v : ℕ → Amp} (hy : FittedCentre c L y) (hv : ∀ n, Amplitude (v n))
    (hyBound : ∃ M : ℝ, ∀ᶠ n in atTop, xNorm 2 (y n) ≤ M)
    (hvBound : ∃ N : ℝ, ∀ᶠ n in atTop, normAmp (v n) ≤ N)
    (hApprox : ∀ ε > (0 : ℝ), ∃ y' v' : ℕ → Amp,
      (∀ n, X 2 (y' n)) ∧ (∀ n, Amplitude (toAmp c (y' n))) ∧ (∀ n, Amplitude (v' n)) ∧
      (∀ᶠ n in atTop, xNorm 2 (y n - y' n) ≤ ε ∧ normAmp (v n - v' n) ≤ ε) ∧
      TotallyBounded (range fun n => ampLp ((kickTangent A (hl n) (toAmp c (y' n))).direct (v' n)))) :
    TotallyBounded (range fun n => ampLp ((kickTangent A (hl n) (toAmp c (y n))).direct (v n))) := by
  obtain ⟨M,hM⟩ := hyBound
  obtain ⟨N,hN⟩ := hvBound
  obtain ⟨_,hM₀⟩ := hM.exists
  obtain ⟨_,hN₀⟩ := hN.exists
  have hMNonneg : 0 ≤ M := (Real.sqrt_nonneg _).trans hM₀
  have hNNonneg : 0 ≤ N := (Real.sqrt_nonneg _).trans hN₀
  obtain ⟨C,hC,hBound⟩ := kick_tangent_bound A
  obtain ⟨D,hD,hDiff⟩ := kick_tangent_difference A
  let K := 1 + C * M
  let E := K + D * (N + 1)
  have hKNonneg : 0 ≤ K := by dsimp only [K]; positivity
  have hEPos : 0 < E + 1 := by dsimp only [E]; positivity
  apply totallyBounded_range_of_eventual_approx
  intro ε hε
  let δ := min 1 (ε / (E + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hEPos)
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hBudget : E * δ ≤ ε := calc
    _ ≤ (E + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
    _ ≤ (E + 1) * (ε / (E + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hEPos.le
    _ = ε := by rw [mul_comm (E + 1), div_mul_cancel₀ _ hEPos.ne']
  obtain ⟨y',v',hyX,hyAmp,hv',hClose,hCompact⟩ := hApprox δ hδ
  refine ⟨_,hCompact,?_⟩
  filter_upwards [hM,hN,hClose] with n hMY hNV ⟨hYClose,hVClose⟩
  let Y := kickTangent A (hl n) (toAmp c (y n))
  let Z := kickTangent A (hl n) (toAmp c (y' n))
  have hYv : Amplitude (Y.direct (v n)) := mapValid Y.continuous.1 (hv n)
  have hYv' : Amplitude (Y.direct (v' n)) := mapValid Y.continuous.1 (hv' n)
  have hZv' : Amplitude (Z.direct (v' n)) := mapValid Z.continuous.1 (hv' n)
  have hNormRev : normAmp (v' n - v n) = normAmp (v n - v' n) := by
    rw [← ampLp_norm (amplitude_sub (hv' n) (hv n)), ← ampLp_norm (amplitude_sub (hv n) (hv' n)),
      ampLp_sub (hv' n) (hv n), ampLp_sub (hv n) (hv' n), norm_sub_rev]
  have hV' : normAmp (v' n) ≤ N + 1 := calc
    _ = normAmp ((v' n - v n) + v n) := by rw [sub_add_cancel]
    _ ≤ normAmp (v' n - v n) + normAmp (v n) := norm_add_le_amp (amplitude_sub (hv' n) (hv n)) (hv n)
    _ ≤ _ := by
      rw [hNormRev, add_comm N 1]
      exact add_le_add (hVClose.trans hδ₁) hNV
  have hFirst : normAmp (Y.direct (v n) - Y.direct (v' n)) ≤ K * δ := by
    rw [← normCongr (mapSub Y.continuous.1 (hv n) (hv' n))]
    have hLocal := ((hBound (hl n) (hy.smooth n 2) (hy.valid n)).1.2 _
      (amplitude_sub (hv n) (hv' n))).1
    exact hLocal.trans (mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMY hC))
      hVClose (Real.sqrt_nonneg _) hKNonneg)
  have hSecond : normAmp (Y.direct (v' n) - Z.direct (v' n)) ≤ D * δ * (N + 1) :=
    (hDiff (hl n) (hy.smooth n 2) (hyX n) (hy.valid n) (hyAmp n) (hv' n)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hYClose hD) hV' (Real.sqrt_nonneg _) (mul_nonneg hD hδ.le))
  change dist (ampLp (Y.direct (v n))) (ampLp (Z.direct (v' n))) ≤ ε
  rw [dist_eq_norm, ← ampLp_sub hYv hZv', ampLp_norm (amplitude_sub hYv hZv')]
  calc
    _ = normAmp ((Y.direct (v n) - Y.direct (v' n)) + (Y.direct (v' n) - Z.direct (v' n))) := by
      rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le_amp (amplitude_sub hYv hYv') (amplitude_sub hYv' hZv')
    _ ≤ K * δ + D * δ * (N + 1) := add_le_add hFirst hSecond
    _ = E * δ := by dsimp only [E]; ring
    _ ≤ ε := hBudget

end QG.Scalar.Dynamics.Einstein
