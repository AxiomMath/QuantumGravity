import QG.Scalar.Integration.Calibration.QuadraticEnergyDifference

/-! A uniform polynomial coefficient on each actual cut-Weyl energy graph. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Boson QG.Spectral
open private weightAmp_budget labelWeight_nonneg labelWeight_mono labelWeight_ge_one from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

variable {H : Hilbert} {c : Constants}

/-- At a fixed integer graph order the actual centered quadratic factor
has polynomial cost of degree at most `3m` in the weighted input label. -/
theorem cutQuadratic_powerPolynomial (E : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight 0) g) →
      ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
      (S.fock c.hbar).energy.graphBound m ((E.form (shift g)).quadraticPart.action S B (-1 / c.hbar) v)
        (C * (1 + normAmp (weightAmp (labelWeight 0) g)) ^ (3 * m) * ‖w‖) := by
  let A := (S.fock c.hbar).energy
  let t := -1 / c.hbar
  have hA := S.energyScale c.quantum
  obtain ⟨D, hD, hControl⟩ := E.quadratic_graphControl S B hA
  let T := ∑ i ∈ Finset.range (m+1), D i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => (hD i).le
  let L := 3 * (1 + T) * |t| + 5
  refine ⟨(4 * L ^ 3 * Real.exp 2) ^ m, by dsimp only [L]; positivity, ?_⟩
  intro g hg hgW v w hv
  let N := normAmp (weightAmp (labelWeight 0) g)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  let Q := (E.form (shift g)).quadraticPart
  have hG : Q.GraphControl S B A (fun i => D i * N) := hControl g hg hgW
  obtain ⟨z, hz, hzN⟩ := wickPowerPolynomial_of_scalarThirdDifference S B Q hA.nonnegative hG
    (wickEnergy_thirdScalar S B E (shift g) hG) m t hv
  refine ⟨z, hz, hzN.trans ?_⟩
  have hSize : 3 * (1 + ∑ i ∈ Finset.range (m+1), D i * N) * |t| + 5 ≤ L * (1 + N) := by
    rw [← Finset.sum_mul]
    change 3 * (1 + T * N) * |t| + 5 ≤ L * (1 + N)
    calc
      _ ≤ 3 * ((1 + T) * (1 + N)) * |t| + 5 * (1 + N) := by
        gcongr
        · nlinarith
        · linarith
      _ = _ := by dsimp only [L]; ring
  have hSum : 0 ≤ ∑ i ∈ Finset.range (m+1), D i * N :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hD i).le hN
  calc
    _ ≤ (4 * (L * (1 + N)) ^ 3 * Real.exp 2) ^ m * ‖w‖ := by gcongr
    _ = _ := by
      rw [mul_pow (L : ℝ), show 4 * (L ^ 3 * (1 + N) ^ 3) * Real.exp 2 =
        (4 * L ^ 3 * Real.exp 2) * (1 + N) ^ 3 by ring, mul_pow, ← pow_mul]

/-- The actual `Shear.W` preserves each fixed integer shifted free-energy
graph, at polynomial cost of degree at most `7m` in the weighted label.
The coefficient is independent of the input vector and the label. -/
theorem cutWeyl_powerPolynomial (E : Shear c) (S : Sectors H) (B : WhiteBasis) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {g : Amp}, Amplitude g → Amplitude (weightAmp (labelWeight (m+2)) g) →
      ∀ {v w : H.E}, Graph ((S.fock c.hbar).energy.power m) v w →
        (S.fock c.hbar).energy.graphBound m (E.W S B g v)
          (C * (1 + normAmp (weightAmp (labelWeight (m+2)) g)) ^ (7*m) * ‖w‖) := by
  obtain ⟨C, hC, hQuad⟩ := cutQuadratic_powerPolynomial E S B m
  obtain ⟨D, hD, hOrd⟩ := cutWeylOrdinaryLabel_weightedBudget E (m+2)
  obtain ⟨U, hU, hW⟩ := cutWeyl_powerPolynomial_of_quadratic E S B m
  have hQuantum := c.quantum
  let L := 1 + D
  refine ⟨(1 + U * L + c.hbar * L ^ 2) ^ m * C, by dsimp only [L]; positivity, ?_⟩
  intro g hg hgW v w hv
  let N := normAmp (weightAmp (labelWeight (m+2)) g)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hN0 : 1 ≤ 1 + N := by linarith
  have ⟨hg₀, hLow⟩ := weightAmp_budget hg (LabelBounds.measurable_labelWeight 0) hgW zero_le_one fun k => by
    rw [abs_of_nonneg (labelWeight_nonneg 0 k), abs_of_nonneg (labelWeight_nonneg (m+2) k), one_mul]
    exact labelWeight_mono (Nat.zero_le _) k
  obtain ⟨hOrdinary, hOrdinaryNorm⟩ := hOrd hg hgW
  have hSize : normAmp (weightAmp (labelWeight (m+2)) (cutWeylOrdinaryLabel E g)) ≤ L * (1 + N) ^ 2 := by
    have hBare : normAmp g ≤ N := by
      have h := (weightAmp_budget (w := fun _ => (1 : ℝ)) hg measurable_const hgW zero_le_one fun k => by
        rw [abs_of_nonneg (labelWeight_nonneg (m+2) k), abs_one, one_mul]
        exact labelWeight_ge_one (m+2) k).2
      have hOne : weightAmp (fun _ => 1) g = g := by
        funext k
        simp [weightAmp]
      rw [hOne] at h
      simpa only [one_mul] using h
    refine hOrdinaryNorm.trans ?_
    have hBare₀ : 0 ≤ normAmp g := Real.sqrt_nonneg _
    calc
      _ ≤ N + D * N ^ 2 := by gcongr
      _ ≤ (1 + D) * (1 + N) ^ 2 := by
        rw [add_mul, one_mul]
        gcongr
        · nlinarith
        · linarith
  have hQuadratic {a b : H.E} (hab : Graph ((S.fock c.hbar).energy.power m) a b) :
      (S.fock c.hbar).energy.graphBound m ((E.form (shift g)).quadraticPart.action S B (-1 / c.hbar) a)
        (C * (1 + N) ^ (3*m) * ‖b‖) := by
    obtain ⟨y, hy, hyN⟩ := hQuad hg hg₀ hab
    refine ⟨y, hy, hyN.trans ?_⟩
    rw [one_mul] at hLow
    have hLow₀ : 0 ≤ normAmp (weightAmp (labelWeight 0) g) := Real.sqrt_nonneg _
    gcongr
  have h := hW hg hOrdinary hN0 (by dsimp only [L]; positivity) hC.le 2 (3*m) hSize hQuadratic hv
  simpa only [show 2 * 2 * m + 3*m = 7*m by omega] using h

end QG.Scalar.Integration
