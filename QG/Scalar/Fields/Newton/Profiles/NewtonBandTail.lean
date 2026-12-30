import QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph

/-! A centred spectral band tail on the full incident energy graph. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open private movingEnergyCore_isGraphCore from QG.Scalar.Fields.Newton.Profiles.NewtonCoordinateGraph

set_option maxHeartbeats 900000 in
/-- The displaced additive moment bounds the complementary projection of
the closed band of half-width `L^2 * b`. -/
theorem newton_band_tail {c : Constants} {H : Hilbert} (S : Sectors H)
    {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {w : Space3 → ℝ} (hw : Measurable w),
      (∀ k, |w k| ≤ κ * (c.hbar * ‖k‖)) →
      ∀ {L : ℝ}, 1 ≤ L → ∀ {f : Amp}, Amplitude f →
      (∀ l, Amplitude (weightAmp (labelWeight l) f)) →
      ∀ {v z : H.E}, Graph ((S.fock c.hbar).energy.power n) v z →
      ∀ (b : ℝ), 0 < b →
      let a := (pairAmp f (weightAmp w f)).re
      let A := (sharpAdditiveObservable w hw).spectral S
      let u := S.displacement (L • f) v
      ‖u - A.P (Icc (L^2 * (a-b)) (L^2 * (a+b))) u‖ ≤
        ((L*b)^n)⁻¹ * ((κ + C * normAmp (weightAmp (labelWeight (n+1)) f))^n * ‖z‖) := by
  obtain ⟨C, hC, hAdd⟩ := QG.Scalar.Integration.RegisteredQuiet.additive_power (c := c) S hκ n
  refine ⟨C, hC, ?_⟩
  intro w hw hW L hL f hf hfW v z hz b hb a A u
  let g (t : ℝ) : ℂ := ((t / L - L * a : ℝ) : ℂ)^n
  let D := Icc (L^2 * (a-b)) (L^2 * (a+b))
  let M := (κ + C * normAmp (weightAmp (labelWeight (n+1)) f))^n
  have hg : Measurable g := by unfold g; fun_prop
  have hD : MeasurableSet D := measurableSet_Icc
  have hM : 0 ≤ M := pow_nonneg (add_nonneg hκ (mul_nonneg hC (Real.sqrt_nonneg _))) n
  obtain ⟨x, hx, hxN⟩ : ∃ x, Graph (A.mult g) u x ∧ ‖x‖ ≤ M * ‖z‖ := by
    apply extendGraphBound (movingEnergyCore_isGraphCore (S.fock c.hbar).energy n)
      (multClosed A hg) (unitaryOp (S.displacement (L • f))) hM ?_ hz
    intro q hq r hr
    exact hAdd hw hW hL hf hfW hq hr

  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hGap : 0 < (L*b)^n := pow_pos (mul_pos hLpos hb) _
  have hDominates (t : ℝ) : ‖ind Dᶜ t‖ ≤ ((L*b)^n)⁻¹ * ‖g t‖ := by
    by_cases ht : t ∈ D
    · simp only [show ind Dᶜ t = 0 by simp [ind, ht], norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hGap.le) (norm_nonneg _)
    · have hOutside : L*b ≤ |t / L - L*a| := by
        by_contra! hSmall
        apply ht
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hSmall
        have hl : -(L*b) + L*a < t / L := by linarith
        have hh : t / L < L*b + L*a := by linarith
        constructor
        · calc
            _ = (-(L*b) + L*a) * L := by ring
            _ ≤ _ := ((lt_div_iff₀ hLpos).mp hl).le
        · calc
            _ ≤ (L*b + L*a) * L := ((div_lt_iff₀ hLpos).mp hh).le
            _ = _ := by ring
      simp only [show ind Dᶜ t = 1 by simp [ind, ht], norm_one, g, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      calc
        _ = ((L*b)^n)⁻¹ * (L*b)^n := (inv_mul_cancel₀ hGap.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hLpos.le hb.le) hOutside n) (inv_nonneg.mpr hGap.le)
  obtain ⟨y, hy, hyN⟩ := graphOfDomination (indBB hD.compl).1 hg hx (inv_nonneg.mpr hGap.le)
    (Eventually.of_forall hDominates)
  have hBandGraph : Graph (A.mult (ind Dᶜ)) u (A.P Dᶜ u) := by
    rw [← boundedInd A hD.compl]
    exact graphBounded A (indBB hD.compl) u
  have hInd : ind D + ind Dᶜ = (1 : ℝ → ℂ) := by
    funext t
    by_cases ht : t ∈ D <;> simp [ind, ht]
  have hSplit : A.P D u + A.P Dᶜ u = u := by
    have hInsideGraph : Graph (A.mult (ind D)) u (A.P D u) := by
      rw [← boundedInd A hD]
      exact graphBounded A (indBB hD) u
    have hTotal := graphAdd (indBB hD).1 (indBB hD.compl).1 hInsideGraph hBandGraph
    rw [hInd] at hTotal
    exact graphUnique hTotal (graphOne A u)
  have hDiff : u - A.P D u = y := by
    rw [graphUnique hy hBandGraph, sub_eq_iff_eq_add, add_comm]
    exact hSplit.symm
  change ‖u - A.P D u‖ ≤ ((L*b)^n)⁻¹ * (M * ‖z‖)
  rw [hDiff]
  exact hyN.trans (mul_le_mul_of_nonneg_left hxN (inv_nonneg.mpr hGap.le))

end QG.Scalar.Fields
