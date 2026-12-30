import QG.Scalar.BlackHoles.Microscopic.Emission.MainWordCutScore
import QG.Scalar.BlackHoles.Microscopic.Residence.MainMassFlight

/-! Main-range conditions at a reached prefix, and the complete cut bound. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.MainWordBlock

open MainGeometricSmallWindow MainMassReference MainMassFlight
open private mass_mono from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryReached

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier}

/-- The true incoming level has the margin for all retained debits of
the last block and stays below both upper bounds. -/
def MainBlockStart (d : Mesh s) (H C xhi : ℝ) (n j : ℕ) : Prop :=
  IdleLaw.mass s j ≤ 2 * s.2.1 ∧ IdleLaw.mass s j / s.2.1 ≤ xhi ∧
    d.x₀ * s.2.1 + (n : ℝ) * (H * C * length₂ s / s.2.1) ≤ IdleLaw.mass s j

private theorem terminalLevel_le {k m : ℕ} (u : WordPath k) : terminalLevel k m u ≤ m := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (ih (Fin.tail u)).trans (Nat.sub_le _ _)

/-- If the deterministic reference is a margin above the bottom of the
main list, a failed prefix forces a true mass deviation at the reached
index. The upper bounds are inherited from the original entry level. -/
theorem failedMainPrefixMass_le_deviation (g : Gates F d) {k n m : ℕ}
    {H C xhi reference error : ℝ} (hM : 0 < s.2.1) (hs : 0 ≤ spacing s)
    (hupper : IdleLaw.mass s m ≤ 2 * s.2.1) (hxhi : IdleLaw.mass s m / s.2.1 ≤ xhi)
    (href : d.x₀ + error + (n : ℝ) * (H * C * physicalStep s) ≤ reference) :
    failedPrefixMass g k m (MainBlockStart d H C xhi n) ≤
      ∑' u : WordPath k,
        if error < |IdleLaw.mass s (terminalLevel k m u) / s.2.1 - reference| then
          ENNReal.ofReal (pathWeight g k m u) else 0 := by
  unfold failedPrefixMass
  refine ENNReal.tsum_le_tsum fun u => ?_
  by_cases h : MainBlockStart d H C xhi n (terminalLevel k m u)
  · simp only [h, ite_true, zero_le]
  · have hfail : error < |IdleLaw.mass s (terminalLevel k m u) / s.2.1 - reference| := by
      by_contra! he
      have hmono := mass_mono hs (terminalLevel_le (m := m) u)
      apply h
      refine ⟨hmono.trans hupper, (div_le_div_of_nonneg_right hmono hM.le).trans hxhi, ?_⟩
      have hlow := (abs_le.mp he).1
      have hnormalized : d.x₀ + (n : ℝ) * (H * C * physicalStep s) ≤
          IdleLaw.mass s (terminalLevel k m u) / s.2.1 := by linarith only [href, hlow]
      have hp := (le_div_iff₀ hM).mp hnormalized
      unfold physicalStep at hp
      have hscale : (d.x₀ + (n : ℝ) * (H * C * (length₂ s / s.2.1 ^ 2))) * s.2.1 =
          d.x₀ * s.2.1 + (n : ℝ) * (H * C * length₂ s / s.2.1) := by field_simp
      rwa [hscale] at hp
    simp only [h, ite_false, hfail, ite_true, le_rfl]

/-- A compact interior physical flight supplies the required deterministic
margin at every prefix date. The exceptional mass is still measured under
the original word law, at that date. -/
theorem failedMainPrefixMass_le_flightDeviation (g : Gates F d) {k n m : ℕ}
    {H C xhi lo start error : ℝ} (hM : 0 < s.2.1) (hs : 0 ≤ spacing s)
    (hupper : IdleLaw.mass s m ≤ 2 * s.2.1) (hxhi : IdleLaw.mass s m / s.2.1 ≤ xhi)
    (flight : RateBand (mainMassRate d F) lo start)
    (hlo : d.x₀ + error + (n : ℝ) * (H * C * physicalStep s) ≤ lo) :
    failedPrefixMass g k m (MainBlockStart d H C xhi n) ≤
      ∑' u : WordPath k,
        if error < |IdleLaw.mass s (terminalLevel k m u) / s.2.1 - physicalSample flight k| then
          ENNReal.ofReal (pathWeight g k m u) else 0 :=
  failedMainPrefixMass_le_deviation g hM hs hupper hxhi
    (hlo.trans (flight.position_mem ((k : ℝ) * physicalStep s)).1)

/-- The last-block estimate averaged on the full, uncut original path.
All constants are uniform in the score shift, prefix length and reached
source on the admitted main range. The other prefixes pay their full mass. -/
theorem eventually_mainCutScoreWindow (F : Barrier) (modes : Finset ModeIndex)
    (xlo xhi a H ρ rateMax K : ℝ) (hxlo : 0 < xlo) (hxhi : xlo ≤ xhi)
    (ha : 0 < a) (hH : a ≤ H) (hρ : 0 < ρ) (hrate : ρ ≤ rateMax) (hK : 0 ≤ K) :
    ∃ M₀ C A B μlo μhi slopeMin : ℝ, 0 < C ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 < μlo ∧ 0 < slopeMin ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        a ≤ d.low → d.high ≤ H → xlo ≤ d.x₀ → ρ ≤ d.rate → d.rate ≤ rateMax →
        d.list ⊆ modes → (d.list.card : ℝ) ≤ K → 2 * (2 * Real.pi / length₂ s) ≤ d.high - d.low →
        ∀ (g : Gates F d) (k n m : ℕ), 0 < n → ∀ (width shift : ℝ), 0 ≤ width →
          let δ := (n : ℝ) * (2 * A + B * n) * (length₂ s ^ 2 / s.2.1 ^ 2)
          let W := width + δ + d.rate * ((n : ℝ) * (H * C * length₂ s / s.2.1)) ^ 2 + Real.log 2
          scoreWindowMass g (n + k) m shift width ≤
            (ENNReal.ofReal ((2 * W / slopeMin + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ))) +
              ENNReal.ofReal (Real.exp δ - 1) + (n : ℝ≥0∞) * ENNReal.ofReal (11 * Real.exp (-4 * length₂ s))) +
            failedPrefixMass g k m (MainBlockStart d H C xhi n) := by
  obtain ⟨M₀, C, A, B, μlo, μhi, slopeMin, hC, hA, hB, hμlo, hslopeMin, hblock⟩ :=
    eventually_mainScoreWindow F modes xlo xhi a H ρ rateMax K hxlo hxhi ha hH hρ hrate hK
  refine ⟨M₀, C, A, B, μlo, μhi, slopeMin, hC, hA, hB, hμlo, hslopeMin, ?_⟩
  intro s hM₀ d hlo hhi hdx hrateLo hrateHi hmodes hcard hwidth g k n m hn width shift hwidth₀
  refine scoreWindowMass_le_of_prefix g k n m shift width (MainBlockStart d H C xhi n) _ ?_
  intro j hj v
  exact hblock hM₀ d hlo hhi hdx hrateLo hrateHi hmodes hcard hwidth g n j hn hj.1 hj.2.1 hj.2.2 width v hwidth₀

end QG.Scalar.Microscopic.MainWordBlock
