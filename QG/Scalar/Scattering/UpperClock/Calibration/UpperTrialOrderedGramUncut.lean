import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramCut
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramDyads

/-! The uncut ordered polynomial agrees with the installed dyadic
interaction when the stage radius pays the full width of both copies. -/

noncomputable section
open Set MeasureTheory QG.Recognition
open scoped Polynomial

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open QG.Scalar.Fields
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  trialOrderedLegWidth from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

def trialOrderedGramCutWidth (c : Constants) (j : ℕ) (r : ℝ)
    (p H : ℝ[X]) (N : ℕ) : ℝ :=
  let m := (p.natDegree : ℝ)*trialOrderedLegWidth c j r N
  let e := c.hbar*3*(2*bandScale j ^ 16/c.length)/r
  2*(H.natDegree*m)+max m e

private theorem trialOrderedGramCutWidth_scale (c : Constants) (j : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (p H : ℝ[X]) (N : ℕ) :
    trialOrderedGramCutWidth c j r p H N = trialOrderedGramCutWidth c j 1 p H N / r := by
  dsimp only [trialOrderedGramCutWidth, trialOrderedLegWidth]
  simp only [div_one, ← mul_div_assoc, max_div_div_right hr, ← add_div]

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m) (i : ℕ)
  {ζ : ℝ → ℝ} (hζ : Measurable ζ)
  (j : ℕ) (hj : 3 ≤ j) (hr : 1 ≤ scale i) {b : ℝ}
  (hb : 0 < b) (hb' : b ≤ (j : ℝ)^18)
  (p H : ℝ[X]) (L : ℝ) (hL : 0 < L) (ps : List TrialRealTaylorTerm)

local notation "cap" => c.mass*(4*a*scale i)
local notation "P" => x.F.energy.P (Iic cap)
local notation "β" => trialOrderedGuard a j
local notation "γ" => trialOrderedDamping j
local notation "δ" => trialOrderedBiasCorrection j
local notation "height" => trialOrderedHeight b
local notation "E₀[" hq "]" => trialOrderedOneGram x A.profiles j hj A.a_pos hr L hL hq
local notation "Eν[" hq "]" => trialOrderedReserveGram x A.profiles j hj A.a_pos hr hb hb' L hL hq
local notation "Mfree[" hq "]" =>
  (1-3*Real.exp (-(j : ℝ))) • Polynomial.aeval
    (carry (x.F.scaling (scale i))
      (trialStageTaylorWickAtLowerEdge x A.profiles j hj A.a_pos hq hr L hL β ps)) p
local notation "raw[" q "," hq "," E₀ "," Eν "]" =>
  trialOrderedEnergyCopy x A.profiles j q (scale i) height a H δ γ β Mfree[hq] E₀ Eν

/-- At a dyad paying the stage width, the full physical row equals
the original ordered polynomial of the uncut mass and both uncut
removal Grams. The exterior guards keep their original action. -/
theorem trialOrderedGramShell_eq_uncut (N : ℕ) (hN : ∀ t ∈ ps, t.degree ≤ N)
    (hwidth : trialOrderedGramCutWidth c j 1 p H N ≤ scale i)
    (hroom : 1 < c.mass*a*scale i/4) :
    let h₁ : 1 ≤ (1 : ℝ) := le_rfl
    let h₂ : 1 ≤ (2 : ℝ) := by norm_num
    let J := trialOrderedRead x A.profiles j 1 (scale i) height (trialOrderedSineSymbol a) 1
    ∃ U₀₁ Uν₁ U₀₂ Uν₂ : Op x.H,
      E₀[h₁] = P*U₀₁*P ∧ Eν[h₁] = P*Uν₁*P ∧
      E₀[h₂] = P*U₀₂*P ∧ Eν[h₂] = P*Uν₂*P ∧
      trialOrderedGramShell x hζ d A i
          (trialOrderedGramSoft x A.profiles j hj A.a_pos hr hb hb' p H L hL ps) =
        trialOrderedGramShell x hζ d A i
          (movingOrderedWait_soft J raw[1,h₁,U₀₁,Uν₁] raw[2,h₂,U₀₂,Uν₂]) := by
  intro h₁ h₂ J
  obtain ⟨U₀₁, Uν₁, U₀₂, Uν₂, h₀₁, hν₁, h₀₂, hν₂, hcut⟩ :=
    trialOrderedGramSoft_cutAgreement x A.profiles j hj A.a_pos hr hb hb' p H L hL ps N hN
  have hpos : 0 < scale i := zero_lt_one.trans_le hr
  have hW : trialOrderedGramCutWidth c j (scale i) p H N ≤ 1 := by
    rw [trialOrderedGramCutWidth_scale c j hpos.le, div_le_iff₀ hpos, one_mul]
    exact hwidth
  refine ⟨U₀₁, Uν₁, U₀₂, Uν₂, h₀₁, hν₁, h₀₂, hν₂, ?_⟩
  apply trialOrderedGramShell_congr_cut x d A i hζ (b := 3*(c.mass*a*scale i))
  · linarith only [hroom]
  · apply hcut
    change 3*(c.mass*a*scale i) + trialOrderedGramCutWidth c j (scale i) p H N ≤ cap
    linarith only [hroom, hW]

/-- The original stage schedule can pay the uncut transfer width in
addition to the independently chosen installation onset. -/
theorem exists_trialOrderedGram_cutWindows (c : Constants) (J : ℕ) (hJ : 3 ≤ J)
    (R : {j : ℕ // J ≤ j} → ℝ) (p H : {j : ℕ // J ≤ j} → ℝ[X])
    (N : {j : ℕ // J ≤ j} → ℕ) {high δ' : ℝ} (hhigh : 0 < high)
    (hδ : δ' ∈ Ioo 0 1) (fastStart : ℕ) :
    ∃ (W : Windows) (m : ℕ), W.high = high ∧ W.δ = δ' ∧ W.fastStart = fastStart ∧
      (∀ r, 3 ≤ W.stage r) ∧ (∀ r, W.stage (2*r) ≤ W.stage r + 1) ∧
      ∀ r ≥ scale m, ∃ hj : J ≤ W.stage r,
        let j := ⟨W.stage r, hj⟩
        R j ≤ r ∧ trialOrderedGramCutWidth c j 1 (p j) (H j) (N j) ≤ r := by
  obtain ⟨W, m, hW, hδ', hfast, hj, hstep, hpay⟩ :=
    exists_trialOrderedGramWindows J hJ
      (fun j => max (R j) (trialOrderedGramCutWidth c j 1 (p j) (H j) (N j)))
      hhigh hδ fastStart
  exact ⟨W, m, hW, hδ', hfast, hj, hstep, fun r hr => (hpay r hr).imp fun _ => max_le_iff.mp⟩

end QG.Scalar.Scattering
