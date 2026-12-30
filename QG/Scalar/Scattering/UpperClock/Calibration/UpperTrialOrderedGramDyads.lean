import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramSelection

/-! Install the selected stage words on one canonical window schedule
and assemble their strong-guarded relative energy graph. -/

noncomputable section
open Set QG.Recognition
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame

/-- The late onset can be placed after any finite initial collection
of stages. Every later radius pays its own selected stage threshold. -/
theorem exists_trialOrderedGramWindows (J : ℕ) (hJ : 3 ≤ J)
    (R : {j : ℕ // J ≤ j} → ℝ) {high δ : ℝ} (hhigh : 0 < high)
    (hδ : δ ∈ Ioo 0 1) (fastStart : ℕ) :
    ∃ (W : Windows) (m : ℕ), W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
      (∀ r, 3 ≤ W.stage r) ∧ (∀ r, W.stage (2*r) ≤ W.stage r + 1) ∧
      ∀ r ≥ scale m, ∃ hj : J ≤ W.stage r, R ⟨W.stage r, hj⟩ ≤ r := by
  classical
  let R' (j : ℕ) := if hj : J ≤ j then R ⟨j, hj⟩ else 1
  obtain ⟨W, d, hW, hδ', hstart, hmin, hcost, hstep, hscale, hsep, hindex⟩ :=
    exists_trialWindows_of_stageThreshold R' hhigh hδ fastStart
  let n := J-3
  have hlt (i : ℕ) : scale (d i) < scale (d (i+1)) := by
    have h₄ := hscale i
    change 4 ≤ scale (d i) at h₄
    have h₂ : scale (d i) < scale (d i)^2 := by
      rw [pow_two]
      nlinarith only [h₄, mul_pos (show 0 < scale (d i) by linarith) (show 0 < scale (d i)-1 by linarith)]
    exact (h₂.trans_le (pow_le_pow_right₀ (by linarith) (by omega))).trans_le (hsep i)
  have hmono : Monotone fun i => scale (d i) := monotone_nat_of_le_succ fun i => (hlt i).le
  have he : W.stage (scale (d n)) = J := by
    change W.stage ((2 : ℝ)^d n) = J
    rw [hindex n _ ⟨le_rfl, hlt n⟩]
    omega
  refine ⟨W, d n, hW, hδ', hstart, hmin, hstep, fun r hr => ?_⟩
  have hj : J ≤ W.stage r := he.symm.le.trans (W.increasing hr)
  refine ⟨hj, ?_⟩
  simpa only [R', dite_eq_left hj] using hcost r ((hmono (Nat.zero_le n)).trans hr)

section Dyads

variable {c : Constants} (x : Realized c) {M : UpperMesh} (d : Design c M)
  {a : ℝ} {m : ℕ} (A : Data x d.windows a m) {C₀ b₀ ε : ℝ}
  (b L : ℕ → ℝ) (ps : ℕ → List TrialRealTaylorTerm) {J : ℕ} (hJ : 3 ≤ J)
  (hb : ∀ j ≥ J, 0 < b j) (hbj : ∀ j ≥ J, b j ≤ (j : ℝ)^18) (hL : ∀ j ≥ J, 0 < L j)

variable (S : ∀ j : {j : ℕ // J ≤ j},
  TrialOrderedGramStageData x A.profiles A.a_pos C₀ b₀ ε (hJ.trans j.property)
    (hb j j.property) (hbj j j.property) (hL j j.property) (ps j))
  (hpay : ∀ i ≥ m, ∃ hj : J ≤ d.windows.stage (scale i),
    (S ⟨d.windows.stage (scale i), hj⟩).onset ≤ scale i)

/-- The middle on an active dyad uses exactly the stage selected by
the canonical windows. Both copies draw their polynomials from that
same stage. -/
def trialOrderedGramDyadic (i : ℕ) : Op x.H :=
  if hi : m ≤ i then
    let j := ⟨d.windows.stage (scale i), (hpay i hi).choose⟩
    let Sj := S j
    trialOrderedGramSoft x A.profiles j (hJ.trans j.property) A.a_pos
      (Sj.onset_le.trans (hpay i hi).choose_spec) (hb j j.property) (hbj j j.property)
      Sj.saturation Sj.slack (L j) (hL j j.property) (ps j)
  else 0

theorem trialOrderedGramDyadic_spec (i : ℕ) (hi : m ≤ i) :
    let T := trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i
    IsSelfAdjoint T ∧ decaysOnFree x T ∧
      (∀ V : Set Space3, MeasurableSet V → Commute T (x.F.charge.P (Prod.snd ⁻¹' V))) ∧
      ‖T‖ ≤ ε*a^3 ∧ TrialTransferUp x.F.energy T 1 ∧ 1 < c.mass*a*scale i/4 := by
  simpa only [trialOrderedGramDyadic, dite_eq_left hi] using
    (S ⟨d.windows.stage (scale i), (hpay i hi).choose⟩).physical
    (scale i) (hpay i hi).choose_spec

/-- The selected physical rows, assembled with the original exterior
guard and dyadic profiles, define a self-adjoint operator on the
original free-energy domain. The estimates are uniform in the
dyad and in spectator occupation. -/
theorem trialOrderedGramDyadic_graph
    (ζ : ℕ → ℝ → ℝ) (hζ : ∀ i, Measurable (ζ i))
    (hε : 0 ≤ ε) (hsmall : 24*ε/c.mass < 1) :
    let C := fun i => if m ≤ i then trialOrderedGramShell x (hζ i) d A i
      (trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay i) else 0
    ∃ D : TrialShellBounds x.F.energy C (c.mass*a) (24*ε/c.mass),
      IsSelfAdjoint D.operator ∧
        (∀ i, A.active*C i = C i ∧ C i*A.active = C i ∧
          decaysOnFree x (C i) ∧ TrialTransferUp x.F.energy (C i) 1) ∧
        ∀ v : x.F.energy.operator.domain,
          ‖D.operator v - x.F.energy.operator v‖ ≤ (24*ε/c.mass)*‖x.F.energy.operator v‖ ∧
          (1-24*ε/c.mass)*(⟪(v : x.H.E), x.F.energy.operator v⟫_ℂ).re ≤
            (⟪(v : x.H.E), D.operator v⟫_ℂ).re ∧
          (⟪(v : x.H.E), D.operator v⟫_ℂ).re ≤
            (1+24*ε/c.mass)*(⟪(v : x.H.E), x.F.energy.operator v⟫_ℂ).re := by
  let T := trialOrderedGramDyadic x d A b L ps hJ hb hbj hL S hpay
  have h (i : ℕ) (hi : m ≤ i) := trialOrderedGramDyadic_spec x d A b L ps hJ hb hbj hL S hpay i hi
  have hSelf (i : ℕ) (hi : m ≤ i) : IsSelfAdjoint (T i) := (h i hi).1
  have hDecay (i : ℕ) (hi : m ≤ i) : decaysOnFree x (T i) := (h i hi).2.1
  have hNorm (i : ℕ) (hi : m ≤ i) : ‖T i‖ ≤ ε*a^3 := (h i hi).2.2.2.1
  obtain ⟨D, hD, hg⟩ := trialOrderedGramShell_graph x d A ζ hζ T hSelf hDecay hε hNorm hsmall
  obtain ⟨_, hsupport⟩ := trialOrderedGramShell_family x d A ζ hζ T hSelf hDecay hε hNorm
  refine ⟨D, hD, fun i => ⟨(hsupport i).1, (hsupport i).2.1, (hsupport i).2.2, ?_⟩, hg⟩
  by_cases hi : m ≤ i
  · simpa only [ite_eq_left hi] using trialOrderedGramShell_transfer x (hζ i) d A i (h i hi).2.2.2.2.1
  · simpa only [ite_eq_right hi] using (TrialTransferUp.zero x.F.energy 1)

end Dyads

end QG.Scalar.Scattering
