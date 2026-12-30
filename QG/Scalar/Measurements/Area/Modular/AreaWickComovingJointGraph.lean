import QG.Scalar.Measurements.Area.Modular.AreaWickComovingHalfGraph
import QG.Boson.Scale

/-! The normalized joint number and momentum graph of the comoving Weyl column. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral

namespace QG.Scalar.Laboratory

variable {H : Hilbert} {c : Constants}

/-- The same vacuum has joint graph norm one, at every real order. -/
theorem areaWick_jointVacuum (S : Sectors H) (h s p : ℝ) :
    Graph ((S.jointEnergy h s).power p) S.vac S.vac := by
  apply ((shellEnergy h s).spectral_graph S (powerMeas p) _ _).mpr
  intro n
  by_cases hn : n = 0
  · subst n
    exact ae_of_all _ fun k => by simp [shellEnergy, powerSymbol]
  · have hv : S.wave n S.vac =ᵐ[volume] 0 := vacuum_positive (S.fock h) hn
    filter_upwards [hv] with k hk
    simp only [hk, Pi.zero_apply, smul_zero]

/-- The literal column estimate in the graph of `1 + N + dΓ(|k|)`, with
direct half-order insertion prices and an ordinary displacement price. -/
theorem areaComovingWeylDefect_jointHalfGraph (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    {KQ KL : ℕ → ℝ} {aQ aL aR C : ℝ} (hC : 1 ≤ C)
    (hR : |(areaComovingWickForm A hL f).r| ≤ aR)
    (hDisp : ∀ v y : H.E, Graph ((S.jointEnergy 1 1).power (1/2)) v y →
      (S.jointEnergy 1 1).graphBound (1/2) (S.displacement f v) (C * ‖y‖)) :
    let E := S.jointEnergy 1 1
    let P := areaComovingWickForm A hL f
    let Q := P.quadraticPart
    let F := areaWickLinearPart P
    Q.GraphControl S B E KQ →
    F.GraphControl S B E KL →
    (∃ y, Graph (Q.stoneSpectrum S B).operator S.vac y ∧ E.graphBound (1/2) y aQ) →
    (∃ y, Graph (F.stoneSpectrum S B).operator S.vac y ∧ E.graphBound (1/2) y aL) →
    let t := -1 / c.hbar
    E.graphBound (1/2) (areaComovingWeylDefect A S B L f)
      (C * |t| * (Real.exp ((KQ 1 + KL 1) * |t|) * aQ +
        Real.exp (KL 1 * |t|) * aL + aR)) :=
  areaComovingWeylDefect_halfGraph A S B hL hf (S.joint_nonnegative zero_lt_one zero_le_one)
    hC hR hDisp (areaWick_jointVacuum S 1 1 (1/2))

/-- The integer controls supply both the insertion and propagation prices
for the same normalized joint graph. -/
theorem areaComovingWeylDefect_jointHalfGraph_of_graphControl
    (A : Shear c) (S : Sectors H) (B : WhiteBasis)
    {L : ℝ} (hL : 0 < L) {f : Amp} (hf : Amplitude f)
    {KQ KL : ℕ → ℝ} {aR C : ℝ} (hC : 1 ≤ C)
    (hR : |(areaComovingWickForm A hL f).r| ≤ aR)
    (hDisp : ∀ v y : H.E, Graph ((S.jointEnergy 1 1).power (1/2)) v y →
      (S.jointEnergy 1 1).graphBound (1/2) (S.displacement f v) (C * ‖y‖)) :
    let E := S.jointEnergy 1 1
    let P := areaComovingWickForm A hL f
    P.quadraticPart.GraphControl S B E KQ →
    (areaWickLinearPart P).GraphControl S B E KL →
    let t := -1 / c.hbar
    E.graphBound (1/2) (areaComovingWeylDefect A S B L f)
      (C * |t| * (Real.exp ((KQ 1 + KL 1) * |t|) * KQ 1 +
        Real.exp (KL 1 * |t|) * KL 1 + aR)) := by
  intro E P hQ hF t
  have hE : E.nonnegative := S.joint_nonnegative zero_lt_one zero_le_one
  have hVac : Graph (E.power 2) S.vac S.vac := areaWick_jointVacuum S 1 1 2
  exact areaComovingWeylDefect_jointHalfGraph A S B hL hf hC hR hDisp hQ hF
    (areaWick_vacuum_insert_halfGraph hQ hE hVac)
    (areaWick_vacuum_insert_halfGraph hF hE hVac)

end QG.Scalar.Laboratory
