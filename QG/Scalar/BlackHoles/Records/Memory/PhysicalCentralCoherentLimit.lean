import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCoherentEntropy
import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralCoherentRank

/-! Uniform sublinear measured-retained entropy error on the coherent cut support. -/

noncomputable section
open Filter
open scoped Classical ComplexOrder InnerProductSpace Matrix

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- The installed charge and the retained Born event yield sublinear error
simultaneously on every eligible cut of one actual state. The input
purification is fixed before the installed setting. -/
theorem eventually_run_centralCoherentCutEntropy_retained (U : Refinement)
    {M₀ tol : ℝ} (hM : 0 ≤ M₀) (htol : 0 < tol) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (h : R ≥ A.first) (ε C δ : ℝ) (Q : Plan M A i h d ε C δ),
        Q.uniform U → ε ≤ 1 / 8 → massLevel d R Q.start / R ≤ M₀ →
        ∀ (ρ : State Letters) (v : Fin 3 → Letters.E) (hv : ‖centralIdleVector v‖ = 1),
          Reduced (idleSplit (Fin 3) (Fin 3)).left.pull (Density.pure (centralIdleVector v) hv) ρ →
          ∀ (r : Q.Settings) (V : Run Q r), V.charge ε →
            ∀ (Y : Set ℝ) (last : ℕ),
              (∀ y ∈ Y, 120 ≤ y ∧ y ≤ V.read.last ∧ measuredPrefixLength Q.route y ≤ last) →
              last ≤ Q.timing.slots * Q.timing.rounds →
              ∀ τ : Path Q.timing,
                (∀ m ≤ last,
                  let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
                    (centralInputMatrix Q v)
                  1 - (Wᴴ * W).trace.re ≤ R ^ (-3 / 2 : ℝ)) →
                ∃ ν : State Q.tape.H, Reduced V.read.record.pull ρ ν ∧ ∀ y ∈ Y,
                  let m := measuredPrefixLength Q.route y
                  let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m
                    (centralInputMatrix Q v)
                  ∃ hW : 0 < (Wᴴ * W).trace.re, ∃ H, V.read.d.size ν (Q.tape.through y) H ∧
                    |H - thermalPeakRetainedEntropy Q.timing m τ r (centralInputMatrix Q v) hW| ≤
                      tol * R := by
  let K₀ := M₀ / d.δ * (Real.log (U.bound + 1) + 8 * U.bound) +
    max 0 (Canonical.BH.oldEntropy B.pair F i 120 + 1 / 8) + 3 * Real.log 2
  let K₁ := M₀ / d.δ + d.rate * M₀ ^ 2
  let K := max K₀ K₁
  filter_upwards [eventually_measuredEntropy_normalized_budget K (Real.log 3) htol] with R hbudget
  intro h ε C δ Q hU hε hstart ρ v hv hρ r V hcharge Y last hdates hlast τ hBorn
  have hR : 0 < R := zero_lt_one.trans hbudget.1
  have hη₁ : R ^ (-3 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hbudget.1 (by norm_num)
  have herror : ErrorLE V.read.record.pull (V.inverse.read 0) (R ^ (-3 / 2 : ℝ)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hz, _⟩ := hcharge
    obtain ⟨E, F, hEF, he⟩ := hz
    exact ⟨E, F, hEF, he.trans
      (Real.rpow_le_rpow_of_exponent_le hbudget.1.le (by linarith))⟩
  let X := centralInputMatrix Q v
  have hX : (Xᴴ * X).trace = 1 := centralInputMatrix_trace Q v hv
  have hret (m : ℕ) (hm : m ≤ last) :
      0 < ((selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X)ᴴ *
        selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X).trace.re := by
    linarith only [hBorn m hm, hη₁]
  obtain ⟨ν, hν, hcuts⟩ :=
    run_centralCoherentCutEntropy_retained V ρ v hv hρ hR hη₁.le herror hdates τ hret
  refine ⟨ν, hν, fun y hy => ?_⟩
  obtain ⟨H, hH, hcmp⟩ := hcuts y hy
  let m := measuredPrefixLength Q.route y
  let W := selectedHistoryColumn Q.timing r (historyScoreGridPaths Q.timing m τ) m X
  have hm := (hdates y hy).2.2
  have hq : 0 ≤ 1 - (Wᴴ * W).trace.re := by
    rw [retainedMeasuredEntropy_loss Q.timing hR r (hm.trans hlast) τ X hX]
    exact Finset.sum_nonneg fun π _ => matrixHistoryMass_nonneg Q.timing r π m _
      (Matrix.posSemidef_self_mul_conjTranspose X)
  have hcutRank := (centralCoherentCut_log_rank V y U hU hcharge hbudget.1.le hε hM hstart).trans
    (mul_le_mul_of_nonneg_right (le_max_left K₀ K₁) (by positivity))
  have hbody := bareMeasured_log_rank hbudget.1.le hstart
  have hbodyRank := hbody.2.trans
    ((mul_le_mul_of_nonneg_left
      (show R ^ 2 ≤ R ^ (9 / 4 : ℝ) by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hbudget.1.le (by norm_num))
      (show 0 ≤ K₁ by
        have hδ := d.positive.2.1
        have hr := d.positive.2.2.2.2.2.1
        dsimp only [K₁]
        positivity)).trans
      (mul_le_mul_of_nonneg_right (le_max_right K₀ K₁) (by positivity)))
  exact ⟨hret m hm, H, hH, hcmp.trans (hbudget.2 _ _ _ hcutRank hbody.1 hbodyRank hq (hBorn m hm))⟩

end QG.Scalar.Records
