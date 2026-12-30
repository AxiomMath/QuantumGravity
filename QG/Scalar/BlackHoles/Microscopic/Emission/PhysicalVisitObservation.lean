import QG.Scalar.BlackHoles.Microscopic.Emission.PhysicalCutFit

/-! The fitted comparison reads the same registered score and old column. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Opening Live Table Placement Chart Link Sorted)
open scoped Classical NNReal Topology

namespace QG.Scalar.Microscopic.PhysicalCutCenter

open QG.Scalar.Evaporation AutonomousMomentTransport AutonomousScoreLimit TerminalWalkCalibration TerminalWalkScore
open TerminalOldScore (bareEigenvalue)
open MainMassReference MainMassFlight PhysicalThird
open private oldColumnLaw oldAverage_abs_sub_le from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F} {s : IdleLaw.Setting}

local notation "stepAt" => QG.Canonical.BH.IdleLaw.stepAt

/-- The stationary domain belongs to the very opening used by the score. -/
theorem stationaryOpening_domain (A : PhysicalStationaryOpening.Family B) (key : Live B)
    (hM : 0 ≤ key.val.2.1) : StationaryDomain (A.table.atKey key).d :=
  ⟨(A.atKey key).contact.spacing_pos, hM, (A.atKey key).thresholdGap⟩

section Visit

variable (P : Opening B s) (R u y center : ℝ)
  (domain : StationaryDomain P.d) (hinit : P.initial ∈ stationaryUsed P.d)
  (hM : 0 < s.2.1) (hL : 0 < length₂ s) {lo : ℝ} (hlo : 0 < lo)
  (flight : RateBand (mainMassRate P.d F) lo (IdleLaw.mass s P.initial / s.2.1))

local notation "W₀" => visitCut P R u y center domain hinit hM hL hlo flight

/-- The raw registered score takes its threshold in the local fitted
units. The old surprisal and the exact finite center are both retained. -/
theorem visitCut_score_gaussian_error {var : ℝ≥0} {error : ℝ}
    (hG : GaussianComparison (W₀).law var error) (oldSurprisal : ℝ) :
    |QG.Canonical.BH.IdleLaw.score P (stepAt P R u y) P.initial oldSurprisal -
      (1 - cdf (gaussianReal 0 var) (-oldSurprisal / s.2.1 - center))| ≤ error :=
  score_gaussian_error P _ _ hM center hG oldSurprisal

/-- At a registered date the raw observation is the affine image of
the local fitted law, with no change to the path probabilities. -/
theorem visitCut_observedLaw_apply (oldSurprisal : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (observableLaw P.gates (stepAt P R u y) P.initial
      (fun w => centeredScore P.gates (stepAt P R u y) P.initial R₀ 0 w +
        oldSurprisal / R₀) : Measure ℝ).real S =
      ((W₀).law : Measure ℝ).real
        ((fun z : ℝ => s.2.1 / R₀ * (z + center + oldSurprisal / s.2.1)) ⁻¹' S) := by
  have hmap : Measurable (fun z : ℝ => s.2.1 / R₀ * (z + center + oldSurprisal / s.2.1)) :=
    by fun_prop
  change _ = (observableLaw P.gates (stepAt P R u y) P.initial
    (centeredScore P.gates (stepAt P R u y) P.initial s.2.1 center) : Measure ℝ).real _
  rw [observableLaw_apply _ _ _ _ hS, observableLaw_apply _ _ _ _ (hmap hS)]
  congr 1
  ext w
  simp only [mem_preimage]
  rw [visitCut_observedScore P R u y center domain hinit hM hL hlo flight oldSurprisal hR₀ w]
  rfl

end Visit

section OldColumn

variable {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h) (y : ℝ) (key : Live B) (j : Fin (T.atKey key).orient)

local notation "P₀" => T.atKey key
local notation "u₀" => QG.Canonical.BH.origin B.Y i R

/-- The column in the registered bare mixture has the very same affine
description at its evaluated rounded visit. -/
theorem visitCut_oldColumnLaw_apply (center : ℝ)
    (domain : StationaryDomain (P₀).d) (hinit : (P₀).initial ∈ stationaryUsed (P₀).d)
    (hM : 0 < key.val.2.1) (hL : 0 < length₂ key.val) {lo : ℝ} (hlo : 0 < lo)
    (flight : RateBand (mainMassRate (P₀).d F) lo (IdleLaw.mass key.val (P₀).initial / key.val.2.1))
    (hR : 0 < R) {S : Set ℝ} (hS : MeasurableSet S) :
    let W := visitCut P₀ R u₀ y center domain hinit hM hL hlo flight
    (oldColumnLaw Z y key j : Measure ℝ).real S =
      (W.law : Measure ℝ).real
        ((fun z : ℝ => key.val.2.1 / R *
          (z + center - Real.log (bareEigenvalue Z key j) / key.val.2.1)) ⁻¹' S) := by
  simp only [oldColumnLaw]
  simpa only [sub_eq_add_neg, neg_div] using
    visitCut_observedLaw_apply P₀ R u₀ y center domain hinit hM hL hlo flight
      (-Real.log (bareEigenvalue Z key j)) hR hS

end OldColumn

section Mixture

variable {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}

/-- The fitted Gaussian probabilities combine on the original bare
weights at the common date, with each key in its own local mass units. -/
theorem walkProb_localGaussian_error (Z : Sorted N A i h) (y : ℝ)
    (center : Live B → ℝ) (variance : Live B → ℝ≥0) (error : Live B → ℝ)
    (hM : ∀ a ∈ Z.settings, 0 < Z.bareWeight a → 0 < a.val.2.1)
    (hG : ∀ a ∈ Z.settings, 0 < Z.bareWeight a →
      let P := T.atKey a
      let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
      GaussianComparison (observableLaw P.gates n P.initial
        (centeredScore P.gates n P.initial a.val.2.1 (center a))) (variance a) (error a)) :
    |walkProb Z y - oldAverage Z (fun a j => 1 - cdf (gaussianReal 0 (variance a))
      (Real.log (bareEigenvalue Z a j) / a.val.2.1 - center a))| ≤
      oldAverage Z (fun a _ => error a) := by
  change |oldAverage Z (fun a j => thresholdProbability (T.atKey a).gates
    (stepAt (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y)
    (T.atKey a).initial (-Real.log (bareEigenvalue Z a j))) - _| ≤ _
  apply oldAverage_abs_sub_le
  intro a ha hw j
  have he := score_gaussian_error (T.atKey a) _ _ (hM a ha hw) (center a) (hG a ha hw)
    (-Real.log (bareEigenvalue Z a j))
  rw [score_eq_probability, neg_neg] at he
  exact he

end Mixture

end QG.Scalar.Microscopic.PhysicalCutCenter
