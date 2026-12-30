import QG.Scalar.BlackHoles.Microscopic.Emission.MainLastBlockScale

/-! Small-window rate for the original path law in Volume V, “A narrow tie” (`sp:V:narrow`). -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalWalkScore QG.Scalar.Evaporation.TerminalWalkCalibration
open scoped Classical ENNReal NNReal

namespace QG.Scalar.Microscopic.MainPrefix

open MainMassFlight MainMassReference MainWordBlock MainGeometricSmallWindow

/-- At window `M^(1/10)` and block length `⌊M^(4/5)⌋`, the full original
path law has rate `M^(-3/10)` uniformly in every real score shift.
The fixed interior margin pays for the last block's debits once the mass
is large enough. -/
theorem eventually_mainLastBlockWindow (F : Barrier) (modes : Finset ModeIndex)
    (xlo xhi a H ρ rateMax K Y E error : ℝ) (hxlo : 0 < xlo) (hxhi : xlo ≤ xhi)
    (ha : 0 < a) (hH : a ≤ H) (hρ : 0 < ρ) (hrate : ρ ≤ rateMax) (hK : 0 ≤ K)
    (hY : 0 < Y) (hE : 0 ≤ E) (herror : 0 < error) :
    ∃ (M₀ K' : ℝ), 0 < K' ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        a ≤ d.low → d.high ≤ H → xlo ≤ d.x₀ → ρ ≤ d.rate → d.rate ≤ rateMax →
        d.list ⊆ modes → (d.list.card : ℝ) ≤ K → 2 * (2 * Real.pi / length₂ s) ≤ d.high - d.low →
        ∀ (g : Gates F d) (k m : ℕ),
          IdleLaw.mass s m ≤ 2 * s.2.1 → IdleLaw.mass s m / s.2.1 ≤ xhi →
          ∀ {lo : ℝ} (flight : RateBand (mainMassRate d F) lo (IdleLaw.mass s m / s.2.1)),
            flight.eulerConstant ≤ E → d.x₀ + 2 * error ≤ lo →
            (k : ℝ) * physicalStep s ≤ Y → (k : ℝ) * physicalStep s ≤ flight.duration →
            ∀ shift : ℝ,
              let M := s.2.1
              let n := ⌊M ^ (4 / 5 : ℝ)⌋₊
              let width := 2 * M ^ (1 / 10 : ℝ) + 10
              scoreWindowMass g (n + k) m shift width ≤ ENNReal.ofReal (K' * M ^ (-3 / 10 : ℝ)) := by
  obtain ⟨M₀, C, A, B, μlo, μhi, slope, hC, hA, hB, _, hslope, hwindow⟩ :=
    eventually_mainFlightCutScoreWindow F modes xlo xhi a H ρ rateMax K Y E error 1
      hxlo hxhi ha hH hρ hrate hK hY hE herror
  obtain ⟨K', hK', hscale⟩ := eventually_lastBlockScale A B H C rateMax slope
    (atomConstant μlo μhi) error hA hB (ha.le.trans hH) hC.le (hρ.le.trans hrate)
    hslope (by unfold atomConstant; positivity) herror
  obtain ⟨Ms, hMs⟩ := eventually_atTop.1 (hscale.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max M₀ Ms, K', hK', ?_⟩
  intro s hmass d hlow hhigh hx hr hrate' hmodes hcard hwidth g k m hentry hxhi' lo flight hflight hlo hk hduration shift
  let M := s.2.1
  let n := ⌊M ^ (4 / 5 : ℝ)⌋₊
  let width := 2 * M ^ (1 / 10 : ℝ) + 10
  let δ := (n : ℝ) * (2 * A + B * n) * (length₂ s ^ 2 / M ^ 2)
  let W := width + δ + d.rate * ((n : ℝ) * (H * C * length₂ s / M)) ^ 2 + Real.log 2
  obtain ⟨⟨hn, hreserve, hscalar⟩, hM⟩ := hMs M ((le_max_right _ _).trans hmass)
  have hlo' : d.x₀ + error + (n : ℝ) * (H * C * physicalStep s) ≤ lo := by
    change (n : ℝ) * (H * C * physicalStep s) ≤ error at hreserve
    linarith only [hlo, hreserve]
  have hw : 0 ≤ width := by dsimp only [width]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hdRate : 0 ≤ d.rate := hρ.le.trans hr
  have hW : 0 ≤ W := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    dsimp only [W]
    positivity
  have hAtom : 0 ≤ atomConstant μlo μhi := by unfold atomConstant; positivity
  have hexp : 0 ≤ Real.exp δ - 1 := sub_nonneg.mpr (Real.one_le_exp hδ)
  have hclip : 0 ≤ (n : ℝ) * (11 * Real.exp (-4 * length₂ s)) := by positivity
  have hz : 0 ≤ (2 * W / slope + 1) * (atomConstant μlo μhi / Real.sqrt (n : ℝ)) := by positivity
  have h := hwindow ((le_max_left _ _).trans hmass) d hlow hhigh hx hr hrate' hmodes hcard
    hwidth g k n m hn hentry hxhi' flight hflight hlo' hk hduration width shift hw
  change scoreWindowMass g (n + k) m shift width ≤ _
  refine h.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add hz hexp, ← ENNReal.ofReal_add (add_nonneg hz hexp) hclip,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hz hexp) hclip)
      (Real.rpow_nonneg (zero_le_one.trans hM) _)]
  exact ENNReal.ofReal_le_ofReal (hscalar d.rate hrate')

section OldScore

open QG.Canonical.BH.IdleLaw
open QG.Scalar.Evaporation.TerminalOldScore (bareEigenvalue)
open private oldColumnLaw walkScoreMeasure_apply from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWalkCalibration

variable {F : Barrier} {c : Constants} {x : Realized c} {f : Factors x} {v : Field x}
  {J : ℝ} {B : QG.Canonical.BH.System v f J F}
  {i : Bool} {R : ℝ} {r₀ : Radius} {p : Body.Calibration r₀}
  {Y : Body.Assignment f p} {T : Table B} {D : Placement Y T}
  {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first} {L : Chart D} {N : Link D L}
  (Z : Sorted N A i h)

/-- The literal shifted mixture preserves the same exact closed event on each original
path, at the original cut and bare old eigenvalue. -/
theorem walkScoreMeasure_window_eq_oldAverage (y : ℝ) (hR : 0 < R) (width : ℝ) :
    (walkScoreMeasure Z y).real (Icc (-width / R) (width / R)) =
      oldAverage Z (fun a j =>
        let P := T.atKey a
        let n := stepAt P R (QG.Canonical.BH.origin B.Y i R) y
        (scoreWindowMass P.gates n P.initial (-Real.log (bareEigenvalue Z a j)) width).toReal) := by
  rw [walkScoreMeasure_apply]
  congr 1
  funext a j
  unfold oldColumnLaw
  dsimp only
  simpa only [neg_neg] using observableLaw_shift_window_eq (T.atKey a).gates
    (stepAt (T.atKey a) R (QG.Canonical.BH.origin B.Y i R) y)
    (T.atKey a).initial hR (-Real.log (bareEigenvalue Z a j)) width

end OldScore

end QG.Scalar.Microscopic.MainPrefix
