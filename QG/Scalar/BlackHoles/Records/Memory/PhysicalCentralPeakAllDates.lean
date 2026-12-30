import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralPeakLocalization

/-! Exact attainment and localization over the full installed tape calendar. -/

noncomputable section
open Filter Set
open scoped Classical ComplexOrder InnerProductSpace Matrix Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch
open QG.Canonical.BH.Page (curve pageDate)

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε δ C : ℝ} {Q : Plan M A i h d ε C δ} {r : Q.Settings}

/-- Only the measured upper comparison on pre-admission cuts is needed.
Its state is any reduction of the same original input on this run. -/
def CentralEarlyEntropyUpper (V : Run Q r) (ρ : State Letters) (tol : ℝ) : Prop :=
  ∀ (ν : State Q.tape.H), Reduced V.read.record.pull ρ ν →
    ∀ y ∈ Ico 0 120, y ≤ V.read.last →
      ∃ H, V.read.d.size ν (Q.tape.through y) H ∧ H / R ^ 2 ≤ curve B.pair F i y + tol

/-- The unconditional cut clause of the canonical measured contract
supplies the early comparison on the original state of the same run. -/
theorem centralEarlyEntropyUpper_of_allCuts (V : Run Q r) (ρ : State Letters) {η tol : ℝ}
    (hη : η ≤ tol) (hcuts : QG.Canonical.BH.Page.allCuts B.pair F i V.read R η) :
    CentralEarlyEntropyUpper V ρ tol := by
  intro ν hν y hy hlast
  obtain ⟨ν₀, hν₀, hall⟩ := hcuts.2 ρ
  obtain ⟨H, _, hH, _, herr, _⟩ := hall y ⟨hy.1, hlast⟩
  obtain ⟨σ, hσ, hs⟩ := hH
  refine ⟨H, ⟨σ, ?_, hs⟩, ?_⟩
  · intro T
    calc
      _ = ν₀.read (V.read.d.read (Q.tape.through y) T) := hσ T
      _ = _ := (hν₀ _).trans (hν _).symm
  · linarith only [(abs_le.mp herr).2, hη]

set_option maxHeartbeats 1000000 in
/-- Given the early upper comparison on the same charged runs, the record
has an exact maximizing cut. Every canonical near maximum occurs on a
live prefix near the canonical Page date. The probability remains the
single live and post-live event bound. -/
theorem eventually_centralPeakAllDates (U : Refinement)
    {M₀ B₀ Y μ η margin q fail radius ξ : ℝ}
    (hM : d.θ ≤ M₀) (hB : 0 < B₀) (hpage : 120 < pageDate B.pair F i)
    (hY : pageDate B.pair F i < Y) (hμ : 0 ≤ μ) (hη : 0 < η)
    (hmargin : η < margin) (hθcap : d.θ < μ - margin) (hq : 0 < q)
    (hfail : 0 < fail) (hradius : 0 < radius)
    (htailGap : d.rate * μ ^ 2 + q * (d.rate * M₀ ^ 2) < curve B.pair F i (pageDate B.pair F i)) :
    ∃ tol > 0, ∀ᶠ R : ℝ in atTop,
      ∀ (h : R ≥ A.first) (ε C δ : ℝ) (Q : Plan M A i h d ε C δ),
        Q.uniform U → ε ≤ 1 / 8 → massLevel d R Q.start / R ≤ M₀ →
        (Q.timing.rounds : ℝ) ≤ B₀ * R ^ 2 → Y ≤ Q.timing.endDate →
        let k := thermalFinalPrefix Q.timing
        ∀ {I : Type} [Fintype I] (v : I → Fin 3 → Letters.E)
          (hv : ∀ a, ‖centralIdleVector (v a)‖ = 1),
          let spectrum (a : I) :=
            (Matrix.posSemidef_conjTranspose_mul_self (centralInputMatrix Q (v a))).isHermitian.eigenvalues
          (∀ a m, m ≤ k → |thermalPeakNumericalEntropy Q.timing m (spectrum a) / R ^ 2 -
            curve B.pair F i (thermalPrefixDate Q.timing m)| ≤ tol) →
          1 - (Fintype.card I : ℝ) * (fail + η / q) ≤
            probabilityOf (fun r : Q.Settings => ∀ a (ρ : State Letters),
              Reduced (idleSplit (Fin 3) (Fin 3)).left.pull
                (Density.pure (centralIdleVector (v a)) (hv a)) ρ →
              ∀ (V : Run Q r), V.charge ε → CentralEarlyEntropyUpper V ρ tol →
                ∃ ν : State Q.tape.H, Reduced V.read.record.pull ρ ν ∧
                  (∃ y, ScalarModel.BH.Page.peak V.read.d ν V.read.last y 0) ∧
                  (∀ y, ScalarModel.BH.Page.peak V.read.d ν V.read.last y (ξ * R) →
                    120 ≤ y ∧ measuredPrefixLength Q.route y < k ∧ |y - pageDate B.pair F i| < radius)) := by
  let page := pageDate B.pair F i
  obtain ⟨gap, hgap, hearly⟩ := curve_gap B.pair F i (QG.Scalar.Barriers.alpha_pos F)
    (QG.Scalar.Barriers.sigmaRate_pos F) (sub_pos.mpr hpage)
  let cap := gap / 8
  have hcap : 0 < cap := by dsimp only [cap]; positivity
  obtain ⟨tol, htol, htcap, hmain⟩ := eventually_centralPeakLocalization
    (M := M) (A := A) (i := i) U hM hB hpage hY hμ hη hmargin hθcap hq hfail hradius hcap
    (ξ := ξ) htailGap
  have hloss : Tendsto (fun R : ℝ => ξ / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨tol, htol, ?_⟩
  filter_upwards [hmain, eventually_gt_atTop (0 : ℝ), hloss.eventually_lt_const hcap]
    with R hmain hR hloss
  intro h ε C δ Q hU hε hstart hround hend k I _ v hv spectrum hprofile
  obtain ⟨u, _, hprob⟩ := hmain h ε C δ Q hU hε hstart hround hend v hv hprofile
  refine hprob.trans (probabilityOf_mono ?_)
  intro r hr a ρ hρ V hc hEarly
  obtain ⟨ν, hν, hy₀, hsize, ⟨H₀, hH₀, hH₀lo⟩, _, hloc⟩ := hr a ρ hρ V hc
  let y₀ := Q.route.recv u / R ^ 3
  have hall (y : ℝ) (hy : y ∈ Icc 0 V.read.last) :
      ∃ H, V.read.d.size ν (Q.tape.through y) H := by
    by_cases hdate : 120 ≤ y
    · exact hsize y ⟨hdate, hy.2⟩
    · obtain ⟨H, hH, _⟩ := hEarly ν hν y ⟨hy.1, lt_of_not_ge hdate⟩ hy.2
      exact ⟨H, hH⟩
  refine ⟨ν, hν, peak_exists V.read.d ν V.read.last V.read.latest.1.le hall, fun y hp => ?_⟩
  have hy : 120 ≤ y := by
    by_contra! hlt
    obtain ⟨H, hH, hHup⟩ := hEarly ν hν y ⟨hp.2.1.1, hlt⟩ hp.2.1.2
    have hearlyGap := hearly y (show page - 120 ≤ |y - page| by
      rw [abs_of_neg (sub_neg.mpr (hlt.trans hpage))]
      linarith only [hlt])
    have hpay : (curve B.pair F i y + tol) * R ^ 2 + ξ * R < H₀ := by
      have hR₂ := sq_pos_of_pos hR
      apply (div_lt_div_iff_of_pos_right hR₂).mp
      rw [add_div, mul_div_cancel_right₀ _ hR₂.ne',
        show (ξ * R) / R ^ 2 = ξ / R by field_simp [hR.ne']]
      dsimp only [cap] at htcap hloss
      linarith only [hearlyGap, hH₀lo, htcap, hloss, hgap]
    have hy₀' : y₀ ∈ Icc 0 V.read.last := ⟨(by norm_num : (0 : ℝ) ≤ 120).trans hy₀.1, hy₀.2⟩
    exact centralPostLive_peak_excluded V hR hy₀' hH hH₀ hHup hpay hp
  exact ⟨hy, hloc y hy hp⟩

end QG.Scalar.Records
