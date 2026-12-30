import QG.Scalar.BlackHoles.Records.Histories.ComparisonClock

/-! Simultaneous complete clock error on every reduction of the actual
final tape, using one physical-to-averaged comparison. -/

noncomputable section
open Filter
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness
open Canonical.BH.Driven
open Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable {t : Schedule F d R s₀} {L : Route t} {P : Tape}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F}
variable {i : Bool} {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {η δ : ℝ}
variable {a : Load A i h d s₀ η δ} {D₀ : Receiver t L P} {z : Draw t}

theorem offsetAverage_unique (I : GuideComparison a D₀ z) (ξ : Dial R)
    {C D : Channel Letters P.H} (hC : offsetAverage I ξ C.pull) (hD : offsetAverage I ξ D.pull) :
    C = D := by
  apply channel_eq_of_pull_eq
  intro T
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [offsetAverage_dialEntry a D₀ I ξ hC, offsetAverage_dialEntry a D₀ I ξ hD]

private theorem clock_error_mono {H K : Hilbert} {Φ Ψ : Pull H K} {a b : ℝ}
    (he : ErrorLE Φ Ψ a) (hab : a ≤ b) : ErrorLE Φ Ψ b := by
  obtain ⟨C, D, hp, he⟩ := he
  exact ⟨C, D, hp, he.trans hab⟩

/-- The same averaged channel compares to the unshifted array on the full
physical record and every prefix. The rounded admission supplies the
uniform starting-level budget. The physical error and centered fourth
moment remain hypotheses of the run. -/
theorem eventually_run_clock_error {b : Radius} (hb : QG.Canonical.BareSource.Calibration B b)
    {p : Body.Calibration b} (M : Body.Assignment f p) (A : Canonical.BH.Occupation B)
    (d : Mesh) {η ε' : ℝ} (hη : 0 ≤ η) (hε' : 2 * η < ε') :
    ∀ᶠ R : ℝ in atTop,
      ∀ (i : Bool) (h : R ≥ A.first) (C δ : ℝ) (Q : Plan M A i h d η C δ)
        (z : Q.Settings) (V : Run Q z) (X : Channel Letters Q.tape.H),
        Window Q.radiation η → offsetAverage V.inverse V.engine.dial X.pull →
        ErrorLE V.read.record.pull X.pull (R ^ (-17 / 8 + η)) →
        (∀ v : Letters.E, ‖v‖ = 1 → comparisonCellFourth Q.load v ≤ (R ^ η) ^ 2) →
        ErrorLE V.read.record.pull (V.inverse.read 0) (R ^ (-15 / 8 + ε')) ∧
          ∀ S : Q.tape.Part, ErrorLE (V.read.record.pull ∘ V.read.d.read S)
            (V.inverse.read 0 ∘ V.read.d.read S) (R ^ (-15 / 8 + ε')) := by
  obtain ⟨D, hD, hstart⟩ := eventually_startLevel_budget B hb d
  let Δ := 1 / 4 + ε' - η
  have hΔ : 0 < Δ := by dsimp [Δ]; linarith
  have hlarge := (tendsto_rpow_atTop hΔ).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [hstart, eventually_guideWidth_gap d, eventually_ge_atTop (1 : ℝ),
    eventually_comparison_clock_budget d hD.le hη hε', hlarge] with R hs hg hR hr hlarge
  intro i h C δ Q z V X W hX hPhys hCell
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hs' : (Q.start : ℝ) ≤ D * R ^ 2 := by
    have hh := hs i
    rw [← Q.load.rounded] at hh
    linarith
  obtain ⟨Y, hY, hzero⟩ :=
    guideComparison_clock_error V.inverse W hg V.engine.dial (Real.rpow_nonneg hR₀.le η) hCell
  have he : X = Y := offsetAverage_unique V.inverse V.engine.dial hX hY
  subst Y
  have h1 : R ^ (-17 / 8 + η) ≤ R ^ (-15 / 8 + ε') / 2 := by
    have hc := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hR₀.le (-17 / 8 + η))
    rw [← Real.rpow_add hR₀] at hc
    have hq : Δ + (-17 / 8 + η) = -15 / 8 + ε' := by dsimp [Δ]; ring
    rw [hq] at hc
    linarith
  have h2 := hr Q.start (R ^ η) hs' le_rfl
  dsimp only at h2
  have hfull : ErrorLE V.read.record.pull (V.inverse.read 0) (R ^ (-15 / 8 + ε')) :=
    clock_error_mono (ErrorLE_triangle hPhys hzero) ((add_le_add h1 h2).trans_eq (by ring))
  exact ⟨hfull, error_all_cuts V.read.d hfull⟩

end QG.Scalar.Records
