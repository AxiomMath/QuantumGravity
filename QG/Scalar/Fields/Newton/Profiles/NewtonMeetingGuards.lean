import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingSeries
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayVisible

/-! The input, the masked output and the visible subtraction are
supported on the same guarded bands of every meeting dyad. -/

open Filter Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering Canonical.RadialDelay
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourBand newtonColourVisible newtonLocalVacuum NewtonHitSupport)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

/-- The scale used to select F is arbitrary among meeting dyads. The
two guards and the near-band count are read at the tested dyad. -/
theorem newton_meeting_guards {c : Constants} {N q j₀ visible : ℕ} {ε Ec δ a : ℝ} {W : Windows}
    {cube : WickVertexCubeFamily N} (Z : Choice c cube q ε j₀ W)
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → ℕ → Op completedHilbert}
    (hU : NewtonColourWindows cube (ramp c) (profile c) Z.window U)
    (masks : ∀ j i, NewtonColourMask c (B j i))
    (profiles : NewtonColourProfiles Z.window W Ec δ a B)
    {H K : Bool → ℕ → ℕ → Op completedHilbert}
    (masked : ∀ b j, NewtonColourAt Z.window U (B j) (newtonRawKeep Z.window.d b j)
      (fun m => H b m j))
    (spectators : ∀ b, QG.Scalar.Laboratory.NewtonRaySpectators c visible (K b))
    {C : ℝ} (hC : 0 ≤ C) (hidden : ∀ b, Hidden c visible (K b) C)
    {stage : ℕ → ℕ} (growth : Tendsto stage atTop atTop) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ d : ℝ in atTop, ∀ j j' : ℕ,
      (d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) →
      (d/8 ≤ c.mass * r j' ∧ c.mass * r j' ≤ 8*d) →
      ∀ (b : Bool) {k : ℕ}, k % 2 = (if b then 1 else 0) →
        c.length * (6/(2:ℝ)^(k*k)) ≤ (Real.sqrt (8*d/c.mass))⁻¹ →
        (r j)^(2/3:ℝ) ≤ (2:ℝ)^(k*k) → (r j')^(2/3:ℝ) ≤ (2:ℝ)^(k*k) →
      ∀ {n m : ℕ} {v : completedHilbert.E}, n ≤ m → (n:ℝ)+1 ≤ A*d^2 →
        finiteCount (base c) n v →
        (base c).F.energy.P (newtonColourBand d 3) v = v → newtonLocalVacuum k v = v →
        let F := H b m j'
        let T := newtonColourVisible c visible stage (K b) d m
        let P := outerSubtractionProjection completedSectors c visible (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
        let M := middle c visible stage j
        H b m j v = F v ∧ P v = v ∧ M v = v ∧ P (F v) = F v ∧ M (F v) = F v ∧
          P (T v) = T v ∧ M (T v) = T v ∧
          NewtonHitSupport c j v ∧ NewtonHitSupport c j (F v) ∧ NewtonHitSupport c j (T v) := by
  have common := eventually_all.mpr fun b =>
    QG.Scalar.Laboratory.newton_ray_visible_rows c visible (K b) (spectators b) hC (hidden b) growth hA
  filter_upwards [eventually_gt_atTop (0:ℝ),QG.Scalar.Laboratory.newton_ray_guard c visible growth hA,
    QG.Scalar.Laboratory.newton_hit_support c visible growth hA,common,
    newton_meeting_series Z hU masks profiles masked hA]
    with d hd guard hit visibleStep series
  simp only [neg_div] at guard visibleStep
  intro j j' hj hj' b k hk hCap hs hs' n m v hnm hn hv hBand hVac F T P M
  have soft {w : completedHilbert.E} (hw : newtonLocalVacuum k w = w) :
      ∀ l, ∀ᵐ u ∂volume, completedSectors.wave l w u ≠ 0 →
        ∀ i, frequency c (u i) ≤ (Real.sqrt (8*d/c.mass))⁻¹ := by
    intro l
    filter_upwards [(QG.Scalar.Laboratory.newton_ray_vacuum_iff _ _).mp hw l] with u hu hne i
    exact (mul_le_mul_of_nonneg_left (hu hne i) (Real.sqrt_nonneg _)).trans hCap
  let E : Spectrum completedHilbert := (base c).F.energy
  have widen {w : completedHilbert.E} {e : ℝ} (he : e ≤ 10)
      (hw : E.P (newtonColourBand d e) w = w) : E.P (newtonColourBand d 10) w = w :=
    (congrArg (E.P (newtonColourBand d 10)) hw.symm).trans
      ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
        (QG.Scalar.Laboratory.newton_colour_mono hd he) w).trans hw)
  have hN := (le_add_of_nonneg_right zero_le_one).trans hn
  have hNext : ((n+1 : ℕ) : ℝ) ≤ A*d^2 := by simpa only [Nat.cast_add, Nat.cast_one] using hn
  obtain ⟨hEq,hRise,hF,hV⟩ := series j' j hj' hj b hk hCap hs' hs hn hv hBand hVac hnm
  have input := widen (by norm_num : (3:ℝ) ≤ 10) hBand
  have output := widen (by norm_num : (4:ℝ) ≤ 10) hF
  obtain ⟨hP,hM⟩ := guard j hj hN hv input (soft hVac)
  obtain ⟨hPF,hMF⟩ := guard j hj hNext hRise output (soft hV)
  obtain ⟨hPT,hMT,hT⟩ := visibleStep b j hj hnm hN hv hBand (soft hVac)
  exact ⟨hEq.symm,hP,hM,hPF,hMF,hPT,hMT,hit j hj hN hv input (soft hVac),
    hit j hj hNext hRise output (soft hV),hT⟩

end QG.Scalar.Fields
