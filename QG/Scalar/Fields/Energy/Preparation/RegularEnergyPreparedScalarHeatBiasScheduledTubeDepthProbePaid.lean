import QG.Scalar.Fields.Energy.Preparation.RegularActivationBandSchedule
import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeDepthProbeSchedule

/-! Pay the selected-depth probe bank on the actual activation slabs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Canonical.BH (native)
open QG.Canonical.ClockMargins (referencePath)
open QG.Scalar.Geometry
open QG.Scalar.Integration
open private depth_four_le from QG.Scalar.Integration.Operations.ScheduledReferenceActivation
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification

namespace RegularHeatScheduledTubeDepthProbeBudget

variable {J : ℝ} {a : QG.Canonical.BH.Pair J} {base : Schedule} {T : Stage base 0}
  {m : ℕ}

/-- A template for computing the finite-depth cutoff and quotient
derivative prices before the schedule is selected. -/
def template (P : RegularHeatScheduledTubeDepthProbeBudget a T m) : Stage base 0 :=
  stageWithNativeProbes T T P.probe P.edgePositive P.probes

/-- The bank, edge and cutoff of an installed stage are the chosen data
at its clock depth. -/
def stageMatches (P : RegularHeatScheduledTubeDepthProbeBudget a T m)
    {s : Schedule} {j : ℕ} (S : Stage s j) : Prop :=
  S.count = P.template.count ∧ HEq S.probe P.template.probe ∧
    S.edge = P.template.edge ∧ S.cutoff = P.template.cutoff

theorem template_matches (P : RegularHeatScheduledTubeDepthProbeBudget a T m) :
    P.stageMatches P.template :=
  ⟨rfl, HEq.rfl, rfl, rfl⟩

private theorem probePower_eq_of_heq {n n' : ℕ} {p : Fin n → Amp} {q : Fin n' → Amp}
    (h : n = n') (hp : HEq p q) : probePower p = probePower q := by
  subst n'
  rw [eq_of_heq hp]

theorem matches_probePower (P : RegularHeatScheduledTubeDepthProbeBudget a T m)
    {s : Schedule} {j : ℕ} {S : Stage s j} (h : P.stageMatches S) :
    probePower S.probe = probePower P.probe :=
  probePower_eq_of_heq h.1 h.2.1

theorem matches_weight (P : RegularHeatScheduledTubeDepthProbeBudget a T m)
    {s : Schedule} {j : ℕ} {S : Stage s j} (h : P.stageMatches S) (u : Amp) :
    weight S.probe S.cutoff u = weight P.probe P.cutoff u := by
  unfold QG.Canonical.BH.FractionSymbol.weight
  rw [h.2.2.2, P.matches_probePower h]
  rfl

end RegularHeatScheduledTubeDepthProbeBudget

/-- Select the annular banks and pay their aperture constants and any
additional nonnegative finite-depth prices on the common clock schedule.
The actual stage uses its own depth template. The native reference and
its tapered version both have the factor-four margin at the origin. -/
theorem regularHeatScheduledTube_exists_paid_depth_probe_rows {J : ℝ}
    (a : QG.Canonical.BH.Pair J) (base : Schedule) (A : ScheduleInputs) (T : Stage base 0)
    (extra : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a T m → ℝ)
    (hExtra : ∀ m P, 0 ≤ extra m P) :
    ∃ (F : ∀ m, RegularHeatScheduledTubeDepthProbeBudget a T m)
      (W : ℕ → ℝ) (hW : ∀ n, 0 ≤ W n)
      (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n)
      (C : StageSchedule ((A.withFixedCost W hW).withFixedCost B hB)) (p : ℕ → ℕ)
      (hStart : ∀ n, C.start n = r (p n)) (hGap : ∀ n, p n + 12 ≤ p (n + 1)),
      (∀ m, (F m).fixedCost ≤ W m ∧ extra m (F m) ≤ W m) ∧
      let s := C.installedDyadicClockSchedule base (C.dyadicDepth_spacing p hStart hGap).1
      (∀ᶠ j in atTop,
        ReferenceActivationCost a s 10 j (min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
        W (s.m j) ≤ min (r j ^ ScheduleInputs.exponent (s.m j)) (2 * s.band j)) ∧
      ∀ (S : ∀ j, Stage s j),
        (∀ᶠ j in atTop, (F (s.m j)).stageMatches (S j)) →
        ∀ᶠ j in atTop,
          let P := F (s.m j)
          P.d⁻¹ ≤ 2 * s.band j ∧ P.K ≤ 2 * s.band j ∧
          ∀ R, active R j → ∀ i : Bool, ∀ t ∈ Icc 0 (2 * activation s R / R),
            let v := native R j (referencePath a i t)
            (a.ref i).evolution.launch 8 + t ∈ regularHeatScheduledTubeSlab a (s.m j) i ∧
            4 * (S j).edge ≤ probePower (S j).probe v ∧
            4 * (S j).edge ≤ probePower (S j).probe (weightedAmp v (fun k => (S j).taper ‖k‖)) ∧
            ∀ u : Amp, Amplitude u →
              lpNorm (fun k => u k sc - v k sc) 2 volume < P.d →
                regularHeatScheduledTubeProbeRow (S j).probe (S j).cutoff u v P.H P.l P.K := by
  let F (m : ℕ) := Classical.choice (regularHeatScheduledTube_exists_depth_probes a T m)
  let W (m : ℕ) := max (F m).fixedCost (extra m (F m))
  have hW (m : ℕ) : 0 ≤ W m := (hExtra m (F m)).trans (le_max_right _ _)
  obtain ⟨B, hB, C, p, hStart, hGap, hPaid⟩ :=
    exists_paidRegularActivationSchedule a base A W hW
  let steps := C.dyadicDepth_spacing p hStart hGap
  let s := C.installedDyadicClockSchedule base steps.1
  refine ⟨F, W, hW, B, hB, C, p, hStart, hGap, fun _ => ⟨le_max_left _ _, le_max_right _ _⟩,
    hPaid, ?_⟩
  intro S hMatch
  filter_upwards [hPaid, hMatch] with j hPaid hMatch
  let P := F (s.m j)
  change P.d⁻¹ ≤ 2 * s.band j ∧ P.K ≤ 2 * s.band j ∧ _
  have hCap : P.fixedCost ≤ 2 * s.band j :=
    (le_max_left _ _).trans (hPaid.2.trans (min_le_right _ _))
  obtain ⟨_, hOuter, hd, _, _, hK, _⟩ := P.fixedCost_bounds
  refine ⟨hd.trans hCap, hK.trans hCap, ?_⟩
  intro R hR i t ht v
  have hHeight : s.h (j + 4) ≤ max 100 (s.m j + 1 : ℝ) := by
    apply max_le_max le_rfl
    exact_mod_cast (depth_four_le steps.1 steps.2 j)
  let τ := (a.ref i).evolution.launch 8 + t
  have hτ : τ ∈ regularHeatScheduledTubeSlab a (s.m j) i :=
    ⟨le_add_of_nonneg_right ht.1, add_le_add_right
      (ht.2.trans ((activation_relative_le_fourth s hR).trans
        (mul_le_mul_of_nonneg_left hHeight (by norm_num)))) _⟩
  have hL := active_ratio R j hR
  have hPower : 4 * P.edge ≤ probePower P.probe v := P.power i τ hτ _ hL
  have hEdge : (S j).edge = P.edge := hMatch.2.2.1
  have hBank := P.matches_probePower hMatch
  refine ⟨hτ, ?_, ?_, fun u hu hNear => ?_⟩
  · rw [hEdge, hBank]
    exact hPower
  · rw [hEdge, hBank, P.power_taper_eq (S j) (hOuter.trans hCap)]
    exact hPower
  · change regularHeatScheduledTubeProbeRow (S j).probe (S j).cutoff u v P.H P.l P.K
    have h : regularHeatScheduledTubeProbeRow P.probe P.cutoff u v P.H P.l P.K :=
      P.margin i τ hτ _ hL u hu hNear
    unfold regularHeatScheduledTubeProbeRow QG.Canonical.BH.FractionSymbol.centre normalization at h ⊢
    rw [P.matches_weight hMatch u]
    exact h

end QG.Scalar.Fields
