import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPatch

/-! Hard-shell propagation with the original exterior event. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Witness QG.Approximation
open QG.Canonical QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

open private seed_project_norm seed_project_support
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSeedStep
open private shell_radial_free_supported from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellRadial

theorem ShiftOuterStep.marked {c : Constants} {H C C₀ θ θ' d e : ℝ}
    {U : Unitary completedHilbert completedHilbert}
    (h : ShiftOuterStep c H U e (ShiftOuterHard c C C₀ d θ') (ShiftOuterHard c C C₀ d θ))
    (P : SpinShellObservable Prop)
    (hP : ∀ v, Supported (base c) v (fun _ k σ => P.value k σ) →
      Supported (base c) (U v) (fun _ k σ => P.value k σ)) :
    ShiftOuterStep c H U e
      (fun v => ShiftOuterHard c C C₀ d θ' v ∧ Supported (base c) v (fun _ k σ => P.value k σ))
      (fun v => ShiftOuterHard c C C₀ d θ v ∧ Supported (base c) v (fun _ k σ => P.value k σ)) := by
  intro v hv
  obtain ⟨y, hNorm, hError, hHard, hTT⟩ := h v hv.1
  let D : Set Prop := {True}
  let Q := (P.spectral completedSectors).P D
  have hD : MeasurableSet D := measurableSet_singleton True
  have hTruth (p : Prop) : p ∈ D ↔ p := by simp [D]
  have hUv := hP v hv.2
  have hFixed : Q (U v) = U v := by
    apply completedSectors.ext
    intro n
    filter_upwards [P.event completedSectors D hD (U v) n, hUv n] with k hEvent hSupp
    funext σ
    rw [hEvent σ]
    split_ifs with hIn
    · rfl
    · exact (not_ne_iff.mp (fun hNZ => hIn ((hTruth _).mpr (hSupp σ hNZ)))).symm
  have hMarked : Supported (base c) (Q y) (fun _ k σ => P.value k σ) := by
    intro n
    filter_upwards [P.event completedSectors D hD y n] with k hEvent σ hNZ
    by_contra hOut
    apply hNZ
    change completedSectors.wave n (Q y) k σ = 0
    rw [hEvent σ, ite_eq_right (fun hIn => hOut ((hTruth _).mp hIn))]
  refine ⟨Q y, (seed_project_norm P hD y).trans hNorm, ?_,
    ⟨seed_project_support P hD hHard, hMarked⟩, ?_⟩
  · calc
      ‖U v-Q y‖ = ‖Q (U v-y)‖ := by rw [map_sub, hFixed]
      _ ≤ ‖U v-y‖ := seed_project_norm P hD _
      _ ≤ e*‖v‖ := hError
  · intro I hI hSub p hp
    exact seed_project_support P hD (hTT hI hSub p hp)

private theorem eventually_impulseHardThreshold_ge {C₀ E : ℝ} (hC₀ : 1 ≤ C₀) :
    ∀ᶠ d : ℝ in atTop, E ≤ impulseHardThreshold C₀ d := by
  filter_upwards [eventually_ge_atTop (E*(40*C₀))] with d hd
  exact (le_div_iff₀ (by positivity : 0 < 40*C₀)).mpr hd

theorem ShiftNormalStep.marked {c : Constants} {H E : ℝ}
    {U : ℝ → ℝ → Unitary completedHilbert completedHilbert}
    (h : ShiftNormalStep c H U)
    (hE : ∀ {L t : ℝ}, 1 ≤ L → |t| ≤ 1 → ShiftPreserves c E (U L t)) :
    ShiftMarkedStep c H (fun C d => ShiftExterior c (impulseHardThreshold C d)) U := by
  intro C C₀ θ θ' δ N hC hC₀ hθ hGap hθ' hδ hN
  obtain ⟨_, _, hStep⟩ := h hC hC₀ (le_refl (0:ℝ)) (show 0 < θ/20 by positivity)
    (by linarith) hθ hGap hθ' hδ (le_refl (24/100:ℝ))
    (η := 1/1000) (β := 15/100) (by norm_num) (by norm_num) le_rfl (by norm_num)
  obtain ⟨K, hK, hStep⟩ := hStep hN
  refine ⟨K, hK, ?_⟩
  filter_upwards [hStep, eventually_impulseHardThreshold_ge (E := E) hC₀] with d hStep hThreshold
  intro L t hL ht hLd hShift P hP
  exact (hStep hL ht hLd hShift).2.marked P ((hE hL ht).threshold hThreshold P hP)

theorem ShiftOuterHardPropagation.marked {c : Constants} {H E : ℝ}
    {U : Unitary completedHilbert completedHilbert} (h : ShiftOuterHardPropagation c H U)
    (hE : ShiftPreserves c E U ∧ ShiftPreserves c E U.symm) (s : Bool) :
    ShiftMarkedStep c H (fun C d => ShiftExterior c (impulseHardThreshold C d))
      (fun _ _ => if s then U else U.symm) := by
  intro C C₀ θ θ' δ N hC hC₀ hθ hGap hθ' _ hN
  obtain ⟨K, hK, hStep⟩ := h hC hC₀ hθ hGap hθ' hN
  refine ⟨K, hK, ?_⟩
  filter_upwards [hStep, eventually_impulseHardThreshold_ge (E := E) hC₀] with d hStep hThreshold
  intro L t _ _ _ _ P hP
  cases s
  · exact (hStep false).marked P (hE.2.threshold hThreshold P hP)
  · exact (hStep true).marked P (hE.1.threshold hThreshold P hP)

theorem shiftMarked_wait {c : Constants} {H : ℝ} (F : FactorFamily (elementaryBoundary c))
    {axes : WeightedAxes} {m : ℕ → ℕ} (plan : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert)
    {pack : Packets (finalCut F plan o)} {collision : CollisionData}
    (R : RadialProduct.Data pack collision (registeredFactors F plan o)) (T : ℝ) :
    ShiftMarkedStep c H (fun C d => ShiftExterior c (impulseHardThreshold C d))
      (fun L _ => pulseRadialWait (registeredFactors F plan o) (L*T)) := by
  intro C C₀ θ θ' δ N hC hC₀ hθ hGap hθ' hδ hN
  let x := finalCut F plan o
  let p := 1/δ+1
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hθPos := hθ.trans hGap
  have hρ : (0 : ℝ) < θ'/10 := by positivity
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop |T|,
    shifted_shell_radial_flight R hC hC₀ le_rfl hρ hθPos hθ' hN hp] with d hd hT hFlight
  intro L t hL _ hLd _ P _ v hv
  have hd₀ := zero_lt_one.trans_le hd
  have hTime : |L*T| ≤ d^p := by
    change |L*T| ≤ d^(1/δ+1)
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hL), Real.rpow_add hd₀, Real.rpow_one]
    exact mul_le_mul hLd hT (abs_nonneg _) (Real.rpow_nonneg hd₀.le _)
  have hHard : ShiftOuterHard c C C₀ d θ' (x.F.free (L*T) v) :=
    shell_radial_free_supported (x := x) hv.1 (L*T)
  refine ⟨x.F.free (L*T) v, (free_norm (x := x) (L*T) v).le, ?_,
    ⟨shiftOuterHard_weaken hd hGap.le hHard, shell_radial_free_supported (x := x) hv.2 (L*T)⟩,
    ?_⟩
  · rw [one_mul]
    exact hFlight v (shiftOuterHard_carrier hv.1) (L*T) hTime
  · intro I hI hSub q hq
    exact shell_radial_free_supported (x := x) hq (L*T)

end QG.Scalar.Dynamics.Radiation
