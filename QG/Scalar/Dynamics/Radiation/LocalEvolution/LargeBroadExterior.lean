import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts
import QG.Scalar.Scattering.UpperClock.Operators.UpperActiveCarrier

/-! The exterior tests are finite intersections of additive spectral events. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Recognition Fields QG.Spectral
open Canonical.RadialDelay (legEnergy)
open Scattering.RadialRegistration (base)
open private broad_wave_mask_of_event from QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadWaveCuts
open private response_projection_contract from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

/-- The leg ceiling, exterior energy and frequency floors, and exterior
grid constraints on a shell. -/
def BroadExterior (c : Constants) (l d q u : ℝ) (I : Finset (Set ℝ)) (m : ℕ)
    (k : Shell m) : Prop :=
  (∀ i, c.hbar * ‖k i‖ ≤ l^(-(53/100) : ℝ)) ∧
  199*d/200 ≤ (∑ i, if (l^2)⁻¹ ≤ c.hbar*‖k i‖ then c.hbar*‖k i‖ else 0) ∧
  10*q < (∑ i, if (l^2)⁻¹ ≤ c.hbar*‖k i‖ then frequency c (k i)^2 else 0) ∧
  (∀ V ∈ I, (∑ i, if (l^2)⁻¹ ≤ c.hbar*‖k i‖ then V.indicator id (legEnergy c (l • k i))
    else 0) ≤ u)

private def commutesWithExteriorEvents (c : Constants) (l : ℝ) (S : Op completedHilbert) : Prop :=
  ∀ (B : ShellObservable ℝ) (g : Space3 → ℝ),
    (∀ {n : ℕ} (k : Shell n), B.value n k = ∑ i, g (k i)) →
    (∀ p, c.hbar*‖p‖ < (l^2)⁻¹ → g p = 0) →
    ∀ V : Set ℝ, MeasurableSet V → Commute S ((B.spectral completedSectors).P V)

private def ExteriorMask (c : Constants) (l : ℝ) (test : ∀ m, Shell m → Prop) : Prop :=
  ∃ P : Op completedHilbert, BroadWaveMask test P ∧
    ∀ S : Op completedHilbert, commutesWithExteriorEvents c l S → Commute S P

private theorem exterior_mask_event (c : Constants) (l : ℝ) (g : Space3 → ℝ)
    (hg : Measurable g) (hZero : ∀ p, c.hbar*‖p‖ < (l^2)⁻¹ → g p = 0)
    {V : Set ℝ} (hV : MeasurableSet V) {test : ∀ m, Shell m → Prop}
    (hTest : ∀ m (k : Shell m), (∑ i, g (k i)) ∈ V ↔ test m k) : ExteriorMask c l test := by
  let B := sharpAdditiveObservable g hg
  let P := (B.spectral completedSectors).P V
  refine ⟨P, broad_wave_mask_of_event (response_projection_contract (x := base c) _ hV) ?_,
    fun S hS => hS B g (fun _ => rfl) hZero V hV⟩
  intro u m
  filter_upwards [B.spectral_event completedSectors V hV m u] with k hk
  change completedSectors.wave m (P u) k =
    (if (∑ i, g (k i)) ∈ V then completedSectors.wave m u k else 0) at hk
  rwa [hTest m k] at hk

private theorem ExteriorMask.and {c : Constants} {l : ℝ} {a b : ∀ m, Shell m → Prop}
    (ha : ExteriorMask c l a) (hb : ExteriorMask c l b) :
    ExteriorMask c l (fun m k => a m k ∧ b m k) := by
  obtain ⟨P, hP, hCP⟩ := ha
  obtain ⟨Q, hQ, hCQ⟩ := hb
  refine ⟨P * Q, ⟨fun u => (hP.1 (Q u)).trans (hQ.1 u), fun u m => ?_⟩,
    fun S hS => (hCP S hS).mul_right (hCQ S hS)⟩
  filter_upwards [hP.2 (Q u) m, hQ.2 u m] with k hp hq
  change ((a m k ∧ b m k) → completedSectors.wave m (P (Q u)) k = completedSectors.wave m u k) ∧
    (¬ (a m k ∧ b m k) → completedSectors.wave m (P (Q u)) k = 0)
  refine ⟨fun h => (hp.1 h.1).trans (hq.1 h.2), fun h => ?_⟩
  by_cases ha : a m k
  · exact (hp.1 ha).trans (hq.2 fun hb => h ⟨ha, hb⟩)
  · exact hp.2 ha

/-- The exterior support has a contractive wave mask that commutes with
every operator commuting with the additive exterior events. -/
theorem broad_exterior (c : Constants) (l d q u : ℝ) (hl : 1 ≤ l)
    (I : Finset (Set ℝ)) (hI : ∀ V ∈ I, MeasurableSet V) :
    ∃ P : Op completedHilbert, BroadWaveMask (BroadExterior c l d q u I) P ∧
      ∀ S : Op completedHilbert,
        (∀ (B : ShellObservable ℝ) (g : Space3 → ℝ),
          (∀ {n : ℕ} (k : Shell n), B.value n k = ∑ i, g (k i)) →
          (∀ p, c.hbar*‖p‖ < (l^2)⁻¹ → g p = 0) →
          ∀ V : Set ℝ, MeasurableSet V → Commute S ((B.spectral completedSectors).P V)) →
        Commute S P := by
  classical
  let e (p : Space3) := c.hbar * ‖p‖
  let cap := l^(-(53/100) : ℝ)
  have he : Measurable e := measurable_const.mul measurable_norm
  have hAbove : MeasurableSet {p | (l^2)⁻¹ ≤ e p} := measurableSet_le measurable_const he
  have hTruncated (g : Space3 → ℝ) (hg : Measurable g) {V : Set ℝ} (hV : MeasurableSet V) :
      ExteriorMask c l (fun _ k => (∑ i, if (l^2)⁻¹ ≤ e (k i) then g (k i) else 0) ∈ V) :=
    exterior_mask_event c l (fun p => if (l^2)⁻¹ ≤ e p then g p else 0)
      (hg.ite hAbove measurable_const) (fun _ hp => ite_eq_right (not_le_of_gt hp))
      hV (fun _ _ => Iff.rfl)
  have hCapSize : (l^2)⁻¹ ≤ cap := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_neg (zero_le_one.trans hl)]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  let count (p : Space3) := if cap < e p then (1 : ℝ) else 0
  have hCount : Measurable count :=
    measurable_const.ite (measurableSet_lt measurable_const he) measurable_const
  have hCountBelow (p : Space3) (hp : e p < (l^2)⁻¹) : count p = 0 :=
    ite_eq_right (not_lt_of_ge (hp.le.trans hCapSize))
  have hCountNonneg (p : Space3) : 0 ≤ count p := by
    simp only [count]
    split <;> norm_num
  have hCap : ExteriorMask c l (fun _ k => ∀ i, e (k i) ≤ cap) := by
    refine exterior_mask_event c l count hCount hCountBelow (V := Iic 0) measurableSet_Iic ?_
    intro m k
    change (∑ i, count (k i)) ≤ 0 ↔ ∀ i, e (k i) ≤ cap
    constructor
    · intro hSum i
      apply not_lt.mp
      intro hi
      have hOne : 1 ≤ ∑ j, count (k j) :=
        (show (1 : ℝ) = count (k i) from (ite_eq_left hi).symm).le.trans
          (Finset.single_le_sum (fun j _ => hCountNonneg (k j)) (Finset.mem_univ i))
      linarith only [hOne, hSum]
    · intro hLeg
      rw [Finset.sum_eq_zero (fun i _ => ite_eq_right (not_lt_of_ge (hLeg i)))]
  have hEnergy : ExteriorMask c l (fun _ k =>
      199*d/200 ≤ ∑ i, if (l^2)⁻¹ ≤ e (k i) then e (k i) else 0) :=
    hTruncated e he (measurableSet_Ici (a := 199*d/200))
  have hFrequency : Measurable (frequency c) := measurable_const.mul measurable_norm
  have hSquare : ExteriorMask c l (fun _ k =>
      10*q < ∑ i, if (l^2)⁻¹ ≤ e (k i) then frequency c (k i)^2 else 0) :=
    hTruncated (fun p => frequency c p ^ 2) (hFrequency.pow_const 2)
      (measurableSet_Ioi (a := 10*q))
  have hLeg : Measurable (fun p : Space3 => legEnergy c (l • p)) :=
    (Canonical.CellRegion.legEnergy_measurable c).comp (by fun_prop)
  have hGrid : ExteriorMask c l (fun _ k =>
      ∀ V ∈ I, (∑ i, if (l^2)⁻¹ ≤ e (k i) then V.indicator id (legEnergy c (l • k i))
        else 0) ≤ u) := by
    induction I using Finset.induction_on with
    | empty =>
        refine ⟨1, ⟨fun z => by rw [one_apply_eq_self], fun z m => ?_⟩,
          fun S _ => Commute.one_right S⟩
        exact ae_of_all _ fun k => ⟨fun _ => by rw [one_apply_eq_self],
          fun h => (h (by simp)).elim⟩
    | @insert V J hV ih =>
        have hMeas := (measurable_id.indicator (hI V (Finset.mem_insert_self V J))).comp hLeg
        have hCell := hTruncated (fun p => V.indicator id (legEnergy c (l • p))) hMeas
          (measurableSet_Iic (a := u))
        have hRest := ih (fun W hW => hI W (Finset.mem_insert_of_mem hW))
        simpa only [Finset.forall_mem_insert, mem_Iic] using hCell.and hRest
  exact hCap.and (hEnergy.and (hSquare.and hGrid))

end QG.Scalar.Dynamics.Radiation
