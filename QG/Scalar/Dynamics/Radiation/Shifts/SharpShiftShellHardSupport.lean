import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellColour
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusionHard

/-! The second-type shell and its exact hard-frequency event. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private impulseHardLegs_mem impulseHardLegs_map from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
open private hardEnergy from QG.Scalar.Fields.Probes.Moments.ResponsePhysicalShells
open private measurable_frequencyAt from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceWindow
open private responseBand_outside_nonneg from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftExclusion
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private impulseOutside_event_commutes spin_event_support_iff from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection
open private colour_window_inter from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColour

/-- The hard-frequency sum, the exact scalar patch, and the cap on its complement. -/
def ShiftHardShell (c : Constants) (C C₀ d θ : ℝ) {n : ℕ} (k : Shell n) (σ : Spins n) : Prop :=
  let T := impulseHardThreshold C₀ d
  impulseHardGroup c T k σ ∧
    hardEnergy c (impulseHardLegs c T k) k ∈ Icc (d/C) (C*d) ∧
    (responseBandSums c (Ioi T) k).1 ≤ d^(1-θ)

/-- The hard sum itself is unchanged upon removing any collection of low legs. -/
theorem shell_hard_energy_equiv (c : Constants) (T : ℝ) {m n : ℕ} (e : Fin m ↪ Fin n)
    (k : Shell n) (hCover : ∀ i, T < frequency c (k i) → ∃ j, e j = i) :
    hardEnergy c (impulseHardLegs c T k) k = hardEnergy c (impulseHardLegs c T (k ∘ e)) (k ∘ e) := by
  rw [← impulseHardLegs_map c T e k hCover]
  exact Finset.sum_map _ _ _

/-- The band event uses the actual hard sum, and ignores all low legs. -/
def shellHardEnergyObservable (c : Constants) (T : ℝ) : SpinShellObservable ℝ where
  value k _ := hardEnergy c (impulseHardLegs c T k) k
  measurable := by
    intro n σ
    change Measurable (fun k : Shell n => ∑ i ∈ impulseHardLegs c T k, frequency c (k i))
    simp only [impulseHardLegs, Finset.sum_filter]
    exact Finset.measurable_sum _ (fun i _ => (measurable_frequencyAt c i).ite
      (measurableSet_lt measurable_const (measurable_frequencyAt c i)) measurable_const)
  perm := fun π k _ => (shell_hard_energy_equiv c T π.toEmbedding k
    (fun i _ => ⟨π.symm i, π.apply_symm_apply i⟩)).symm
  tt := fun _ _ _ _ _ => rfl

theorem shell_hard_energy_ignores (c : Constants) (T : ℝ) :
    (shellHardEnergyObservable c T).ignoresActive {k | frequency c k ≤ T} := by
  intro n m l e k σ _ hLow
  let j : Fin m ↪ Fin n := Function.Embedding.inl.trans e.toEmbedding
  apply shell_hard_energy_equiv c T j k
  intro i hi
  cases h : e.symm i with
  | inl a => exact ⟨a, (congrArg e h).symm.trans (e.apply_symm_apply i)⟩
  | inr a =>
    have he : e (.inr a) = i := (congrArg e h).symm.trans (e.apply_symm_apply i)
    exact (not_le_of_gt hi (he ▸ hLow a)).elim

/-- Both versions of the shell have a common total-energy interval. -/
theorem shell_hard_total {c : Constants} {C C₀ d θ : ℝ} (hd : 1 ≤ d) (hθ : 0 ≤ θ)
    {n : ℕ} {k : Shell n} {σ : Spins n} (h : ShiftHardShell c C C₀ d θ k σ) :
    d/C ≤ Body.energy c k ∧ Body.energy c k ≤ (C+1)*d := by
  let T := impulseHardThreshold C₀ d
  obtain ⟨_, hHard, hOutside⟩ := h
  have hNonneg := responseBand_outside_nonneg c (I := Ioi T) k
  have hDecomp := impulseHardGroup_outsideSum c T k
  have hPow : d^(1-θ) ≤ d := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hd (show 1-θ ≤ 1 by linarith)
  exact ⟨by linarith [hHard.1], by linarith [hHard.2]⟩

variable {c : Constants} {x : Realized c}

theorem shell_hard_projected_event {Y : Type} [MeasurableSpace Y] (A : SpinShellObservable Y)
    {T b : ℝ} (U : Unitary x.H x.H) {J : Set Y} (hJ : MeasurableSet J)
    (v : x.H.E) (hU : ∀ F, MeasurableSet F → Function.Commute ((A.spectral (housingSectors x)).P F) U)
    (hv : Supported x v (fun _ k σ => A.value k σ ∈ J)) :
    Supported x ((impulseHardOutsideEnergy (housingSectors x) c T).P (Iic b) (U v))
      (fun _ k σ => A.value k σ ∈ J) := by
  have hSupport (z : x.H.E) : Supported x z (fun _ k σ => A.value k σ ∈ J) ↔
      (A.spectral (housingSectors x)).P Jᶜ z = 0 := by
    rw [A.event_zero_iff _ hJ.compl z]
    constructor
    · intro h n
      exact (h n).mono (fun _ hk σ hOutside => by by_contra hne; exact hOutside (hk σ hne))
    · intro h n
      exact (h n).mono (fun _ hk σ hne => by by_contra hOutside; exact hne (hk σ hOutside))
  have hv₀ := (hSupport v).mp hv
  apply (hSupport _).mpr
  rw [impulseHardOutsideEnergy, impulseOutside_event_commutes A _ c measurableSet_Ioi measurableSet_Iic hJ.compl,
    hU _ hJ.compl v, hv₀, map_zero, map_zero]

theorem shell_hard_projected {T C C₀ d θ : ℝ} (hT : T = impulseHardThreshold C₀ d)
    (U : Unitary x.H x.H) (v : x.H.E)
    (hA : ∀ F, MeasurableSet F →
      Function.Commute (((impulseHardGroupObservable c T).spectral (housingSectors x)).P F) U)
    (hH : ∀ F, MeasurableSet F →
      Function.Commute (((shellHardEnergyObservable c T).spectral (housingSectors x)).P F) U)
    {θ' : ℝ} (hv : Supported x v (fun _ k σ => ShiftHardShell c C C₀ d θ' k σ)) :
    let Q := (impulseHardOutsideEnergy (housingSectors x) c T).P (Iic (c.mass*d^(1-θ)))
    Supported x (Q (U v)) (fun _ k σ => ShiftHardShell c C C₀ d θ k σ) := by
  intro Q
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hGroup := shell_hard_projected_event (T := T) (b := c.mass*d^(1-θ))
    (impulseHardGroupObservable c T) U (measurableSet_singleton True) v hA
    (fun n => (hv n).mono fun _ hk σ hNZ => by
      change impulseHardGroup c T _ _ = True
      exact propext (iff_true_intro (hT.symm ▸ (hk σ hNZ).1)))
  have hHard := shell_hard_projected_event (T := T) (b := c.mass*d^(1-θ))
    (shellHardEnergyObservable c T) U (measurableSet_Icc (a := d/C) (b := C*d)) v hH
    (fun n => (hv n).mono fun _ hk σ hNZ => hT.symm ▸ (hk σ hNZ).2.1)
  have hOut := (shell_colour_outside_fixed (x := x) (measurableSet_Ioi (a := T))
    (measurableSet_Iic (a := c.mass*d^(1-θ))) (Q (U v))).mp
      (colour_window_inter _ measurableSet_Iic measurableSet_Iic Subset.rfl _)
  subst T
  intro n
  filter_upwards [hGroup n, hHard n, hOut n] with k hkA hkH hkOut σ hNZ
  exact ⟨(Iff.of_eq (hkA σ hNZ)).mpr trivial, hkH σ hNZ,
    le_of_mul_le_mul_left (hkOut σ hNZ) hMass⟩

end QG.Scalar.Dynamics.Radiation
