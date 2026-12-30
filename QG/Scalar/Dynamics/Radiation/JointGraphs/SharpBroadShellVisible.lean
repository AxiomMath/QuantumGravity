import QG.Scalar.Fields.Returns.Sharp.SharpReturnUntouchedEnergy
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadBodyBand
import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadSpectator

/-! The dated shell preserves the individual energy ceiling and carries
a quantitative visible-energy floor through either annulus case. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled ramp profile)
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private mass_mul_frequency from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem broad_commuting_event_support (T : Op completedHilbert)
    (A : ShellObservable ℝ) {V : Set ℝ} (hV : MeasurableSet V)
    (hComm : Commute T ((A.spectral completedSectors).P V))
    {v : completedHilbert.E}
    (hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 → A.value m k ∈ V) :
    ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (T v) k ≠ 0 → A.value m k ∈ V := by
  let P := (A.spectral completedSectors).P V
  have hFix : P v = v := by
    apply completedSectors.ext
    intro m
    filter_upwards [A.spectral_event completedSectors V hV m v, hIn m] with k hk hTest
    rw [hk]
    by_cases hne : completedSectors.wave m v k ≠ 0
    · rw [ite_eq_left (hTest hne)]
    · rw [not_ne_iff.mp hne, ite_self]
  have hOut : P (T v) = T v :=
    (DFunLike.congr_fun hComm.symm.eq v).trans (congrArg T hFix)
  intro m
  filter_upwards [A.spectral_event completedSectors V hV m (T v)] with k hk hne
  by_contra hNot
  change completedSectors.wave m (P (T v)) k = _ at hk
  rw [hOut, ite_eq_right hNot] at hk
  exact hne hk

/-- Either the shell leaves the hidden-energy sum fixed, or it leaves the
energies above the soft threshold fixed. Both cases give the same
visible-energy lower bound on the dated output. -/
theorem broad_shell_visible {N : ℕ} (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ : ℕ in atTop, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d →
      ∀ {A}, NewtonColourWindows C (ramp c) (profile c) w A →
      ∀ {D : ℝ}, 0 ≤ D → ∀ i,
      let s := r (w.d+i)
      let ℓ := wickVertexDyadicStageLength (w.J i)
      let H := wickVertexDyadic_annulus s ℓ
      let S := w.datedShell completedSectors (A D) i
      ∀ {l d B : ℝ}, 0 ≤ d → c.mass*(B^3)⁻¹ ≤ (l^2)⁻¹ →
      (∀ p ∈ H, c.hbar*‖p‖ ≤ l^(-(53/100) : ℝ)) →
      ((∀ p ∈ H, (B^3)⁻¹ ≤ frequency c p) ∨ (∀ p ∈ H, c.hbar*‖p‖ < (l^2)⁻¹)) →
      ∀ {v : completedHilbert.E},
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (freeTotal c.hbar k).1 ∈ newtonColourBand d 3 ∧
        (∀ a, c.hbar*‖k a‖ ≤ l^(-(53/100) : ℝ)) ∧
        (∑ a, if c.hbar*‖k a‖ < (l^2)⁻¹ then c.hbar*‖k a‖ else 0) ≤ d/100) →
      (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
        (freeTotal c.hbar k).1 ∈ newtonColourBand d 4) →
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
        (∀ a, c.hbar*‖k a‖ ≤ l^(-(53/100) : ℝ)) ∧
        d/(2*c.mass) ≤ rareReturn_outerVisibleEnergy c ((B^3)⁻¹) k := by
  filter_upwards [broad_shell_spectator c C] with j₀ hSpectator
  intro W w hW hw A hA D hD i s ℓ H S l d B hd hCut hLeg hCase v hInput hOutput
  let e (p : Space3) := c.hbar * ‖p‖
  let e₀ := (l^2)⁻¹
  let b := (B^3)⁻¹
  let cap := l^(-(53/100) : ℝ)
  let low (p : Space3) := if e p < e₀ then e p else 0
  let high (p : Space3) := if e p < e₀ then 0 else e p
  let hidden (p : Space3) := if frequency c p < b then e p else 0
  have hm := mass_pos c
  have he : Measurable e := measurable_const.mul continuous_norm.measurable
  have hSmall : MeasurableSet {p | e p < e₀} := measurableSet_lt he measurable_const
  have heNonneg (p : Space3) : 0 ≤ e p := mul_nonneg c.quantum.le (norm_nonneg _)
  have hHiddenLow (p : Space3) (hp : frequency c p < b) : e p < e₀ := by
    dsimp only [e,e₀]
    rw [← mass_mul_frequency]
    exact (mul_lt_mul_of_pos_left hp hm).trans_le hCut
  have hCompare {m : ℕ} (k : Shell m) : (∑ a, hidden (k a)) ≤ ∑ a, low (k a) := by
    apply Finset.sum_le_sum
    intro a _
    change (if frequency c (k a) < b then e (k a) else 0) ≤
      (if e (k a) < e₀ then e (k a) else 0)
    by_cases ha : frequency c (k a) < b
    · rw [ite_eq_left ha, ite_eq_left (hHiddenLow (k a) ha)]
    · rw [ite_eq_right ha]
      split
      · exact heNonneg _
      · exact le_rfl
  have hSplit {m : ℕ} (k : Shell m) :
      (∑ a, low (k a)) + (∑ a, high (k a)) = (freeTotal c.hbar k).1 := by
    rw [← Finset.sum_add_distrib, freeTotal_time]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : e (k a) < e₀ <;> simp only [low, high, ha, ite_true, ite_false, add_zero, zero_add, e]
  have hTransfer (f : Space3 → ℝ) (hf : Measurable f) (hfZero : ∀ p ∈ H, f p = 0)
      {V : Set ℝ} (hV : MeasurableSet V)
      (hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (∑ a, f (k a)) ∈ V) :
      ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
        (∑ a, f (k a)) ∈ V := by
    let J := sharpAdditiveObservable f hf
    have hComm := hSpectator hW hw hA hD i J f (fun _ => rfl) hfZero V hV
    exact broad_commuting_event_support S J hV hComm hIn
  have hCap : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
      ∀ a, e (k a) ≤ cap := by
    let f (p : Space3) := if cap < e p then (1 : ℝ) else 0
    have hf : Measurable f :=
      measurable_const.ite (measurableSet_lt measurable_const he) measurable_const
    have hfZero (p : Space3) (hp : p ∈ H) : f p = 0 := ite_eq_right (not_lt_of_ge (hLeg p hp))
    have hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
        (∑ a, f (k a)) ∈ Iic (0 : ℝ) := by
      intro m
      filter_upwards [hInput m] with k hk hne
      change (∑ a, f (k a)) ≤ 0
      have hZero (a : Fin m) : f (k a) = 0 :=
        ite_eq_right (not_lt_of_ge ((hk hne).2.1 a))
      rw [Finset.sum_eq_zero (fun a _ => hZero a)]
    intro m
    filter_upwards [hTransfer f hf hfZero measurableSet_Iic hIn m] with k hk hne a
    by_contra! ha
    have hfNonneg (p : Space3) : 0 ≤ f p := by
      change 0 ≤ (if cap < e p then (1 : ℝ) else 0)
      split <;> norm_num
    have hOne : 1 ≤ ∑ j, f (k j) := calc
      1 = f (k a) := (ite_eq_left ha).symm
      _ ≤ ∑ j, f (k j) :=
        Finset.single_le_sum (fun j _ => hfNonneg (k j)) (Finset.mem_univ a)
    have hTotal := hk hne
    change (∑ j, f (k j)) ≤ 0 at hTotal
    linarith only [hOne,hTotal]
  have hVisible : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S v) k ≠ 0 →
      d/(2*c.mass) ≤ rareReturn_outerVisibleEnergy c b k := by
    rcases hCase with hAbove | hBelow
    · have hHzero (p : Space3) (hp : p ∈ H) : hidden p = 0 :=
        ite_eq_right (not_lt_of_ge (hAbove p hp))
      have hHmeas : Measurable hidden := he.ite
        (measurableSet_lt (measurable_const.mul continuous_norm.measurable) measurable_const)
        measurable_const
      have hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
          (∑ a, hidden (k a)) ∈ Iic (d/100) := by
        intro m
        filter_upwards [hInput m] with k hk hne
        exact (hCompare k).trans (hk hne).2.2
      intro m
      filter_upwards [hTransfer hidden hHmeas hHzero measurableSet_Iic hIn m, hOutput m]
        with k hk hBand hne
      have hHidden : (∑ a, hidden (k a)) ≤ d/100 := hk hne
      have hlo : d - 4*(d/1000) ≤ (freeTotal c.hbar k).1 := (hBand hne).1
      have hIdentity := broad_hidden_cut c k (B := b)
      change c.mass * rareReturn_outerVisibleEnergy c b k + (∑ a, hidden (k a)) =
        (freeTotal c.hbar k).1 at hIdentity
      apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hm)).mpr
      linarith only [hHidden,hlo,hIdentity,hd]
    · have hEzero (p : Space3) (hp : p ∈ H) : high p = 0 := ite_eq_left (hBelow p hp)
      have hHmeas : Measurable high := measurable_const.ite hSmall he
      have hIn : ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m v k ≠ 0 →
          (∑ a, high (k a)) ∈ Ici (d/2) := by
        intro m
        filter_upwards [hInput m] with k hk hne
        have hlo : d - 3*(d/1000) ≤ (freeTotal c.hbar k).1 := (hk hne).1.1
        have hLow : (∑ a, low (k a)) ≤ d/100 := (hk hne).2.2
        change d/2 ≤ ∑ a, high (k a)
        linarith only [hlo,hLow,hSplit k,hd]
      intro m
      filter_upwards [hTransfer high hHmeas hEzero measurableSet_Ici hIn m] with k hk hne
      have hHigh : d/2 ≤ ∑ a, high (k a) := hk hne
      have hIdentity := broad_hidden_cut c k (B := b)
      change c.mass * rareReturn_outerVisibleEnergy c b k + (∑ a, hidden (k a)) =
        (freeTotal c.hbar k).1 at hIdentity
      apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hm)).mpr
      linarith only [hHigh,hIdentity,hCompare k,hSplit k]
  intro m
  filter_upwards [hCap m, hVisible m] with k hk hV hne
  exact ⟨hk hne,hV hne⟩

end QG.Scalar.Dynamics.Radiation
