import QG.Scalar.Fields.Newton.Profiles.NewtonColourWindows
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredPrefix
import QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexShellTransfer
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourAdditive

/-! Support transport through one dated Newton colour shell. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- A dated shell leaves the cap on individual leg energies invariant
when the enlarged shell lies below that cap. -/
theorem broad_dated_leg {c : Constants} {N : ℕ} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {G : WickShellRamp} {ρ : ℝ → ℝ}
    {U : ℝ → ℕ → Op completedHilbert} (hU : NewtonColourWindows C G ρ w U)
    {D h : ℝ} (hD : 0 ≤ D) (i : ℕ) (hBand : c.hbar*(6/(2:ℝ)^(w.d+i)) ≤ h)
    {v : completedHilbert.E} (hv : RareReturnLegCap (base c) h v) :
    RareReturnLegCap (base c) h (w.datedShell completedSectors (U D) i v) := by
  let s := (2 : ℝ)^(w.d+i)
  let ℓ := wickVertexDyadicStageLength (w.J i)
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hℓ : 1 ≤ ℓ := (wickVertexDyadic_stagePrice hs (w.stage i).1 (w.stage i).2).1
  let weight (k : Space3) : ℝ := if h < c.hbar * ‖k‖ then 1 else 0
  have hWeight : Measurable weight := measurable_const.ite
    (measurableSet_lt measurable_const (measurable_const.mul continuous_norm.measurable))
    measurable_const
  let E := sharpAdditiveObservable weight hWeight
  let P := (E.spectral completedSectors).P (Iio (1 : ℝ))
  let T := w.datedShell completedSectors (U D) i
  have hZero (k : Space3) (hk : ‖k‖ ∈ Icc (1 / (24*s*ℓ)) (6/s)) : weight k = 0 :=
    ite_eq_right (not_lt_of_ge ((mul_le_mul_of_nonneg_left hk.2 c.quantum.le).trans hBand))
  have hRadial (k l : Space3) (he : ‖k‖ = ‖l‖) : weight k = weight l :=
    congrArg (fun x : ℝ => if h < c.hbar * x then (1 : ℝ) else 0) he
  have hComm : T.comp P = P.comp T :=
    colour_projectedShell_additive_event C c G ρ (zero_lt_one.trans_le hs) hℓ
      (w.I i) (w.meets i) completedSectors (w.cap i) (w.F i) D (w.C₁/s) (w.C₂/s^2)
      (U D i) (hU D hD i) hWeight hZero hRadial measurableSet_Iio
  have hEvent (n : ℕ) (k : Shell n) :
      E.value n k ∈ Iio (1 : ℝ) ↔ ¬ ∃ j : Fin n, h < c.hbar * ‖k j‖ := by
    constructor
    · rintro hSmall ⟨j, hj⟩
      have hOne : weight (k j) ≤ E.value n k :=
        Finset.single_le_sum (f := fun l : Fin n => weight (k l))
          (fun l _ => by unfold weight; split <;> norm_num) (Finset.mem_univ j)
      change (if h < c.hbar * ‖k j‖ then (1 : ℝ) else 0) ≤ E.value n k at hOne
      rw [ite_eq_left hj] at hOne
      exact (show E.value n k < 1 from hSmall).not_ge hOne
    · intro hNoHard
      have hAllZero : E.value n k = 0 := by
        change (∑ j : Fin n, weight (k j)) = 0
        exact Finset.sum_eq_zero fun j _ => ite_eq_right (fun hj => hNoHard ⟨j, hj⟩)
      exact hAllZero.trans_lt zero_lt_one
  have hIn : P v = v := by
    apply completedSectors.ext
    intro n
    filter_upwards [E.spectral_event completedSectors (Iio (1 : ℝ)) measurableSet_Iio n v,
      hv n] with k hWave hSupport
    refine hWave.trans ?_
    by_cases hHard : ∃ j : Fin n, h < c.hbar * ‖k j‖
    · rw [show completedSectors.wave n v k = 0 from hSupport hHard, ite_self]
    · exact ite_eq_left ((hEvent n k).2 hHard)
  have hOut : P (T v) = T v :=
    (DFunLike.congr_fun hComm v).symm.trans (congrArg T hIn)
  intro n
  filter_upwards [E.spectral_event completedSectors (Iio (1 : ℝ)) measurableSet_Iio n (T v)]
    with k hWave hHard
  change completedSectors.wave n (T v) k = 0
  change completedSectors.wave n (P (T v)) k =
    (if E.value n k ∈ Iio (1 : ℝ) then completedSectors.wave n (T v) k else 0) at hWave
  rw [hOut, ite_eq_right (fun he => (hEvent n k).1 he hHard)] at hWave
  exact hWave

/-- The dated shell increases the ordinary energy ceiling by its transfer width. -/
theorem broad_dated_energy {c : Constants} {N : ℕ} (w : SplittingWindows N c)
    (T : ℕ → Op completedHilbert) {D : ℝ} (i : ℕ) {v : completedHilbert.E}
    (hv : boundedEnergy (base c) D v) :
    boundedEnergy (base c) (D+2*(w.C₁/(2:ℝ)^(w.d+i)))
      (w.datedShell completedSectors T i v) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let s := (2 : ℝ)^(w.d+i)
  let d := 2*(w.C₁/s)
  let M := w.datedShell completedSectors T i
  have hs : 0 < s := pow_pos (by norm_num) _
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  have hSep (x : ℝ) (hx : x ∈ (Iic (D+d))ᶜ) (y : ℝ) (hy : y ∈ Iic D) : d ≤ |x-y| := by
    have hx' : D+d < x := lt_of_not_ge hx
    have hy' : y ≤ D := hy
    exact (show d ≤ x-y by linarith).trans (le_abs_self _)
  have hTransfer := (wickVertexShellOrdered_transfer completedSectors c.hbar
    (div_pos hC₁ hs) (div_pos hC₂ (sq_pos_of_pos hs))
    (wickVertexDyadic_physicalSymmetry completedSectors (T i + (T i).adjoint))).1
    measurableSet_Iic.compl measurableSet_Iic hSep
  have hZero := DFunLike.congr_fun hTransfer v
  change E.P (Iic (D+d))ᶜ (M (E.P (Iic D) v)) = 0 at hZero
  rw [show E.P (Iic D) v = v from hv] at hZero
  change E.P (Iic (D+d)) (M v) = M v
  simpa only [hZero, add_zero] using
    outer_projection_compl E (measurableSet_Iic (a := D+d)) (M v)

end QG.Scalar.Dynamics.Radiation
