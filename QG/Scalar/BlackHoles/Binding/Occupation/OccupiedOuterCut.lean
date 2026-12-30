import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSectionSupport
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter
import QG.Scalar.Fields.Returns.Sharp.SharpReturnModeSupport

/-! The full outer travelling band and its ordinary Weyl action. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Canonical.MovingProduct (Cell)
open QG.Scalar.Fields QG.Recognition
open scoped Classical

namespace QG.Scalar.Binding.OccupiedOuterCut

open MovingCellCoefficients (State)
open private shellIndicator from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralFilter

variable {c : Constants} (x : Realized c) (R : ℝ)

def InBand (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
    ∀ j, outerBand R (frequency c (k j))

private def modes (c : Constants) (R : ℝ) : Set Space3 :=
  {k | outerBand R (frequency c k)}

private theorem modes_measurable (c : Constants) (R : ℝ) : MeasurableSet (modes c R) := by
  apply (show Measurable (frequency c) by unfold frequency; fun_prop) measurableSet_Icc

private def event (c : Constants) (R : ℝ) (n : ℕ) : Set (Shell n) :=
  {k | ∀ j, outerBand R (frequency c (k j))}

private theorem event_measurable (c : Constants) (R : ℝ) (n : ℕ) :
    MeasurableSet (event c R n) := by
  have he : event c R n = ⋂ j : Fin n, (fun k : Shell n => k j) ⁻¹' modes c R := by
    ext k
    simp only [event, modes, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact MeasurableSet.iInter fun j => (measurable_pi_apply j) (modes_measurable c R)

private theorem event_perm (c : Constants) (R : ℝ) (n : ℕ)
    (π : Equiv.Perm (Fin n)) (k : Shell n) :
    k ∘ π ∈ event c R n ↔ k ∈ event c R n := by
  change (∀ j, outerBand R (frequency c (k (π j)))) ↔
    ∀ j, outerBand R (frequency c (k j))
  exact ⟨fun h j => by simpa only [π.apply_symm_apply] using h (π.symm j), fun h j => h (π j)⟩

private def indicator :=
  shellIndicator (event c R) (event_measurable c R) (event_perm c R)

def cut : Op x.H := ((indicator (c := c) R).spectral (RowTableSpectrum.sectors x)).P {1}

theorem cut_project : IsStarProjection (cut x R) := by
  let S := (indicator (c := c) R).spectral (RowTableSpectrum.sectors x)
  have h : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  refine ⟨?_, S.symm _ h⟩
  change S.P {1} * S.P {1} = S.P {1}
  rw [← S.inter _ _ h h, inter_self]

theorem cut_wave (n : ℕ) (v : x.H.E) : ∀ᵐ k ∂volume,
    x.F.wave n (cut x R v) k =
      if ∀ j, outerBand R (frequency c (k j)) then x.F.wave n v k else 0 := by
  let O := indicator (c := c) R
  filter_upwards [O.spectral_event (RowTableSpectrum.sectors x) {1}
    (measurableSet_singleton _) n v] with k hk
  have he : O.value n k ∈ ({1} : Set ℝ) ↔ ∀ j, outerBand R (frequency c (k j)) := by
    by_cases h : ∀ j, outerBand R (frequency c (k j)) <;>
      simp [O, indicator, shellIndicator, event, h]
  exact hk.trans (if_congr he rfl rfl)

theorem cut_mem (v : x.H.E) : InBand x R (cut x R v) := by
  intro n
  filter_upwards [cut_wave x R n v] with k hk σ hn
  by_contra h
  rw [hk, ite_eq_right h] at hn
  exact hn rfl

theorem cut_fix {v : x.H.E} (hv : InBand x R v) : cut x R v = v := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  filter_upwards [cut_wave x R n v, hv n] with k hk hs
  change x.F.wave n (cut x R v) k = x.F.wave n v k
  rw [hk]
  split_ifs with h
  · rfl
  · funext σ
    exact (not_ne_iff.mp (fun hn => h (hs σ hn))).symm

private theorem realized_expVec {g : Amp} (hg : Amplitude g) :
    (RowTableSpectrum.sectors x).expVec g = x.F.expVec g := by
  apply (RowTableSpectrum.sectors x).ext
  intro n
  exact ((RowTableSpectrum.sectors x).exponential hg n).trans (x.F.exponential g hg n).symm

private theorem realized_displacement {g : Amp} (hg : Amplitude g) :
    unitaryOp ((RowTableSpectrum.sectors x).displacement g) = unitaryOp (x.F.D g) := by
  apply onTotal (RowTableSpectrum.sectors x).total
  intro f
  change (RowTableSpectrum.sectors x).displacement g ((RowTableSpectrum.sectors x).expVec f) =
    x.F.D g ((RowTableSpectrum.sectors x).expVec f)
  rw [(RowTableSpectrum.sectors x).ordinary hg f.property,
    realized_expVec x (amplitude_add hg f.property), realized_expVec x f.property,
    x.F.ordinary g f hg f.property]
  rfl

theorem weyl_mem {g : Amp} (hg : Amplitude g)
    (hs : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)
    {v : x.H.E} (hv : InBand x R v) : InBand x R (x.F.D g v) := by
  let V := modes c R
  have hV : MeasurableSet V := modes_measurable c R
  have hgV : ∀ᵐ k ∂volume, ∀ i, g k i ≠ 0 → k ∈ if i = sc then V else V := by
    filter_upwards [hs] with k hk i hi
    simp only [ite_self]
    by_contra h
    exact hi (congrFun (hk h) i)
  have hvV : ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      (RowTableSpectrum.sectors x).wave n v k σ ≠ 0 → ∀ j, k j ∈ if σ j = sc then V else V := by
    intro n
    simpa only [ite_self, V, modes, mem_ofPred_eq, RowTableSpectrum.sectors] using hv n
  have hd : (RowTableSpectrum.sectors x).displacement g v = x.F.D g v :=
    DFunLike.congr_fun (realized_displacement x hg) v
  have he := sharpReturn_displacement_preserves_modes (RowTableSpectrum.sectors x) hV hV hg hgV hvV
  intro n
  rw [← hd]
  simpa only [ite_self, V, modes, mem_ofPred_eq, RowTableSpectrum.sectors] using he n

theorem curry_mem {a : Cell} {first N : ℕ}
    (hband : ∀ h, r a.dyad * h ∈ plateau (r a.dyad) 16 → outerBand R h)
    (v : State a c first N) :
    ∀ᵐ z ∂(volume : Measure MovingCellCoefficients.Base), ∀ i, InBand x R (MovingCellSections.curry x v z i) := by
  filter_upwards [MovingSectionSupport.curry_wave_support x v] with z hz i n
  filter_upwards [hz i n] with k hk σ hn j
  have hcut : first ≤ a.scaleIndex ∧ a.band.Nonempty ∧ a.enlarged z.1 z.2 n k c := by
    by_contra h
    exact hn (congrFun (hk h) σ)
  exact hband _ ((hcut.2.2.2.2.2.2.2.2 j).2)

end QG.Scalar.Binding.OccupiedOuterCut
