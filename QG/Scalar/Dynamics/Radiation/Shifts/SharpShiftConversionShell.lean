import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionEnergy

/-! The second-type shell after the installed outer species conversion. -/

noncomputable section

open MeasureTheory Filter Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Boson.Removal Recognition QG.Spectral Scattering QG.Canonical.BodyPlacement
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression
open Scattering.RadialRegistration (base)
open private impulseHardGroup_equiv from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHard
open private conversion_energy_outside_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

private theorem conversion_hardGroup_ignores (c : Constants) (T : ℝ) :
    SharpConversionIgnores (impulseHardGroupObservable c T) c T := by
  intro d n p x hp
  let e : Fin n ↪ Fin (d+n) := ⟨Fin.natAdd d, Fin.natAdd_injective n d⟩
  have hK : (Removal.join p x).1 ∘ e = x.1 := by
    funext i
    exact Fin.append_right _ _ i
  have hSp : (Removal.join p x).2 ∘ e = x.2 := by
    funext i
    exact Fin.append_right _ _ i
  have hCover (i : Fin (d+n)) (hi : T < frequency c ((Removal.join p x).1 i)) : ∃ j, e j = i := by
    induction i using Fin.addCases with
    | left j =>
      have hj : T < frequency c (p.1 j) := by simpa only [Removal.join, Fin.append_left] using hi
      exact ((not_lt_of_ge (hp j)) hj).elim
    | right j => exact ⟨j, rfl⟩
  apply propext
  change impulseHardGroup c T (Removal.join p x).1 (Removal.join p x).2 ↔ impulseHardGroup c T x.1 x.2
  simpa only [hK,hSp] using impulseHardGroup_equiv c T e (Removal.join p x).1 (Removal.join p x).2 hCover

private theorem conversion_maxTT_ignores (c : Constants) {T : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hAbove : ∀ e ∈ I, T < e) :
    SharpConversionIgnores (impulseMaxTTObservable c I hI) c T := by
  intro d n p x hp
  apply propext
  change ResponseMaxTTIn c I (Removal.join p x).1 (Removal.join p x).2 ↔ ResponseMaxTTIn c I x.1 x.2
  constructor
  · rintro ⟨i, hi, hI', hMax⟩
    induction i using Fin.addCases with
    | left j =>
      have hj : frequency c (p.1 j) ∈ I := by simpa only [Removal.join, Fin.append_left] using hI'
      exact ((not_lt_of_ge (hp j)) (hAbove _ hj)).elim
    | right j =>
      exact ⟨j, by simpa only [Removal.join, Fin.append_right] using hi,
        by simpa only [Removal.join, Fin.append_right] using hI', fun k hk => by
          simpa only [Removal.join, Fin.append_right] using
            hMax (Fin.natAdd d k) (by simpa only [Removal.join, Fin.append_right] using hk)⟩
  · rintro ⟨i, hi, hI', hMax⟩
    refine ⟨Fin.natAdd d i, by simpa only [Removal.join, Fin.append_right] using hi,
      by simpa only [Removal.join, Fin.append_right] using hI', fun j hj => ?_⟩
    induction j using Fin.addCases with
    | left k =>
      simpa only [Removal.join, Fin.append_left, Fin.append_right] using (hp k).trans (hAbove _ hI').le
    | right k =>
      simpa only [Removal.join, Fin.append_right] using hMax k (by simpa only [Removal.join, Fin.append_right] using hj)

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}

/-- The remaining position hypothesis is exact commutation with the two
exterior tests. The tensor-pair and scalar-triple terms have this property
by their active source and target cuts, independently of the position test. -/
theorem sharp_conversion_exterior_events
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : ∀ j, IsSelfAdjoint (L j)) {T : ℝ} (hT : c.length*(6*a) ≤ T)
    {I : Set ℝ} (hI : MeasurableSet I) (hAbove : ∀ e ∈ I, T < e)
    (hPos : ∀ j ≥ first, ∀ (F : Set Prop), MeasurableSet F →
      Commute (((impulseHardGroupObservable c T).spectral completedSectors).P F) (L j) ∧
      Commute (((impulseMaxTTObservable c I hI).spectral completedSectors).P F) (L j)) :
    ∀ (F : Set Prop), MeasurableSet F →
      let P := ((impulseHardGroupObservable c T).spectral completedSectors).P F
      let Q := ((impulseMaxTTObservable c I hI).spectral completedSectors).P F
      (Function.Commute P V ∧ Function.Commute Q V) ∧
        (Function.Commute P V.symm ∧ Function.Commute Q V.symm) := by
  intro F hF P Q
  obtain ⟨hP,hP'⟩ := sharp_conversion_installed_spin_commutes h hB hL
    (impulseHardGroupObservable c T) hF (fun j hj => (hPos j hj F hF).1)
    (fun j _ => sharp_conversion_stage_commutes D ha hT (r j) _ (conversion_hardGroup_ignores c T) hF)
  obtain ⟨hQ,hQ'⟩ := sharp_conversion_installed_spin_commutes h hB hL
    (impulseMaxTTObservable c I hI) hF (fun j hj => (hPos j hj F hF).2)
    (fun j _ => sharp_conversion_stage_commutes D ha hT (r j) _ (conversion_maxTT_ignores c hI hAbove) hF)
  exact ⟨⟨hP,hQ⟩,⟨hP',hQ'⟩⟩

/-- Both signed columns keep the original hard-group and TT maximum
events on the same outside-energy projection, with rapid residual. -/
theorem sharp_signed_conversion_hard_shell
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : ∀ j, IsSelfAdjoint (L j)) {T : ℝ} (hT : c.length*(6*a) ≤ T)
    {I : Set ℝ} (hI : MeasurableSet I) (hAbove : ∀ e ∈ I, T < e)
    (hPos : ∀ j ≥ first, ∀ (F : Set Prop), MeasurableSet F →
      Commute (((impulseHardGroupObservable c T).spectral completedSectors).P F) (L j) ∧
      Commute (((impulseMaxTTObservable c I hI).spectral completedSectors).P F) (L j))
    {bPos C₀ M : ℝ} (hbPos : 0 ≤ bPos) (hC₀ : 0 ≤ C₀) (hM : 0 < M)
    (hPositionTransfer : ∀ j ≥ first,
      SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T) bPos (L j))
    (hNorm : ∀ᶠ d : ℝ in atTop, ∀ j,
      ((rareReturn_outerDyadicSlab B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kslab D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ)) ∧
      ((rareReturn_outerDyadicBoundaryWindow B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kfull D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ) ∧
        ‖Kdiag D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ)))
    {α β : ℝ} (hα : 1 / 3 < α) (hαβ : α < β) (m : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ v, (base c).F.energy.P (Iic (M*d)) v = v →
      let X := impulseHardOutsideEnergy completedSectors c T
      X.P (Iic (d^α)) v = v →
      ∀ sign : Bool,
        let U := if sign then V else V.symm
        let Q := X.P (Iic (d^β))
        let y := Q (U v)
        Q y = y ∧ ‖U v - y‖ ≤ (1 / d^m) * ‖v‖ ∧
          (∀ F, MeasurableSet F →
            ((impulseHardGroupObservable c T).spectral completedSectors).P F y =
              Q (U (((impulseHardGroupObservable c T).spectral completedSectors).P F v)) ∧
            ((impulseMaxTTObservable c I hI).spectral completedSectors).P F y =
              Q (U (((impulseMaxTTObservable c I hI).spectral completedSectors).P F v))) ∧
          (Supported (base c) v (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ) →
            Supported (base c) y (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ)) := by
  have hComm := sharp_conversion_exterior_events h hB hL hT hI hAbove hPos
  have hTransfer := sharp_conversion_compressed_transfer D c s stage ha L hB first T bPos
    (c.mass*(3*T)) hPositionTransfer (fun j _ => sharp_conversion_stage_transfer D ha hT (r j))
  have hLen : 0 ≤ c.length := Real.sqrt_nonneg _
  have hT₀ : 0 ≤ T := (mul_nonneg hLen (by positivity)).trans hT
  have hMass : 0 ≤ c.mass := Real.sqrt_nonneg _
  have hb : 0 ≤ 2*bPos+c.mass*(3*T) := by positivity
  have hPrice := sharp_conversion_installed_outside h hB hL
    (impulseHardOutsideEnergy completedSectors c T) (conversion_energy_outside_commutes c T)
    hb hC₀ hM hTransfer hNorm hα hαβ m
  filter_upwards [hPrice] with d hTail
  intro v hv X hx sign U Q y
  have ha (F : Set Prop) (hF : MeasurableSet F) :
      Function.Commute (((impulseHardGroupObservable c T).spectral completedSectors).P F) U := by
    cases sign
    · exact (hComm F hF).2.1
    · exact (hComm F hF).1.1
  have ht (F : Set Prop) (hF : MeasurableSet F) :
      Function.Commute (((impulseMaxTTObservable c I hI).spectral completedSectors).P F) U := by
    cases sign
    · exact (hComm F hF).2.2
    · exact (hComm F hF).1.2
  obtain ⟨hy,hEvt,hSupp⟩ := sharp_conversion_hard_projection c T hI U (d^β) v ha ht
  refine ⟨hy, ?_, hEvt, hSupp⟩
  cases sign
  · exact (hTail v hv hx).2
  · exact (hTail v hv hx).1

end QG.Scalar.Dynamics.Radiation
