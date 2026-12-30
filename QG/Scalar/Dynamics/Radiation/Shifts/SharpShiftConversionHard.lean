import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversion
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard

/-! The literal hard-group and maximum-TT events on the retained column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Scattering QG.Canonical.BodyPlacement
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesConversion
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredConversionRow QG.Scalar.Integration.RegisteredConversionWindow
open Scattering.RadialRegistration (base)
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private impulseOutside_event_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseHardProjection
open private colour_spin_support_iff from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourHard
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem conversion_energy_outside_commutes (c : Constants) (T : ℝ)
    (I J : Set ℝ) (hI : MeasurableSet I) (hJ : MeasurableSet J) :
    Function.Commute ((base c).F.energy.P I) ((impulseHardOutsideEnergy completedSectors c T).P J) := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let X := impulseHardOutsideEnergy completedSectors c T
  have hE (v : completedHilbert.E) (n : ℕ) :
      ∀ᵐ k ∂volume, completedSectors.wave n (E.P I v) k =
        if (freeTotal c.hbar k).1 ∈ I then completedSectors.wave n v k else 0 :=
    energy_wave (x := base c) hI n v
  have hX (v : completedHilbert.E) (n : ℕ) :
      ∀ᵐ k ∂volume, completedSectors.wave n (X.P J v) k =
        if c.mass * (responseBandSums c (Ioi T) k).1 ∈ J then completedSectors.wave n v k else 0 :=
    impulseOutside_spectral_event completedSectors c measurableSet_Ioi hJ v n
  intro v
  apply completedSectors.ext
  intro n
  filter_upwards [hE (X.P J v) n, hE v n, hX (E.P I v) n, hX v n] with k h₁ h₂ h₃ h₄
  change completedSectors.wave n (E.P I (X.P J v)) k = completedSectors.wave n (X.P J (E.P I v)) k
  rw [h₁, h₃, h₂, h₄]
  split_ifs <;> rfl

private theorem conversion_spin_diagonal_commutes {Y : Type} [MeasurableSpace Y]
    (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) (K : Op completedHilbert)
    (q : ∀ n, Shell n → ℂ)
    (hK : ∀ v n, ∀ᵐ k ∂volume, completedSectors.wave n (K v) k = q n k • completedSectors.wave n v k) :
    Commute ((A.spectral completedSectors).P F) K := by
  let P := (A.spectral completedSectors).P F
  apply ContinuousLinearMap.ext
  intro v
  apply completedSectors.ext
  intro n
  filter_upwards [A.event completedSectors F hF (K v) n, A.event completedSectors F hF v n,
    hK (P v) n, hK v n] with k h₁ h₂ h₃ h₄
  funext σ
  change completedSectors.wave n (P (K v)) k σ = completedSectors.wave n (K (P v)) k σ
  rw [h₁ σ, h₃, Pi.smul_apply, h₂ σ, h₄, Pi.smul_apply]
  by_cases he : A.value k σ ∈ F <;> simp [he]

private theorem conversion_spin_energy_commutes {Y : Type} [MeasurableSpace Y] {c : Constants}
    (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F)
    {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    Commute ((A.spectral completedSectors).P F) ((base c).F.energy.bounded g) :=
  conversion_spin_diagonal_commutes A hF _ (fun _ k => g (freeTotal c.hbar k).1)
    (fun v n => fock_energy_bounded_wave (base c).F hg n v)

private theorem conversion_spin_gate_commutes {Y : Type} [MeasurableSpace Y] {c : Constants}
    (A : SpinShellObservable Y) {F : Set Y} (hF : MeasurableSet F) (u p : ℝ) :
    Commute ((A.spectral completedSectors).P F) (gate c u p) := by
  apply conversion_spin_diagonal_commutes A hF _ (fun _ k => if eligible c u p k then 1 else 0)
  intro v n
  filter_upwards [gate_wave c u p n v] with k hk
  rw [hk]
  split_ifs <;> simp

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}

/-- The energy and gate multipliers preserve any diagonal spin event.
Only the position factors and active conversion are needed as suppliers
of exterior-event commutation. -/
theorem sharp_conversion_installed_spin_commutes {Y : Type} [MeasurableSpace Y]
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : ∀ j, IsSelfAdjoint (L j)) (A : SpinShellObservable Y) {F : Set Y}
    (hF : MeasurableSet F)
    (hPos : ∀ j ≥ first, Commute ((A.spectral completedSectors).P F) (L j))
    (hGen : ∀ j ≥ first, Commute ((A.spectral completedSectors).P F)
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) :
    Function.Commute ((A.spectral completedSectors).P F) V ∧
      Function.Commute ((A.spectral completedSectors).P F) V.symm := by
  let P := (A.spectral completedSectors).P F
  let E : Spectrum completedHilbert := (base c).F.energy
  have hE {I : Set ℝ} (hI : MeasurableSet I) : Commute P (E.P I) := by
    rw [← boundedInd E hI]
    exact conversion_spin_energy_commutes A hF (indBB hI)
  have hRow (j : ℕ) (hj : first ≤ j) : Commute P (speciesRow D c s stage ha L j) := by
    have hGate := conversion_spin_gate_commutes (c := c) A hF (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    have hK := hGen j hj
    have hP := hPos j hj
    have hInside := (((hGate.mul_right hP).mul_right hK).mul_right hP).mul_right hGate
    have hN := conversion_spin_energy_commutes (c := c) A hF
      (bbMul (narrow_borel c s j) (narrow_borel c s j))
    have hW := conversion_spin_energy_commutes (c := c) A hF (wide_borel c j)
    exact (((hN.mul_right hInside).mul_right hW).add_right ((hW.mul_right hInside).mul_right hN)).smul_right _
  have hCompress {I : Set ℝ} (hI : MeasurableSet I) (n : ℕ) :
      Commute P (compression D c s stage ha L I first n) :=
    ((hE hI).mul_right (Commute.sum_right _ _ P fun j hj => hRow j (Finset.mem_Ico.mp hj).1)).mul_right (hE hI)
  have hSlab := (rareReturn_outerDyadicSlab_laws hB).1
  have hBound := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  refine sharp_conversion_installed_commutes h hB hL P (fun I hI v => ?_) (fun j v => ?_)
    (fun j v => ?_) (fun j v => ?_)
  · exact DFunLike.congr_fun (hE hI).symm.eq v
  · exact DFunLike.congr_fun (hCompress (hSlab j) _).eq v
  · exact DFunLike.congr_fun (hCompress (hBound j) _).eq v
  · exact DFunLike.congr_fun ((hCompress ((hBound j).inter (hSlab j)) _).add_right
      (hCompress ((hBound j).inter (hSlab (j+1))) _)).eq v

/-- Projection of either signed column retains both hard events when the
unprojected conversion commutes with their spectral tests. -/
theorem sharp_conversion_hard_projection (c : Constants) (T : ℝ) {I : Set ℝ} (hI : MeasurableSet I)
    (U : Unitary completedHilbert completedHilbert) (d : ℝ) (v : completedHilbert.E)
    (hA : ∀ F, MeasurableSet F →
      Function.Commute (((impulseHardGroupObservable c T).spectral completedSectors).P F) U)
    (hTT : ∀ F, MeasurableSet F →
      Function.Commute (((impulseMaxTTObservable c I hI).spectral completedSectors).P F) U) :
    let S := completedSectors
    let E := impulseHardOutsideEnergy S c T
    let P := E.P (Iic d)
    let y := P (U v)
    P y = y ∧
      (∀ F, MeasurableSet F →
        ((impulseHardGroupObservable c T).spectral S).P F y =
          P (U (((impulseHardGroupObservable c T).spectral S).P F v)) ∧
        ((impulseMaxTTObservable c I hI).spectral S).P F y =
          P (U (((impulseMaxTTObservable c I hI).spectral S).P F v))) ∧
      (Supported (base c) v (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ) →
        Supported (base c) y (fun _ k σ => impulseHardGroup c T k σ ∧ ResponseMaxTTIn c I k σ)) := by
  intro S E P y
  let A := impulseHardGroupObservable c T
  let TT := impulseMaxTTObservable c I hI
  have hEvt (F : Set Prop) (hF : MeasurableSet F) :
      (A.spectral S).P F y = P (U ((A.spectral S).P F v)) ∧
      (TT.spectral S).P F y = P (U ((TT.spectral S).P F v)) := by
    refine ⟨?_, ?_⟩
    · exact (impulseOutside_event_commutes A S c measurableSet_Ioi measurableSet_Iic hF (U v)).trans
        (congrArg P (hA F hF v))
    · exact (impulseOutside_event_commutes TT S c measurableSet_Ioi measurableSet_Iic hF (U v)).trans
        (congrArg P (hTT F hF v))
  refine ⟨outer_projection_of_subset E measurableSet_Iic measurableSet_Iic Subset.rfl _, hEvt, ?_⟩
  intro hv
  have hHard : Supported (base c) v (fun _ k σ => A.value k σ) :=
    fun n => (hv n).mono fun _ hk σ hw => (hk σ hw).1
  have hMax : Supported (base c) v (fun _ k σ => TT.value k σ) :=
    fun n => (hv n).mono fun _ hk σ hw => (hk σ hw).2
  have hZa : (A.spectral S).P ({True} : Set Prop)ᶜ v = 0 :=
    (colour_spin_support_iff (x := base c) A v).mp hHard
  have hZb : (TT.spectral S).P ({True} : Set Prop)ᶜ v = 0 :=
    (colour_spin_support_iff (x := base c) TT v).mp hMax
  obtain ⟨hYa,hYb⟩ := hEvt _ (measurableSet_singleton True).compl
  have ha := (colour_spin_support_iff (x := base c) A y).mpr (hYa.trans (by rw [hZa, map_zero, map_zero]; rfl))
  have hb := (colour_spin_support_iff (x := base c) TT y).mpr (hYb.trans (by rw [hZb, map_zero, map_zero]; rfl))
  intro n
  filter_upwards [ha n,hb n] with k hkA hkB σ hw
  exact ⟨hkA σ hw,hkB σ hw⟩

end QG.Scalar.Dynamics.Radiation
