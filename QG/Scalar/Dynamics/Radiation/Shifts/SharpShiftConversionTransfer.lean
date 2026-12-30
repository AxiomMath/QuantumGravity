import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard

/-! Transfer of a low outside-energy ceiling through the literal registered rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Scattering
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredConversionRow QG.Scalar.Integration.RegisteredConversionWindow
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesConversion
open Scattering.RadialRegistration (base)
open private conversion_energy_outside_commutes from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionHard
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {H : Hilbert} {X : Spectrum H} {b b' : ℝ}

private theorem conversion_transfer_commute (K : Op H)
    (hK : ∀ t, Function.Commute (X.P (Iic t)) K) : SharpConversionTransfer X 0 K := by
  intro t v hv
  simpa only [add_zero, hv] using hK t v

private theorem conversion_transfer_add {K J : Op H}
    (hK : SharpConversionTransfer X b K) (hJ : SharpConversionTransfer X b J) :
    SharpConversionTransfer X b (K+J) := by
  intro t v hv
  change X.P (Iic (t+b)) (K v + J v) = K v + J v
  rw [map_add, hK t v hv, hJ t v hv]

private theorem conversion_transfer_mul {K J : Op H}
    (hK : SharpConversionTransfer X b K) (hJ : SharpConversionTransfer X b' J) :
    SharpConversionTransfer X (b+b') (K*J) := by
  intro t v hv
  change X.P (Iic (t+(b+b'))) (K (J v)) = K (J v)
  rw [show t+(b+b') = (t+b')+b by ring]
  exact hK _ _ (hJ _ _ hv)

private theorem conversion_transfer_sum {ι : Type*} (J : Finset ι) (K : ι → Op H)
    (hK : ∀ j ∈ J, SharpConversionTransfer X b (K j)) : SharpConversionTransfer X b (∑ j ∈ J, K j) := by
  intro t v hv
  simp only [_root_.sum_apply, _root_.map_sum]
  exact Finset.sum_congr rfl fun j hj => hK j hj t v hv

private theorem conversion_outside_diagonal_commutes (c : Constants) (T : ℝ) (K : Op completedHilbert)
    (q : ∀ n, Shell n → ℂ)
    (hK : ∀ v n, ∀ᵐ k ∂volume, completedSectors.wave n (K v) k = q n k • completedSectors.wave n v k)
    (I : Set ℝ) (hI : MeasurableSet I) :
    Function.Commute ((impulseHardOutsideEnergy completedSectors c T).P I) K := by
  let P := (impulseHardOutsideEnergy completedSectors c T).P I
  have hP (v : completedHilbert.E) (n : ℕ) :
      ∀ᵐ k ∂volume, completedSectors.wave n (P v) k =
        if c.mass*(responseBandSums c (Ioi T) k).1 ∈ I then completedSectors.wave n v k else 0 :=
    impulseOutside_spectral_event completedSectors c measurableSet_Ioi hI v n
  intro v
  apply completedSectors.ext
  intro n
  filter_upwards [hP (K v) n, hP v n, hK (P v) n, hK v n] with k hp hv he hw
  change completedSectors.wave n (P (K v)) k = completedSectors.wave n (K (P v)) k
  rw [hp,he,hw,hv]
  split_ifs <;> simp

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ}
    {a : ℝ} {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}

/-- The literal diagonal tests and total-energy compressions add zero cost
to outside transfer. Each position factor occurs once on either side of
the active Hamiltonian. -/
theorem sharp_conversion_compressed_transfer (D : PairDyads) (c : Constants) (s : Schedule)
    (stage : ℕ → ℕ) {a : ℝ} (ha : 0 < a) (L : ℕ → Op completedHilbert)
    {B : ℝ} (hB : 0 < B) (first : ℕ) (T bPos bGen : ℝ)
    (hL : ∀ j ≥ first, SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T) bPos (L j))
    (hG : ∀ j ≥ first, SharpConversionTransfer (impulseHardOutsideEnergy completedSectors c T) bGen
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) :
    let X := impulseHardOutsideEnergy completedSectors c T
    ∀ j,
      SharpConversionTransfer X (2*bPos+bGen) (Kslab D c s stage ha L B first j) ∧
      SharpConversionTransfer X (2*bPos+bGen) (Kfull D c s stage ha L B first j) ∧
      SharpConversionTransfer X (2*bPos+bGen) (Kdiag D c s stage ha L B first j) := by
  intro X
  let E : Spectrum completedHilbert := (base c).F.energy
  have hE {I : Set ℝ} (hI : MeasurableSet I) : SharpConversionTransfer X 0 (E.P I) :=
    conversion_transfer_commute _ fun t => (conversion_energy_outside_commutes c T I (Iic t)
      hI measurableSet_Iic).symm
  have hBdd {f : ℝ → ℂ} (hf : IsBoundedBorel f) : SharpConversionTransfer X 0 (E.bounded f) :=
    conversion_transfer_commute _ fun t =>
      conversion_outside_diagonal_commutes c T _ (fun _ k => f (freeTotal c.hbar k).1)
        (fun v n => fock_energy_bounded_wave (base c).F hf n v) _ measurableSet_Iic
  have hGate (u p : ℝ) : SharpConversionTransfer X 0 (gate c u p) := by
    refine conversion_transfer_commute _ fun t =>
      conversion_outside_diagonal_commutes c T _ (fun _ k => if eligible c u p k then 1 else 0)
        (fun v n => ?_) (Iic t) measurableSet_Iic
    filter_upwards [gate_wave c u p n v] with k hk
    rw [hk]
    split_ifs <;> simp
  have hRow (j : ℕ) (hj : first ≤ j) : SharpConversionTransfer X (2*bPos+bGen)
      (speciesRow D c s stage ha L j) := by
    let P := gate c (r j) ((stage j : ℝ)^(-(3/4) : ℝ))
    have hP : SharpConversionTransfer X 0 P := hGate _ _
    have hSand := conversion_transfer_mul (conversion_transfer_mul
      (conversion_transfer_mul (conversion_transfer_mul hP (hL j hj)) (hG j hj)) (hL j hj)) hP
    have hSand' : SharpConversionTransfer X (2*bPos+bGen)
        (sandwich c stage j (L j)
          (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))) := by
      rw [show 2*bPos+bGen = (((0+bPos)+bGen)+bPos)+0 by ring]
      exact hSand
    let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
    let W := E.bounded (wide c j)
    let K := sandwich c stage j (L j)
      (stageFockHamiltonian D c (completedSectors.fock c.hbar) ha (r j))
    have hN : SharpConversionTransfer X 0 N := hBdd (bbMul (narrow_borel c s j) (narrow_borel c s j))
    have hW : SharpConversionTransfer X 0 W := hBdd (wide_borel c j)
    have hl := conversion_transfer_mul (conversion_transfer_mul hN hSand') hW
    have hr := conversion_transfer_mul (conversion_transfer_mul hW hSand') hN
    change SharpConversionTransfer X _ ((1/2 : ℂ) • (N*K*W + W*K*N))
    simpa only [zero_add, add_zero] using (conversion_transfer_add hl hr).smul (1/2 : ℂ)
  have hComp {I : Set ℝ} (hI : MeasurableSet I) (n : ℕ) :
      SharpConversionTransfer X (2*bPos+bGen) (compression D c s stage ha L I first n) := by
    have hh := conversion_transfer_sum (Finset.Ico first n) (speciesRow D c s stage ha L)
      (fun j hj => hRow j (Finset.mem_Ico.mp hj).1)
    change SharpConversionTransfer X _ (E.P I * (∑ j ∈ Finset.Ico first n, speciesRow D c s stage ha L j) * E.P I)
    simpa only [zero_add, add_zero] using conversion_transfer_mul (conversion_transfer_mul (hE hI) hh) (hE hI)
  have hI := (rareReturn_outerDyadicSlab_laws hB).1
  have hJ := (rareReturn_outerDyadicBoundaryWindow_laws hB).1
  intro j
  exact ⟨hComp (hI j) _, hComp (hJ j) _, conversion_transfer_add
    (hComp ((hJ j).inter (hI j)) _) (hComp ((hJ j).inter (hI (j+1))) _)⟩

end QG.Scalar.Dynamics.Radiation
