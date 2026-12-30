import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPositionOutside

/-! A finite-band-count realization can supply the position energy bound
on the original conversion, through exact agreement on the physical gate. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Recognition hiding sandwich
open QG.Scalar.Microscopic.BandFockProduct
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredConversionGate QG.Scalar.Integration.RegisteredConversionRow
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Scattering (finiteCount_iff finiteCount_mono)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private number_project_finiteCount from QG.Scalar.Integration.LocalTests.RegisteredVisibleHidden

private theorem position_band_eq_of_finiteCount {c : Constants} {U : Set Space3}
    (hU : MeasurableSet U) (A C : Op (bandSpace c U)) (N : ℕ)
    (hLocal : ∀ w : completedHilbert.E, InRegion (base c) U w → finiteCount (base c) N w →
      bandLift c hU A w = bandLift c hU C w)
    (v : completedHilbert.E) (hv : finiteCount (base c) N v) :
    bandLift c hU A v = bandLift c hU C v := by
  let P := (base c).F.number.P (Iic (N : ℝ))
  have hEq : (bandLift c hU A).comp P = (bandLift c hU C).comp P := by
    apply ContinuousLinearMap.ext_on (join_dense (x := base c) hU)
    rintro _ ⟨v₀, w, hv₀, hw, rfl⟩
    let hLeft (k : Fin (N+1)) :=
      inRegion_project hv₀ ShellObservable.number (measurableSet_singleton (k.val : ℝ))
    let hRight (k : Fin (N+1)) := inRegion_project hw ShellObservable.number
      (measurableSet_Iic (a := ((N-k.val : ℕ) : ℝ)))
    let term (k : Fin (N+1)) : completedHilbert.E := join hU (hLeft k) (hRight k)
    have hSum : P (join hU hv₀ hw) = ∑ k, term k := join_count hU hv₀ hw N
    change bandLift c hU A (P (join hU hv₀ hw)) = bandLift c hU C (P (join hU hv₀ hw))
    rw [hSum, map_sum (bandLift c hU A), map_sum (bandLift c hU C)]
    refine Finset.sum_congr rfl fun k _ => ?_
    let hCut : MeasurableSet (Iic ((N-k.val : ℕ) : ℝ)) := measurableSet_Iic
    have hCount := finiteCount_mono (Nat.sub_le N k.val)
      (number_project_finiteCount c hCut Subset.rfl w)
    obtain ⟨hz, hA⟩ := bandLift_join hU A (hLeft k) (hRight k)
    obtain ⟨hz', hC⟩ := bandLift_join hU C (hLeft k) (hRight k)
    change bandLift c hU A (join hU (hLeft k) (hRight k)) =
      bandLift c hU C (join hU (hLeft k) (hRight k))
    rw [hA, hC]
    congr 1
    exact hLocal _ (hRight k) hCount
  have he := DFunLike.congr_fun hEq v
  change bandLift c hU A (P v) = bandLift c hU C (P v) at he
  rwa [show P v = v from hv] at he

private theorem position_gate_finiteCount (c : Constants) (j : ℕ) (p : ℝ) (v : completedHilbert.E) :
    finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ (gate c (r j) p v) := by
  apply (finiteCount_iff (x := base c) _ _).mpr
  intro n hn
  have hPow : 0 ≤ (r j) ^ (4 : ℕ) := by positivity
  have hN := (Nat.floor_lt hPow).mp hn
  filter_upwards [gate_wave c (r j) p n v] with k hk
  change completedSectors.wave n (gate c (r j) p v) k = 0
  rw [hk, ite_eq_right (fun h => hN.not_ge h.2.1)]

variable {c : Constants} {D : PairDyads} {s : Schedule} {stage : ℕ → ℕ}
  {a : ℝ} {ha : 0 < a} {B : ℝ} {first : ℕ} {V : Unitary completedHilbert completedHilbert}

/-- Agreement after the existing gate on the right determines both position
slots by self-adjointness. All three compressed generators and the installed
signed unitary law then agree for the same `V`. -/
theorem sharp_position_installed_gate_congr
    (A C : ∀ j, Op (bandSpace c (speciesBand c j)))
    (hA : ∀ j, IsSelfAdjoint (A j)) (hC : ∀ j, IsSelfAdjoint (C j))
    (hGate : ∀ j ≥ first, let P := gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
      speciesLift c A j * P = speciesLift c C j * P) :
    (Installed D c s stage ha (speciesLift c A) B first V ↔
      Installed D c s stage ha (speciesLift c C) B first V) ∧
    ∀ j, Kslab D c s stage ha (speciesLift c A) B first j =
        Kslab D c s stage ha (speciesLift c C) B first j ∧
      Kfull D c s stage ha (speciesLift c A) B first j =
        Kfull D c s stage ha (speciesLift c C) B first j ∧
      Kdiag D c s stage ha (speciesLift c A) B first j =
        Kdiag D c s stage ha (speciesLift c C) B first j := by
  have hRow (j : ℕ) (hj : first ≤ j) :
      speciesRow D c s stage ha (speciesLift c A) j =
        speciesRow D c s stage ha (speciesLift c C) j := by
    let P := gate c (r j) ((stage j : ℝ) ^ (-(3 / 4) : ℝ))
    have hRight : speciesLift c A j * P = speciesLift c C j * P := hGate j hj
    have hP : IsSelfAdjoint P := (gate_project c _ _).1
    have hLeft := congrArg star hRight
    simp only [star_mul, hP.star_eq, (speciesLift_self A hA j).star_eq,
      (speciesLift_self C hC j).star_eq] at hLeft
    have hSandwich (K : Op completedHilbert) :
        sandwich c stage j (speciesLift c A j) K = sandwich c stage j (speciesLift c C j) K := by
      calc
        _ = (P * speciesLift c A j) * K * (speciesLift c A j * P) := by
          simp only [sandwich, P, mul_assoc]
        _ = (P * speciesLift c C j) * K * (speciesLift c C j * P) := by
          rw [hRight]
          exact congrArg (fun L : Op completedHilbert => L * K * (speciesLift c C j * P)) hLeft
        _ = _ := by simp only [sandwich, P, mul_assoc]
    simp only [speciesRow, row, hSandwich]
  have hComp (I : Set ℝ) (n : ℕ) :
      compression D c s stage ha (speciesLift c A) I first n =
        compression D c s stage ha (speciesLift c C) I first n := by
    unfold compression
    rw [Finset.sum_congr rfl (fun j hj => hRow j (Finset.mem_Ico.mp hj).1)]
  have hSlab (j : ℕ) : Kslab D c s stage ha (speciesLift c A) B first j =
      Kslab D c s stage ha (speciesLift c C) B first j :=
    hComp (rareReturn_outerDyadicSlab B j) (last c B first j)
  have hFull (j : ℕ) : Kfull D c s stage ha (speciesLift c A) B first j =
      Kfull D c s stage ha (speciesLift c C) B first j :=
    hComp (rareReturn_outerDyadicBoundaryWindow B j) (last c B first j)
  have hDiag (j : ℕ) : Kdiag D c s stage ha (speciesLift c A) B first j =
      Kdiag D c s stage ha (speciesLift c C) B first j := by
    simp only [Kdiag, hComp]
  exact ⟨by simp only [QG.Scalar.Integration.RegisteredSpeciesBlocks.Installed, hSlab, hFull, hDiag],
    fun j => ⟨hSlab j, hFull j, hDiag j⟩⟩

/-- To reuse the original conversion with a finite-count position
compression, agreement is only tested on isolated species band inputs
through the count already present in the physical gate. -/
theorem sharp_position_gate_eq_of_species_count
    (A C : ∀ j, Op (bandSpace c (speciesBand c j))) (j : ℕ) (p : ℝ)
    (hLocal : ∀ w : completedHilbert.E, InRegion (base c) (speciesBand c j) w →
      finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ w → speciesLift c A j w = speciesLift c C j w) :
    speciesLift c A j * gate c (r j) p = speciesLift c C j * gate c (r j) p := by
  ext v : 1
  exact position_band_eq_of_finiteCount (speciesBand_measurable c j) (A j) (C j) _ hLocal _
    (position_gate_finiteCount c j p v)

end QG.Scalar.Dynamics.Radiation
