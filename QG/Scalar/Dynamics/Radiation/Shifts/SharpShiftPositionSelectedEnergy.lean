import QG.Scalar.Integration.LocalTests.RegisteredNearbyOuter
import QG.Scalar.Integration.LocalTests.RegisteredTransferGraph
import QG.Scalar.Integration.LocalTests.RegisteredTransferEdge
import QG.Scalar.Integration.LocalTests.RegisteredVisibleSum

/-! The actual species position test has unit physical energy width on
the isolated species band at the registered count cap. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical FourierTransform InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Scalar.Scattering
open QG.Canonical.RadialDelay
open QG.Scalar.Microscopic.BandFockProduct (InRegion)
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries (speciesBand speciesBand_measurable)

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Integration.RegisteredNearby

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

open private toShell toShell_preserving positionCoord from QG.Canonical.RadialDelay
open private energy_wave from QG.Scalar.Scattering.LowerClock.LowerClockGate
open private fourier_coordinate_ae from QG.Scalar.Scattering.Delay.RadialDelayMotionCoordinates
open private energySpread_inner_zero from QG.Scalar.Integration.LocalTests.RegisteredTransferEdge
open private project_union from QG.Scalar.Integration.LocalTests.RegisteredVisibleSum

private theorem selected_coordinate_support {c : Constants} (x : Realized c)
    {n : ℕ} (s : Spins n) {S : Set ℝ} (hS : MeasurableSet S) (v : x.H.E)
    (hv : x.F.energy.P S v = v) :
    ∀ᵐ z ∂volume, (𝓕 (positionCoord x s v) : Lp ℂ 2 (volume : Measure (Position n))) z ≠ 0 →
      (freeTotal c.hbar (toShell z)).1 ∈ S := by
  have hWave := energy_wave x hS n v
  rw [hv] at hWave
  filter_upwards [fourier_coordinate_ae x s v,
    (toShell_preserving n).quasiMeasurePreserving.ae hWave] with z hCoord hCut
  intro hNonzero
  by_contra hOutside
  change x.F.wave n v (toShell z) =
    (if (freeTotal c.hbar (toShell z)).1 ∈ S then x.F.wave n v (toShell z) else 0) at hCut
  rw [ite_eq_right hOutside] at hCut
  exact hNonzero (hCoord.trans (congrFun hCut s))

private theorem selected_nearbyFull_pairing {c : Constants} (x : Realized c) (g : Bump)
    (D : ℝ) (N : ℕ)
    (hSpread : ∀ n ≤ N, EnergySpread c 1 (nearbyMultiplier c g D (Finset.univ : Finset (Fin n))))
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSep : ∀ e ∈ S, ∀ f ∈ T, 1 ≤ |e - f|)
    (u v : x.H.E) (hu : x.F.energy.P S u = u) (hv : x.F.energy.P T v = v)
    (hN : finiteCount x N v) :
    ⟪u, nearbyFull x g D v⟫_ℂ = 0 := by
  have hSector (n : ℕ) : ⟪u, nearbySector x g n D v⟫_ℂ = 0 := by
    by_cases hn : n ≤ N
    · rw [nearbySector_inner]
      refine Finset.sum_eq_zero fun s _ => ?_
      exact energySpread_inner_zero c _ (hSpread n hn) hT hSep _ _
        (selected_coordinate_support x s hS u hu) (selected_coordinate_support x s hT v hv)
    · have hNot : (n : ℝ) ∉ Iic (N : ℝ) := fun h => hn (Nat.cast_le.mp (mem_Iic.mp h))
      have hCut := DFunLike.congr_fun (nearbySector_number x g n D (measurableSet_Iic (a := (N : ℝ)))) v
      rw [ite_eq_right hNot] at hCut
      change nearbySector x g n D (x.F.number.P (Iic (N : ℝ)) v) = 0 at hCut
      rw [hN] at hCut
      rw [hCut, inner_zero_right]
  exact ((nearbyFull_sum x g D v).mapL (innerSL ℂ u)).unique (hasSum_zero.congr_fun hSector)

private theorem selected_nearbyFull_energy {c : Constants} (x : Realized c) (g : Bump)
    (D : ℝ) (N : ℕ)
    (hSpread : ∀ n ≤ N, EnergySpread c 1 (nearbyMultiplier c g D (Finset.univ : Finset (Fin n))))
    (t : ℝ) (v : x.H.E) (hN : finiteCount x N v) (hv : x.F.energy.P (Iic t) v = v) :
    x.F.energy.P (Iic (t + 1)) (nearbyFull x g D v) = nearbyFull x g D v := by
  let E := x.F.energy
  let S := (Iic (t + 1))ᶜ
  let y := nearbyFull x g D v
  let u := E.P S y
  have hS : MeasurableSet S := measurableSet_Iic.compl
  have hu : E.P S u = u := by
    have h := DFunLike.congr_fun (E.inter S S hS hS) y
    rw [inter_self] at h
    exact h.symm
  have hSep (e : ℝ) (he : e ∈ S) (f : ℝ) (hf : f ∈ Iic t) : 1 ≤ |e - f| := by
    have he' : t + 1 < e := lt_of_not_ge he
    rw [abs_of_nonneg (by linarith only [he', mem_Iic.mp hf])]
    linarith only [he', mem_Iic.mp hf]
  have hPair := selected_nearbyFull_pairing x g D N hSpread hS measurableSet_Iic hSep u v hu hv hN
  have hSelf : ⟪u, u⟫_ℂ = ⟪u, y⟫_ℂ := by
    change ⟪u, E.P S y⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, (E.symm S hS).adjoint_eq, hu]
  have hZero : u = 0 := inner_self_eq_zero.mp (hSelf.trans hPair)
  have hUnion := project_union E (measurableSet_Iic (a := t + 1)) hS disjoint_compl_right y
  rw [show Iic (t + 1) ∪ S = univ from union_compl_self _, E.unit, one_apply_eq_self,
    show E.P S y = 0 from hZero, add_zero] at hUnion
  exact hUnion.symm

private theorem selected_bandScreen_energy {c : Constants} {V : Set Space3}
    (hV : MeasurableSet V) {S : Set ℝ} (hS : MeasurableSet S)
    (v : completedHilbert.E) :
    (base c).F.energy.P S (bandScreen c V v) = bandScreen c V ((base c).F.energy.P S v) := by
  apply wave_extensionality (base c).F
  intro n
  filter_upwards [energy_wave (base c) hS n (bandScreen c V v),
    bandScreen_wave c hV n v, bandScreen_wave c hV n ((base c).F.energy.P S v),
    energy_wave (base c) hS n v] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  by_cases hEnergy : (freeTotal c.hbar k).1 ∈ S <;> by_cases hBand : ∀ j, k j ∈ V <;>
    simp [hEnergy, hBand]

/-- Every species distance beyond the pointwise threshold preserves the
registered band count cap and transfers every incident free-energy cutoff
by one physical energy unit. -/
theorem speciesTest_count_energy_distances (c : Constants) (g : Bump) :
    ∃ floor : ℕ → ℝ, ∀ (D : ℕ → ℝ), floor ≤ D → ∀ (j : ℕ) (v : completedHilbert.E),
      InRegion (base c) (speciesBand c j) v →
      finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ v →
      finiteCount (base c) ⌊(r j) ^ (4 : ℕ)⌋₊ (speciesTest c g D j v) ∧
      ∀ t : ℝ, (base c).F.energy.P (Iic t) v = v →
        (base c).F.energy.P (Iic (t + 1)) (speciesTest c g D j v) = speciesTest c g D j v := by
  let N (j : ℕ) := ⌊(r j) ^ (4 : ℕ)⌋₊
  choose floor hFloor using fun j => eventually_atTop.mp
    (nearbyMultiplier_energy c g (N j) (w := 1) zero_lt_one)
  refine ⟨floor, ?_⟩
  intro D hD j v hRegion hCount
  let hV := speciesBand_measurable c j
  refine ⟨?_, ?_⟩
  · have h := nearbyLift_count hV g (D j) (N j) v hRegion
    rw [hCount] at h
    exact h.symm
  · intro t hEnergy
    have hSpread (n : ℕ) (hn : n ≤ N j) :
        EnergySpread c 1 (nearbyMultiplier c g (D j) (Finset.univ : Finset (Fin n))) :=
      hFloor j (D j) (hD j) n Finset.univ (by simpa using hn)
    change (base c).F.energy.P (Iic (t + 1)) (nearbyLift c hV g (D j) v) =
      nearbyLift c hV g (D j) v
    rw [nearbyLift_read hV g (D j) hRegion]
    have hScreen := selected_bandScreen_energy (c := c) hV (measurableSet_Iic (a := t + 1))
      (nearbyFull (base c) g (D j) v)
    exact hScreen.trans (congrArg (bandScreen c (speciesBand c j))
      (selected_nearbyFull_energy (base c) g (D j) (N j) hSpread t v hCount hEnergy))

end QG.Scalar.Dynamics.Radiation
