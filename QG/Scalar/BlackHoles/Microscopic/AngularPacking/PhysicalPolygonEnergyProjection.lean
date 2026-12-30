import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedDepths
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
import QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyLower
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyUpper
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalSelectedEmissionCopies

/-! Transfer a kinetic energy bound on the original inserted rows to the
physical PVM on the full closed span of polygon copies. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Canonical.PolygonView QG.Canonical.EmissionSpace
open QG.Canonical.BH.IdleLaw (Feed Live Table)
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonEnergyProjection

open PhysicalPolygonRead (IsOccupied orderedWave chart_push_ae ordered_sampling)
open QG.Scalar.Binding.HardLarge (placed_wave_support)
open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {s : IdleLaw.Setting}
  {μ : Measure Mat3} {shape : Shape41 → Order}

private def kineticBand (c : Constants) (lo hi : ℝ) : Set ℝ :=
  Icc (c.mass * lo) (c.mass * hi)

private theorem energy_wave (lo hi : ℝ) (n : ℕ) (v : x.H.E) :
    ∀ᵐ k : Shell n ∂volume,
      x.F.wave n (x.F.energy.P (kineticBand c lo hi) v) k =
        if Body.energy c k ∈ Icc lo hi then x.F.wave n v k else 0 := by
  have hBand : MeasurableSet (kineticBand c lo hi) := measurableSet_Icc
  rw [x.F.totalEnergy (kineticBand c lo hi) hBand]
  filter_upwards [x.F.particles (Prod.fst ⁻¹' kineticBand c lo hi)
    (measurable_fst hBand) n v] with k hk
  have he : freeTotal c.hbar k ∈ Prod.fst ⁻¹' kineticBand c lo hi ↔
      Body.energy c k ∈ Icc lo hi := by
    change (freeTotal c.hbar k).1 ∈ kineticBand c lo hi ↔ _
    rw [freeTotal_eq_mass_mul]
    exact and_congr (mul_le_mul_iff_right₀ mass_pos) (mul_le_mul_iff_right₀ mass_pos)
  rw [hk, if_congr he rfl rfl]

private theorem occupied_energy {A : Chart s μ shape} {v : x.H.E} (h : IsOccupied A v)
    (lo hi : ℝ) : IsOccupied A (x.F.energy.P (kineticBand c lo hi) v) := by
  intro n
  filter_upwards [h n, energy_wave lo hi n v] with k hk hw σ hn
  have hne : x.F.wave n v k σ ≠ 0 := by
    intro hz
    apply hn
    rw [hw]
    split_ifs
    · exact hz
    · rfl
  exact hk σ hne

/-- A band test read on every original inserted row fixes the physical
wave on the same band. The occupied reconstruction includes all
permutations and both scalar parities. -/
theorem fixes_of_inserted {A : Chart s μ shape} {v : x.H.E} (hOcc : IsOccupied A v)
    (lo hi : ℝ)
    (bounds : ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        let q := insertMomenta c odd (A.momenta a) k
        x.F.wave (16 + scalarCount odd + n) v q (insertSpins odd t σ) ≠ 0 →
        Body.energy c q ∈ Icc lo hi) :
    x.F.energy.P (Icc (c.mass * lo) (c.mass * hi)) v = v := by
  apply PhysicalPolygonReconstruction.determines A _ _ (occupied_energy hOcc lo hi) hOcc
  intro odd
  let T := A.momenta '' A.domain odd
  have hCap : ∀ᵐ q ∂(momenta odd).restrict T, ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
      let w := insertMomenta c odd q k
      x.F.wave (16 + scalarCount odd + n) v w (insertSpins odd t σ) ≠ 0 →
        Body.energy c w ∈ Icc lo hi := by
    filter_upwards [chart_push_ae A (bounds odd), ae_restrict_mem (A.measurable odd).1]
      with q hq hMem
    have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hMem
    intro n
    simpa only [hr] using hq n
  have hSamples (n : ℕ) := Measure.ae_ae_of_ae_prod
    ((ordered_sampling c odd n T).ae (energy_wave lo hi (16 + scalarCount odd + n) v))
  filter_upwards [hCap, ae_all_iff.mpr hSamples] with q hq hs
  intro n
  filter_upwards [hq n, hs n] with k hk hw σ t
  unfold orderedWave
  rw [hw]
  split_ifs with he
  · rfl
  · exact (not_ne_iff.mp (fun hn => he (hk σ t hn))).symm

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  {T : Table B} {feed : ∀ s : Live B, Feed p (T.atKey s)} {IZ : Iso x.H x.H}
  (copies : ∀ s : Live B, EmissionSpace.Copies p (T.atKey s).initial
    (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ)

/-- The continuous physical projection fixes the whole admitted copy,
including infinite coherent sums, once it fixes its actual generators. -/
theorem level_fixed {d j : ℕ} (lo hi : ℝ)
    (bounds : ∀ s : Live B, s.val.1 = j → ∀ u ∈ (copies s).generators d,
      x.F.energy.P (Icc (c.mass * lo) (c.mass * hi)) u = u) (v : x.H.E) :
    x.F.energy.P (Icc (c.mass * lo) (c.mass * hi)) (PhysicalAdmittedDepths.level copies d j v) =
      PhysicalAdmittedDepths.level copies d j v := by
  let Q := x.F.energy.P (Icc (c.mass * lo) (c.mass * hi)) - (1 : Op x.H)
  have hspan : PhysicalAdmittedDepths.space copies d j ≤ Q.toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ Q.isClosed_ker
    apply Submodule.span_le.mpr
    rintro u ⟨s, hj, hu⟩
    exact sub_eq_zero.mpr (bounds s hj u hu)
  exact sub_eq_zero.mp (hspan (Submodule.starProjection_apply_mem _ v))

section Selected

open PhysicalPolygonResidualSupport (Windows)
open RadialEmissionBank (PhysicalSources)

variable (A : PhysicalStationaryOpening.Family B)
  (G : ∀ s : Live B, Feed p (A.table.atKey s))
  (windows : ∀ s : Live B, Windows s.val (G s).bodies.C)

/-- One pair of constants encloses every admitted depth of the original
mixed source in its ordinary Fock energy PVM. -/
theorem source_admitted_bands (S : PhysicalSources x) :
    ∃ lo ∈ Ioc (0 : ℝ) 8, ∃ hi ≥ (17 : ℝ), ∀ d j v,
      let u := (PhysicalSelectedEmissionCopies.source A G windows S).level d (j, true) v
      x.F.energy.P (Icc (c.mass * lo * r j) (c.mass * hi * r j ^ (5 / 3 : ℝ))) u = u := by
  obtain ⟨lo, hlo, hLower⟩ := PhysicalPolygonEnergyLower.inserted_energy_lower A p
  let hi := max 17 (PhysicalPolygonEnergyUpper.upperConstant p)
  refine ⟨lo, hlo, hi, le_max_left _ _, fun d j v => ?_⟩
  simp only [mul_assoc]
  apply level_fixed (PhysicalPolygonCopyShift.copies A G windows)
  intro key hkey u hu
  obtain ⟨g, hg, z, profile, hgRange, hPlaced⟩ := hu
  refine fixes_of_inserted hPlaced.1 _ _ (fun odd => ?_)
  filter_upwards [placed_wave_support hg hPlaced odd] with a ha
  intro hDom n
  filter_upwards [ha hDom n] with k hk σ t q hWave
  obtain ⟨_, hAllowed⟩ := hk σ t hWave
  rw [← hkey]
  exact ⟨hLower key (G key).bodies.range.2.2 (windows key) hDom hAllowed,
    (PhysicalPolygonEnergyUpper.inserted_energy_le A G key (windows key).bodyBound hDom hAllowed).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by unfold r; positivity) _))⟩

end Selected

end QG.Scalar.Microscopic.PhysicalPolygonEnergyProjection
