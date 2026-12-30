import QG.Scalar.Integration.Emission.RegisteredInsertedBand
import QG.Scalar.Integration.Emission.RegisteredAdmittedFraction
import QG.Scalar.Integration.Placement.RegisteredOpeningShifts
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

/-! Recover the dyadic energy projection on the symmetric physical
sector and pass it to every closed level of the admitted bank. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredEmission

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw
open Canonical Canonical.PolygonView Canonical.EmissionSpace
open Canonical.BH.IdleLaw (Live Table Feed)
open QG.Scalar.Microscopic.PhysicalPolygonRead (IsOccupied orderedWave ordered_sampling chart_push_ae)
open QG.Scalar.Microscopic.PhysicalPolygonReconstruction (determines)
open QG.Scalar.Microscopic.RadialEmissionBank (PhysicalSources FactorInputs)
open QG.Scalar.Microscopic.OpeningOccupiedRestrictions (AdmittedEnclosure)
open QG.Scalar.Binding (radiusCalibration)
open private mass_pos freeTotal_eq_mass_mul from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {b : Radius} {s : IdleLaw.Setting}
    {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}

/-- The ordered samples determine the spectral cut, including the
character leg. Both vectors have the same occupied chart support. -/
theorem energy_fixed {v : x.H.E} (hocc : IsOccupied A v) {U : Set ℝ} (hU : MeasurableSet U)
    (h : ∀ odd, ∀ᵐ a ∂rows μ odd, a ∈ A.domain odd →
      ∀ n, ∀ᵐ k : Shell n ∂volume, ∀ σ t,
        orderedWave odd n v (A.momenta a) k σ t ≠ 0 →
        c.mass * Body.energy c (insertMomenta c odd (A.momenta a) k) ∈ U) :
    x.F.energy.P U v = v := by
  rw [x.F.totalEnergy U hU]
  let S : Set Four := Prod.fst ⁻¹' U
  have hw (n : ℕ) := x.F.particles S (measurable_fst hU) n v
  have h₁ : IsOccupied A (x.F.charge.P S v) := by
    intro n
    filter_upwards [hocc n, hw n] with k hk hs σ hn
    exact hk σ (fun he => hn (by rw [hs]; split_ifs <;> simp [he]))
  apply determines A _ _ h₁ hocc
  intro odd
  let T := A.momenta '' A.domain odd
  have hs (n : ℕ) := Measure.ae_ae_of_ae_prod ((ordered_sampling c odd n T).ae
    (hw (16 + scalarCount odd + n)))
  filter_upwards [chart_push_ae A (h odd), ae_restrict_mem (A.measurable odd).1,
    ae_all_iff.mpr hs] with q hq hm hS
  have hr : A.momenta (A.read odd q) = q := A.rightInverse odd hm
  rw [hr] at hq
  intro n
  filter_upwards [hq n, hS n] with k hk he σ t
  unfold orderedWave
  rw [he]
  split_ifs with hmem
  · rfl
  · refine (not_ne_iff.mp fun hne => hmem ?_).symm
    change (freeTotal c.hbar (insertMomenta c odd q k)).1 ∈ U
    rw [freeTotal_eq_mass_mul]
    exact hk σ t hne

theorem eventually_placed_band (p : Body.Calibration b) :
    ∃ K ≥ (17 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {s : IdleLaw.Setting}
      {μ : Measure Mat3} {shape : Shape41 → Order} {A : Chart s μ shape}
      {initial : ℕ} {e τ C : ℝ} {F : Mat3 × Space3 → x.H.E} {f : ℝ → Shape41 → ℂ} {v : x.H.E},
      s.1 = j → s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) → mass s initial ≤ 2 * s.2.1 →
      C ≤ r j ^ (1/10:ℝ) → τ ≤ 1/2048 → Residual x p s μ initial e τ C F → Placed x A f F v →
      x.F.energy.P (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5/3:ℝ)))) v = v := by
  obtain ⟨K, hK, hband⟩ := eventually_inserted_band p
  refine ⟨K, hK, ?_⟩
  filter_upwards [hband] with j hj
  intro c x s μ shape A initial e τ C F f v hs hmass hentry hC hτ hF hv
  apply energy_fixed hv.1 measurableSet_Icc
  intro odd
  filter_upwards [QG.Scalar.Binding.HardLarge.placed_wave_support hF hv odd] with a ha hdom n
  filter_upwards [ha hdom n] with k hk σ t hne
  have hb := hj hs hmass hentry hdom hC hτ (hk σ t hne).2
  rw [mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 mass_pos.le, mul_le_mul_of_nonneg_left hb.2 mass_pos.le⟩

/-- The tests needed before the operating data, clock system and fitted
maps have been chosen. Only the residual and the placed tensor enter. -/
def PhysicalTuples (x : Realized c) (C : ℝ) (N : ℕ) (G : ℕ → ℕ → Set x.H.E) : Prop :=
  ∀ d j u, u ∈ G d j → N ≤ j ∧
    ∃ (s : IdleLaw.Setting) (μ : Measure Mat3) (shape : Shape41 → Order) (A : Chart s μ shape)
      (initial : ℕ) (e τ C' : ℝ) (F : Mat3 × Space3 → x.H.E) (f : ℝ → Shape41 → ℂ),
      s.1 = j ∧ s.2.1 ∈ Icc (0.45 * r j) (2.1 * r j) ∧ mass s initial ≤ 2 * s.2.1 ∧
      C' ≤ max C (r j ^ (1/10:ℝ)) ∧ τ ≤ 1/2048 ∧ Residual x radiusCalibration s μ initial e τ C' F ∧ Placed x A f F u

theorem tuples_of_copies {C : ℝ} {N : ℕ} {f : Factors x} {w : Field x}
    {J : ℝ} {barrier : Barrier} {Y : QG.Canonical.BH.System w f J barrier}
    (W : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family Y)
    {feed : ∀ s : Live Y, Feed radiusCalibration (W.table.atKey s)} {IZ : Iso x.H x.H}
    (copies : ∀ s : Live Y, Copies radiusCalibration (W.table.atKey s).initial
      (feed s).bodies.τ (feed s).bodies.C (W.table.atKey s).d (W.table.atKey s).polygonShapes IZ)
    (hfloor : N ≤ Y.clock.s.floor)
    (hC : ∀ s, (feed s).bodies.C ≤ max C (r s.val.1 ^ (1/10:ℝ))) :
    PhysicalTuples x C N (QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := W.table) (feed := feed) copies) := by
  rintro d j u ⟨s, rfl, F, hF, _, f, _, hv⟩
  exact ⟨hfloor.trans s.property.1.1, s.val, _, _, _, _, _, _, _, F, f, rfl, s.property.2.1,
    (W.atKey s).entryBand.2, hC s, (feed s).bodies.range.2.2, hF, hv⟩

def AllDepths (C K : ℝ) (N : ℕ) : Prop :=
  ∀ {c : Constants} {x : Realized c} {S : PhysicalSources x} {E : FactorInputs S}
    (D : AdmittedEnclosure E), PhysicalTuples x C N D.generators →
      ∀ d j v, x.F.energy.P (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5/3:ℝ))))
        (E.source.level d (j, true) v) = E.source.level d (j, true) v

/-- A uniform price and floor before choosing the physical table. The entry bound is the
one in the stationary opening. -/
theorem eventually_admitted_band (C : ℝ) :
    ∃ K ≥ (17 : ℝ), ∀ᶠ N : ℕ in atTop, AllDepths C K N := by
  obtain ⟨K, hK, hband⟩ := eventually_placed_band radiusCalibration
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hband.and (hr.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).eventually_ge_atTop C)))
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN
  intro c x S E D hgen d j v
  let P := x.F.energy.P (Icc (c.mass * r j / 10) (c.mass * (K * r j ^ (5/3:ℝ))))
  refine sub_eq_zero.mp (admitted_level_zero D (T := P - 1) d j ?_ v)
  intro u hu
  obtain ⟨hj, _, _, _, _, _, _, _, _, _, _, hs, hmass, he, hC, hτ, hF, hv⟩ := hgen d j u hu
  have h := hM j (hN.trans hj)
  exact sub_eq_zero.mpr (h.1 hs hmass he (hC.trans (max_le h.2 le_rfl)) hτ hF hv)

end QG.Scalar.Integration.RegisteredEmission
