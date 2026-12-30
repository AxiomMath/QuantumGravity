import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphApprox
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterGraphZero

/-! An odd graph probe has pointwise vanishing affine read in all other modes. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Laboratory
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private modeEnergy from QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
open private radialDerivative_le_energy from QG.Scalar.Measurements.NullFaces.Flux.FaceWardDensity
open private radialPrimitive from QG.Scalar.Measurements.NullFaces.Flux.FaceRadialHalfEnergy

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem stationProbeOnly_read_zero {positive : Bool} {B : ℝ} {F : Profile}
    (hB : 0 < B) (hF : energyDomain positive B F) (j : ModeIndex)
    (hzero : seedMasterModeEnergy positive B F j = 0) : F j = 0 := by
  have hFinite : modeEnergy positive B F j ≠ ⊤ :=
    ((ENNReal.le_tsum (f := modeEnergy positive B F) j).trans_lt hF.2.2).ne
  have hMode : modeEnergy positive B F j = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hFinite
  have hIntegral : (∫⁻ t in Ioo 0 B, ENNReal.ofReal ((deriv (F j) t)^2)) = 0 :=
    le_antisymm ((radialDerivative_le_energy (positive := positive) j).trans_eq hMode) bot_le
  have hAE : deriv (F j) =ᵐ[volume.restrict (Ioo 0 B)] (0 : ℝ → ℝ) := by
    have hg := ((measurable_deriv (F j)).pow_const 2).ennreal_ofReal
    filter_upwards [(lintegral_eq_zero_iff hg).mp hIntegral] with t ht
    exact sq_eq_zero_iff.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp ht) (sq_nonneg _))
  have hIndicator : (Ioo 0 B).indicator (deriv (F j)) =ᵐ[volume] (0 : ℝ → ℝ) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hAE] with t ht
    by_cases ht' : t ∈ Ioo 0 B
    · exact (indicator_of_mem ht' _).trans (ht ht')
    · exact indicator_of_notMem ht' _
  funext t
  have h := radialPrimitive hB (hF.2.1 j) (hF.1.1 j).2 0 t
  rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae hIndicator)] at h
  simp only [Pi.zero_apply, intervalIntegral.integral_zero, (hF.1.1 j).2 0 (by simp),
    sub_zero] at h
  exact h.symm

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- A shallow graph carrying only one odd mode has no other affine read. -/
theorem seedMaster_graphOddOnly {C : ℝ} (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C true →
    ∃ s₀ > 0, ∀ s ∈ Ioc 0 s₀, ∀ {J R A : Source},
      Green c D.g D.field D.slab J R true → Green c D.g D.field D.slab J A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
        energyDomain true D.B (V.read H) →
        ∀ (m : ModeIndex), m.type = .odd → ∀ (f : Profile), (∀ j, j ≠ m → f j = 0) →
          seedMasterGraphTrace s P.rim (V.wave true H) f →
          ∀ j, j ≠ m → V.read H j = 0 := by
  intro D hS
  obtain ⟨U,I,G,hLow⟩ := P.seedMaster_lowGraph hχ hz hS (by simp)
  refine ⟨G.s,G.slope,?_⟩
  intro s hs J R A hR hA V H hF m hm f hOnly hData j hj
  let G' := G.restrict hs
  let X := seedMasterModeEnergy true D.B (V.read H)
  let Y := V.wave true H
  let Z (i : ModeIndex) := seedMasterGraphMode s P.rim (seedMasterAngular true i) (Y i)
  let L := seedMasterGraphLower (32*G.M^2) s P.rim
  have hL : 0 < L := seedMasterGraphLower_pos G.one_le hs.1
  have hBounds := seedMaster_graphMateBounds (X := X) (Z := Z) (L := L)
    (U := seedMasterGraphUpper (32*G.M^2) s P.rim D.B)
    (ok := fun i => IntervalIntegrable (seedMasterGraphDensity s P.rim
      (seedMasterAngular true i) (Y i)) volume 0 P.rim) ?_ ?_
  · have hGraphZero (i : ModeIndex) (hi : i ≠ m) : Z i = 0 := by
      calc
        Z i = ∫ r in (0 : ℝ)..P.rim, (0 : ℝ) := by
          apply intervalIntegral.integral_congr_Ioo_of_le P.rim_pos.le
          intro r hr
          obtain ⟨hVal,hRad,hAng⟩ := hData i r (Ioo_subset_Ioc_self hr)
          simp [seedMasterGraphDensity, Y, hVal, hRad, hAng, hOnly i hi]
        _ = 0 := intervalIntegral.integral_zero
    have hMate : seedMasterMate j ≠ m := by
      intro he
      exact hj (seedMasterMate.injective (he.trans (seedMasterMate_odd hm).symm))
    have hLower := (hBounds j).2.2.1
    rw [hGraphZero j hj, hGraphZero (seedMasterMate j) hMate, add_zero] at hLower
    have hSum := nonpos_of_mul_nonpos_right hLower hL
    have hNonneg := seedMasterModeEnergy_nonneg true D.B (V.read H)
    exact stationProbeOnly_read_zero D.regular.2.2.2.2.2.2.1 hF j
      (le_antisymm ((le_add_of_nonneg_right (hNonneg (seedMasterMate j))).trans hSum) (hNonneg j))
  · rintro i (hi|hi)
    · exact seedMaster_graphOdd P hχ hz G' hR hA V true H hF i hi
    · obtain ⟨hRead,hY,hVertex,hRes⟩ := hLow hR hA V H i hi
      exact seedMaster_graphSingle P hχ hz G' i (Y i) hF hRead hY hVertex
        (fun p hp => hRes p (seedMasterGraphTriangle_mono hs.2 hp))
  · exact fun hl k => seedMaster_graphHigh P hχ hz G' hR hA V true H hF hl k

end QG.Scalar.Measurements.Stations
