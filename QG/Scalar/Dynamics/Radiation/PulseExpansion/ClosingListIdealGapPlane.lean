import QG.Scalar.Scattering.DatedPackets.DatedGapOrdered
import QG.Scalar.Scattering.DatedPackets.DatedGapSymmetry
import QG.Scalar.Scattering.Trees.Expansion.FastTreeGap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The Cartesian one-to-two entry of a scheduled gap shell. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering Fields
open private pairMomenta pairMomenta_preserving pairMomenta_apply
  from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private singleShell singleShell_preserving pairTotal_pullback
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private fastTreeGap_plane_coefficient from QG.Scalar.Scattering.Trees.Expansion.FastTreeGap

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {H : Hilbert}

/-- The physical vertex divided by its splitting gap, paired with the ordered
daughter product and the full incident fibre. -/
def pulseGapDensity (c : Constants) (f : Amp) (z : Space3 × Space3) : ℂ :=
  ∑ b : Spins 2, conj (f z.1 (b 0) * f z.2 (b 1)) * ∑ j : Component,
    (relativeEntry_wickShell_physicalVertex c (b 0) (b 1) j (wickVertexPlane z) /
      (rareSplitGap z : ℂ)) * f (z.1 + z.2) j

/-- The complete ordered row controls integrability of the plane density. -/
theorem pulseGapDensity_lab (S : Sectors H) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) {f : Amp} (hf : Amplitude f) :
    let G := fun z => (rareReturn_gapShell cut D n z : ℂ) * pulseGapDensity c f z
    Integrable G ∧
      sectorInner (S.wave 2 (datedGapPower S 2 f))
        (datedGapRow c cut D n (S.wave 1 (datedGapPower S 1 f))) =
        (c.hbar : ℂ)⁻¹ * ∫ z, G z := by
  intro G
  let u := S.wave 2 (datedGapPower S 2 f)
  let v := S.wave 1 (datedGapPower S 1 f)
  let F (k : Shell 2) :=
    ∑ b : Spins 2, conj (u k b) * datedGapRow c cut D n v k b
  have hF : Integrable F :=
    sector_integrable (S.valid 2 _).1 (datedGap_ordered S c cut D n _).1
  have hWave₁ : v =ᵐ[volume] exponentialSector f 1 :=
    (orderedCount_wave_same S 1 _).trans (S.exponential hf 1)
  have hWave₂ : u =ᵐ[volume] exponentialSector f 2 :=
    (orderedCount_wave_same S 2 _).trans (S.exponential hf 2)
  have hParent := (singleShell_preserving.quasiMeasurePreserving.comp pairTotal_pullback).ae_eq_comp hWave₁
  have hTotal := pairTotal_pullback.ae QG.Boson.ae_momentum_ne_zero
  have hGap := pairMomenta_preserving.quasiMeasurePreserving.ae rareSplitGap_pos_ae
  have hEq : F =ᵐ[volume] fun k => (c.hbar : ℂ)⁻¹ * G (pairMomenta k) := by
    filter_upwards [hWave₂, hParent, hTotal, hGap] with k h₂ h₁ hp hg
    change k 0 + k 1 ≠ 0 at hp
    change 0 < rareSplitGap (k 0, k 1) at hg
    have hx : k 0 ≠ 0 := by
      intro he
      simp [rareSplitGap, he] at hg
    have hV (j : Component) :
        v (fun _ => k 0 + k 1) (fun _ => j) = f (k 0 + k 1) j := by
      change v (fun _ => k 0 + k 1) = exponentialSector f 1 (fun _ => k 0 + k 1) at h₁
      rw [congrFun h₁ (fun _ => j)]
      simp [exponentialSector]
    have hroot : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [F, G, h₂, datedGapRow, hV, pairMomenta_apply, pulseGapDensity, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [exponentialSector, Fin.prod_univ_two, Nat.factorial_two, Nat.cast_ofNat,
      map_div₀, Complex.conj_ofReal, fastTreeGap_plane_coefficient c cut D n _ _ _ _ hx hp hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hroot]
  have hbar : (c.hbar : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr c.quantum.ne')
  refine ⟨(integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hbar) G).mp
    ((pairMomenta_preserving.integrable_comp_emb pairMomenta.measurableEmbedding).mp (hF.congr hEq)), ?_⟩
  change (∫ k, F k) = _
  rw [integral_congr_ae hEq,
    pairMomenta_preserving.integral_comp' (fun z => (c.hbar : ℂ)⁻¹ * G z), integral_const_mul]

end QG.Scalar.Dynamics.Radiation
