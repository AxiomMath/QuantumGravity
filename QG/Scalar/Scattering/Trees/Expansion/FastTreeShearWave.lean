import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearPair
import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.PairComparison.PairLossSupport

/-! The symmetric count-two wave of the physical shear. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private config_total from QG.Boson.Removal.Extension
open private fieldJoin_power_pair from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private count_one_iff from QG.Scalar.Scattering.Products.SingleRange
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport

private theorem fastTreeShearRow_congr_ae (c : Constants) (cut : ShearCut)
    {u v : Sector 1} (h : u =ᵐ[volume] v) :
    fastTreeShearRow c cut u =ᵐ[volume] fastTreeShearRow c cut v := by
  have hAdd : Measure.QuasiMeasurePreserving (fun z : Space3 × Space3 => z.1 + z.2)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact quasiMeasurePreserving_add volume volume
  have hOne := (volume_preserving_funUnique (Fin 1) Space3).symm
    (MeasurableEquiv.funUnique (Fin 1) Space3)
  filter_upwards [(hOne.quasiMeasurePreserving.comp
    (hAdd.comp pairMomenta_preserving.quasiMeasurePreserving)).ae h] with k hk
  change u (fun _ => k 0 + k 1) = v (fun _ => k 0 + k 1) at hk
  funext b
  simp only [fastTreeShearRow, hk]

/-- The count-two wave is the symmetrized shear row divided by the ordered split normalization. -/
theorem fastTreeShear_wave {c : Constants} {x : Realized c} (p : Packets x)
    {S : Sectors x.H} {A : Shear c} {T : Op x.H} (hT : OrderedVertex S A T)
    (hF : x.F = S.fock c.hbar) (v : x.H.E) :
    S.wave 2 (T v) =ᵐ[volume]
      ((Real.sqrt 2 : ℂ)⁻¹) • symmetrize (fastTreeShearRow c A.cut (S.wave 1 v)) := by
  have hCount : x.F.number.P {1} (orderedCount S 1 v) = orderedCount S 1 v := by
    apply (count_one_iff (orderedCount S 1 v)).mpr
    rw [hF]
    exact fun _ hn => orderedCount_wave_other S hn v
  obtain ⟨u, hu, hv⟩ := (single_range p (orderedCount S 1 v)).mp hCount
  have hTred : T v = T (p.single u) := by rw [← hv, hT.input]
  have hParent : S.wave 1 (p.single u) =ᵐ[volume] S.wave 1 v := by
    rw [← hv]
    exact orderedCount_wave_same S 1 v
  let Q := fastTreeShearRow c A.cut (S.wave 1 (p.single u))
  have hQ : Ordered Q := fastTreeShear_ordered S c A (p.single u)
  obtain ⟨w, hw, hwOther⟩ := Fields.single_sector S (ordered_symmetrize hQ)
  let d : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hRoot : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : orderedCount S 2 (T (p.single u)) = d • w := by
    apply eqByTotal (config_total S)
    intro r
    let f := configuration r
    let P := productLabel ![f, f]
    have hLabel : addSlot (oneBody f) (oneBody f) = P := by
      funext k b
      simp only [P, productLabel, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl
    have hPair := fastTreeShear_pair p hT hF (config_valid r) (config_valid r) hu
    rw [← orderedPower_single p S hF r, orderedOpening, ContinuousLinearMap.comp_apply,
      fieldOpening_pair] at hPair
    change (Real.sqrt 2 : ℂ) * sectorInner (addSlot (oneBody f) (oneBody f))
      (S.wave 2 (T (p.single u))) = sectorInner P Q at hPair
    rw [hLabel] at hPair
    have hRead := congrArg (d * ·) hPair
    change d * ((Real.sqrt 2 : ℂ) * sectorInner P (S.wave 2 (T (p.single u)))) =
      d * sectorInner P Q at hRead
    rw [← mul_assoc, show d * (Real.sqrt 2 : ℂ) = 1 from inv_mul_cancel₀ hRoot, one_mul] at hRead
    have hPower := fieldJoin_power_pair S 2 r (T (p.single u))
    rw [orderedPower, ← (orderedCount S 2).adjoint_inner_right, orderedCount_adjoint] at hPower
    have hExp : exponentialSector f 2 = d • P := by
      funext k b
      simp [exponentialSector, P, productLabel, Fin.prod_univ_two, d, div_eq_inv_mul]
    rw [hPower, inner_smul_right, Fields.sector_only_pairing S hwOther,
      sectorInner_congr (S.exponential (config_valid r) 2) hw,
      sectorInner_symmetrize_right (exponential_valid (config_valid r) 2) hQ.1]
    change sectorInner (exponentialSector f 2) (S.wave 2 (T (p.single u))) =
      d * sectorInner (exponentialSector f 2) Q
    rw [hExp, sector_smul_left, sector_smul_left, hRead, mul_left_comm]
  rw [hTred]
  refine (orderedCount_wave_same S 2 (T (p.single u))).symm.trans ?_
  rw [he]
  exact (S.wave_smul 2 d w).trans
    ((hw.trans (symmetrize_ae_congr (fastTreeShearRow_congr_ae c A.cut hParent))).const_smul d)

end QG.Scalar.Scattering
