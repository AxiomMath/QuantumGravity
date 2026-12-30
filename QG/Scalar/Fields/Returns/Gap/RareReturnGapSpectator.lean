import QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space

/-! The momentum-conserving splitting block with a common spectator measure. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel

private abbrev SplitPlane := Space3 × Space3

private abbrev splitMeasure {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) :=
  (volume : Measure SplitPlane).prod ν

private abbrev incidentMeasure {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) :=
  (volume : Measure Space3).prod ν

section

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]

private def splitCoordinates (z : SplitPlane × Y) : Space3 × (Space3 × Y) :=
  (z.1.1, (z.1.1 + z.1.2, z.2))

private theorem splitCoordinates_preserving :
    MeasurePreserving (splitCoordinates (Y := Y)) (splitMeasure ν)
      ((volume : Measure Space3).prod (incidentMeasure ν)) := by
  have h := (measurePreserving_prodAssoc (volume : Measure Space3) volume ν).comp
    ((measurePreserving_prod_add (volume : Measure Space3) volume).prod (MeasurePreserving.id ν))
  unfold splitMeasure
  rw [Measure.volume_eq_prod]
  exact h

private theorem splitIncident_quasiPreserving :
    Measure.QuasiMeasurePreserving (fun z : SplitPlane × Y => (splitCoordinates z).2)
      (splitMeasure ν) (incidentMeasure ν) :=
  Measure.quasiMeasurePreserving_snd.comp (splitCoordinates_preserving ν).quasiMeasurePreserving

private def splittingRow (K : SplitPlane × Y → ℂ) (f : Space3 × Y → ℂ) (z : SplitPlane × Y) : ℂ :=
  K z * f (splitCoordinates z).2

private theorem splittingRow_cost {K : SplitPlane × Y → ℂ} (hK : Measurable K)
    {M : Space3 → ℝ} (hM : MemLp M 2 volume) (hbound : ∀ z, ‖K z‖ ≤ ‖M z.1.1‖)
    {f : Space3 × Y → ℂ} (hf : MemLp f 2 (incidentMeasure ν)) :
    MemLp (splittingRow K f) 2 (splitMeasure ν) ∧
      (∫ z, ‖splittingRow K f z‖^2 ∂splitMeasure ν) ≤
        (∫ k, ‖M k‖^2) * (∫ x, ‖f x‖^2 ∂incidentMeasure ν) := by
  let G (p : Space3 × (Space3 × Y)) := ‖M p.1‖ ^ 2 * ‖f p.2‖ ^ 2
  have hG : Integrable G ((volume : Measure Space3).prod (incidentMeasure ν)) :=
    (hM.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
      (hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hmeas : AEStronglyMeasurable (splittingRow K f) (splitMeasure ν) :=
    hK.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving (splitIncident_quasiPreserving ν))
  have hle (z : SplitPlane × Y) : ‖splittingRow K f z‖ ^ 2 ≤ G (splitCoordinates z) := by
    rw [splittingRow, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2) (sq_nonneg _)
  have hcomp := (splitCoordinates_preserving ν).integrable_comp_of_integrable hG
  have hi : Integrable (fun z => ‖splittingRow K f z‖ ^ 2) (splitMeasure ν) :=
    hcomp.mono' (hmeas.norm.pow 2) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  refine ⟨(memLp_two_iff_integrable_sq_norm hmeas).mpr hi, (integral_mono hi hcomp hle).trans_eq ?_⟩
  have hmap := integral_map (splitCoordinates_preserving ν).measurable.aemeasurable
    ((splitCoordinates_preserving ν).map_eq.symm ▸ hG.aestronglyMeasurable)
  rw [(splitCoordinates_preserving ν).map_eq] at hmap
  exact hmap.symm.trans (integral_prod_mul (fun k => ‖M k‖ ^ 2) (fun x => ‖f x‖ ^ 2))

private theorem lp_norm_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    change RCLike.re ⟪f x, f x⟫_ℂ = ‖f x‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖f x‖ : ℝ) : ℂ) ^ 2).re = ‖f x‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re])

variable {K : SplitPlane × Y → ℂ} (hK : Measurable K) {M : Space3 → ℝ}
  (hM : MemLp M 2 volume) (hbound : ∀ z, ‖K z‖ ≤ ‖M z.1.1‖)

include hK hM hbound

private theorem splittingRow_memLp (f : Lp ℂ 2 (incidentMeasure ν)) :
    MemLp (splittingRow K f) 2 (splitMeasure ν) :=
  (splittingRow_cost ν hK hM hbound (Lp.memLp f)).1

private def splittingLinear : Lp ℂ 2 (incidentMeasure ν) →ₗ[ℂ] Lp ℂ 2 (splitMeasure ν) where
  toFun f := (splittingRow_memLp ν hK hM hbound f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(splittingRow_memLp ν hK hM hbound (f + g)).coeFn_toLp,
      (splittingRow_memLp ν hK hM hbound f).coeFn_toLp,
      (splittingRow_memLp ν hK hM hbound g).coeFn_toLp,
      Lp.coeFn_add ((splittingRow_memLp ν hK hM hbound f).toLp _)
        ((splittingRow_memLp ν hK hM hbound g).toLp _),
      (splitIncident_quasiPreserving ν).ae_eq_comp (Lp.coeFn_add f g)] with z hl hf hg hr hfg
    rw [hl, hr, Pi.add_apply, hf, hg]
    change (f + g) (splitCoordinates z).2 = f (splitCoordinates z).2 + g (splitCoordinates z).2 at hfg
    simp only [splittingRow, hfg, mul_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(splittingRow_memLp ν hK hM hbound (a • f)).coeFn_toLp,
      (splittingRow_memLp ν hK hM hbound f).coeFn_toLp,
      Lp.coeFn_smul a ((splittingRow_memLp ν hK hM hbound f).toLp _),
      (splitIncident_quasiPreserving ν).ae_eq_comp (Lp.coeFn_smul a f)] with z hl hf hr haf
    rw [RingHom.id_apply, hl, hr, Pi.smul_apply, hf]
    change (a • f) (splitCoordinates z).2 = a • f (splitCoordinates z).2 at haf
    simp only [splittingRow, haf, smul_eq_mul, mul_left_comm (K z)]

private theorem splittingLinear_bound (f : Lp ℂ 2 (incidentMeasure ν)) :
    ‖splittingLinear ν hK hM hbound f‖ ≤ Real.sqrt (∫ k, ‖M k‖^2) * ‖f‖ := by
  have h := (splittingRow_cost ν hK hM hbound (Lp.memLp f)).2
  have he : ‖splittingLinear ν hK hM hbound f‖ ^ 2 =
      ∫ z, ‖splittingRow K f z‖ ^ 2 ∂splitMeasure ν := by
    rw [lp_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [(splittingRow_memLp ν hK hM hbound f).coeFn_toLp] with z hz
    change ‖((splittingRow_memLp ν hK hM hbound f).toLp _) z‖ ^ 2 = _
    rw [hz]
  have hm : 0 ≤ ∫ k, ‖M k‖^2 := integral_nonneg fun _ => sq_nonneg _
  have hp : 0 ≤ Real.sqrt (∫ k, ‖M k‖^2) * ‖f‖ := by positivity
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) hp
  rwa [he, mul_pow, Real.sq_sqrt hm, lp_norm_sq_integral]

/-- The unsymmetrized upward Wick block preserves the spectator coordinates
and replaces the incident momentum `k+p` by the pair `(k,p)`. -/
def rareReturn_splitBlock : Lp ℂ 2 (incidentMeasure ν) →L[ℂ] Lp ℂ 2 (splitMeasure ν) :=
  (splittingLinear ν hK hM hbound).mkContinuous _ (splittingLinear_bound ν hK hM hbound)

theorem rareReturn_splitBlock_ae (f : Lp ℂ 2 (incidentMeasure ν)) :
    rareReturn_splitBlock ν hK hM hbound f =ᵐ[splitMeasure ν]
      fun z => K z * f (z.1.1 + z.1.2, z.2) :=
  (splittingRow_memLp ν hK hM hbound f).coeFn_toLp

theorem rareReturn_splitBlock_norm :
    ‖rareReturn_splitBlock ν hK hM hbound‖ ≤ Real.sqrt (∫ k, ‖M k‖^2) :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end

end QG.Scalar.Fields
