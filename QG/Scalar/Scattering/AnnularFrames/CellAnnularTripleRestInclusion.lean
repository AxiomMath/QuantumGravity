import QG.Scalar.Scattering.AnnularFrames.CellAnnularFullRestParity
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseRead
import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseSymmetry
import QG.Scalar.Scattering.AnnularFrames.CellAnnularBodyBoseEquiv

/-! Zero extension of either physical screened Bose triple cut. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open private eLpNorm_two_pow from QG.Scalar.BlackHoles.Records.Outgoing.RotorFubini

set_option backward.isDefEq.respectTransparency false

private def extendTripleCut (b : Bool) (f : triplePhysicalBoseSpace b) (q : Shell 3) : FixedTotalSpin 1 :=
  if h : q ∈ tripleLabelledPiece b then f.val ⟨q, h⟩ else 0

private theorem extendTripleCut_mem (b : Bool) (f : triplePhysicalBoseSpace b)
    (q : tripleLabelledPiece b) : extendTripleCut b f q.val = f.val q :=
  dite_eq_left q.prop

private theorem extendTripleCut_zero (b : Bool) (f : triplePhysicalBoseSpace b)
    {q : Shell 3} (h : q ∉ tripleLabelledPiece b) : extendTripleCut b f q = 0 :=
  dite_eq_right h

private theorem extendTripleCut_memLp (b : Bool) (f : triplePhysicalBoseSpace b) :
    MemLp (extendTripleCut b f) 2 (occupationRestMeasure 1) := by
  let S := tripleLabelledPiece b
  let μ := occupationRestMeasure 1
  have hS := measurableSet_tripleLabelledPiece b
  have hm : MemLp (extendTripleCut b f) 2 (μ.restrict S) := by
    rw [← map_comap_subtype_coe hS, (MeasurableEmbedding.subtype_coe hS).memLp_map_measure_iff]
    convert Lp.memLp f.val using 1
    exact funext (extendTripleCut_mem b f)
  have hEq : S.indicator (extendTripleCut b f) = extendTripleCut b f := by
    funext q
    by_cases hq : q ∈ S
    · exact indicator_of_mem hq _
    · rw [indicator_of_notMem hq, extendTripleCut_zero b f hq]
  rwa [← memLp_indicator_iff_restrict hS.nullMeasurableSet, hEq] at hm

private theorem extendTripleCut_screen (b : Bool) (f : triplePhysicalBoseSpace b) :
    ∀ᵐ q ∂occupationRestMeasure 1, SpinScreened q (extendTripleCut b f q).ofLp := by
  have hS := measurableSet_tripleLabelledPiece b
  have hf := (mem_triplePhysicalBoseSpace_iff b f.val).mp f.property
  have hrest : ∀ᵐ q ∂(occupationRestMeasure 1).restrict (tripleLabelledPiece b),
      SpinScreened q (extendTripleCut b f q).ofLp := by
    apply (ae_restrict_iff_subtype hS).mpr
    filter_upwards [hf.1] with q hq
    rwa [extendTripleCut_mem]
  filter_upwards [(ae_restrict_iff' hS).mp hrest] with q hq
  by_cases hmem : q ∈ tripleLabelledPiece b
  · exact hq hmem
  · rw [extendTripleCut_zero b f hmem]
    exact fun l _ => screen_zero (q l)

private theorem extendTripleCut_perm (b : Bool) (f : triplePhysicalBoseSpace b)
    (σ : Equiv.Perm (Fin 3)) :
    ∀ᵐ q ∂occupationRestMeasure 1, extendTripleCut b f (q ∘ σ) =
      tripleSpinRelabel σ (extendTripleCut b f q) := by
  have hS := measurableSet_tripleLabelledPiece b
  have hf := (mem_triplePhysicalBoseSpace_iff b f.val).mp f.property
  have hrest : ∀ᵐ q ∂(occupationRestMeasure 1).restrict (tripleLabelledPiece b),
      extendTripleCut b f (q ∘ σ) = tripleSpinRelabel σ (extendTripleCut b f q) := by
    apply (ae_restrict_iff_subtype hS).mpr
    filter_upwards [hf.2 σ] with q hq
    change extendTripleCut b f (triplePhysicalPerm b σ q).val =
      tripleSpinRelabel σ (extendTripleCut b f q.val)
    rw [extendTripleCut_mem, extendTripleCut_mem, hq]
  filter_upwards [(ae_restrict_iff' hS).mp hrest] with q hq
  by_cases hmem : q ∈ tripleLabelledPiece b
  · exact hq hmem
  · rw [extendTripleCut_zero b f hmem,
      extendTripleCut_zero b f (fun h => hmem ((tripleLabelledPiece_perm b σ q).mp h)), map_zero]

private def tripleCutLp (b : Bool) (f : triplePhysicalBoseSpace b) :
    Lp (FixedTotalSpin 1) 2 (occupationRestMeasure 1) :=
  (extendTripleCut_memLp b f).toLp _

private theorem ae_tripleCutLp (b : Bool) (f : triplePhysicalBoseSpace b) :
    ⇑(tripleCutLp b f) =ᵐ[occupationRestMeasure 1] extendTripleCut b f :=
  (extendTripleCut_memLp b f).coeFn_toLp

private theorem tripleCutLp_valid (b : Bool) (f : triplePhysicalBoseSpace b) :
    tripleCutLp b f ∈ fixedTotalOccupation 1 (1,0) unitOccupationTotal_future := by
  constructor
  · filter_upwards [ae_tripleCutLp b f, extendTripleCut_screen b f] with q hq hs
    rwa [hq]
  · intro σ
    have h := occupationFibreMeasure_perm_preserving 1 unitOccupationTotal_future σ
    filter_upwards [ae_tripleCutLp b f, h.quasiMeasurePreserving.ae (ae_tripleCutLp b f),
      extendTripleCut_perm b f σ] with q hq hσ hp i
    rw [hq, show tripleCutLp b f (q ∘ σ) = _ from hσ, hp, tripleSpinRelabel_apply]
    exact congrArg (extendTripleCut b f q).ofLp
      (funext fun j => congrArg i (σ.apply_symm_apply j))

private theorem norm_tripleCutLp (b : Bool) (f : triplePhysicalBoseSpace b) :
    ‖tripleCutLp b f‖ = ‖f‖ := by
  let μ := occupationRestMeasure 1
  let S := tripleLabelledPiece b
  have hS := measurableSet_tripleLabelledPiece b
  let F (q : Shell 3) := ‖extendTripleCut b f q‖ₑ ^ 2
  have hF : S.indicator F = F := by
    funext q
    by_cases hq : q ∈ S
    · exact indicator_of_mem hq _
    · dsimp [F]
      rw [indicator_of_notMem hq, extendTripleCut_zero b f hq, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hi : ∫⁻ q, F q ∂μ = ∫⁻ q, ‖f.val q‖ₑ ^ 2 ∂triplePhysicalMeasure b := by
    calc
      _ = ∫⁻ q, S.indicator F q ∂μ := by rw [hF]
      _ = ∫⁻ q in S, F q ∂μ := lintegral_indicator hS _
      _ = _ := by
        rw [← map_comap_subtype_coe hS, (MeasurableEmbedding.subtype_coe hS).lintegral_map]
        exact lintegral_congr fun q =>
          congrArg (fun u : FixedTotalSpin 1 => ‖u‖ₑ ^ 2) (extendTripleCut_mem b f q)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖(extendTripleCut_memLp b f).toLp _‖ ^ 2 = ‖f.val‖ ^ 2
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_pow, ← ENNReal.toReal_pow,
    eLpNorm_two_pow (extendTripleCut_memLp b f).aestronglyMeasurable,
    eLpNorm_two_pow (Lp.aestronglyMeasurable f.val)]
  exact congrArg ENNReal.toReal hi

/-- A cut measured in the literal occupation rest measure is included by zero extension. -/
def tripleCutInclusion (b : Bool) : triplePhysicalBoseSpace b →ₗᵢ[ℂ] UnitRestOccupation 1 where
  toFun f := ⟨tripleCutLp b f, tripleCutLp_valid b f⟩
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    have h : ∀ᵐ q ∂occupationRestMeasure 1,
        q ∈ tripleLabelledPiece b → ∀ hq : q ∈ tripleLabelledPiece b,
          (f.val + g.val) ⟨q,hq⟩ = f.val ⟨q,hq⟩ + g.val ⟨q,hq⟩ := by
      apply (ae_restrict_iff' (measurableSet_tripleLabelledPiece b)).mp
      apply (ae_restrict_iff_subtype (measurableSet_tripleLabelledPiece b)).mpr
      exact (Lp.coeFn_add f.val g.val).mono fun q hq _ => hq
    filter_upwards [ae_tripleCutLp b (f+g), ae_tripleCutLp b f, ae_tripleCutLp b g,
      Lp.coeFn_add (tripleCutLp b f) (tripleCutLp b g), h] with q hfg hf hg ha h
    change tripleCutLp b (f+g) q = (tripleCutLp b f + tripleCutLp b g) q
    rw [hfg, ha, Pi.add_apply, hf, hg]
    by_cases hq : q ∈ tripleLabelledPiece b
    · simpa only [extendTripleCut, dite_eq_left hq, Submodule.coe_add] using h hq hq
    · simp only [extendTripleCut, dite_eq_right hq, zero_add]
  map_smul' a f := by
    apply Subtype.ext
    apply Lp.ext
    have h : ∀ᵐ q ∂occupationRestMeasure 1,
        q ∈ tripleLabelledPiece b → ∀ hq : q ∈ tripleLabelledPiece b,
          (a • f.val) ⟨q,hq⟩ = a • f.val ⟨q,hq⟩ := by
      apply (ae_restrict_iff' (measurableSet_tripleLabelledPiece b)).mp
      apply (ae_restrict_iff_subtype (measurableSet_tripleLabelledPiece b)).mpr
      exact (Lp.coeFn_smul a f.val).mono fun q hq _ => hq
    filter_upwards [ae_tripleCutLp b (a • f), ae_tripleCutLp b f,
      Lp.coeFn_smul a (tripleCutLp b f), h] with q haf hf ha h
    change tripleCutLp b (a • f) q = (a • tripleCutLp b f) q
    rw [haf, ha, Pi.smul_apply, hf]
    by_cases hq : q ∈ tripleLabelledPiece b
    · simpa only [extendTripleCut, dite_eq_left hq, Submodule.coe_smul] using h hq hq
    · simp only [extendTripleCut, dite_eq_right hq, smul_zero]
  norm_map' f := norm_tripleCutLp b f

theorem ae_tripleCutInclusion (b : Bool) (f : triplePhysicalBoseSpace b) :
    ⇑(tripleCutInclusion b f).val =ᵐ[occupationRestMeasure 1] extendTripleCut b f :=
  ae_tripleCutLp b f

theorem ae_tripleCutInclusion_zero (b : Bool) (f : triplePhysicalBoseSpace b) :
    ∀ᵐ q ∂occupationRestMeasure 1, q ∉ tripleLabelledPiece b → (tripleCutInclusion b f).val q = 0 :=
  (ae_tripleCutInclusion b f).mono fun _ hq hm => hq.trans (extendTripleCut_zero b f hm)

end QG.Scalar.Scattering.AnnularFrame
