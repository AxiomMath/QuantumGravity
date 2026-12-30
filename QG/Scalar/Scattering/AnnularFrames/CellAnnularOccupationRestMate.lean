import QG.Scalar.Scattering.AnnularFrames.CellAnnularOccupationRestRotation
import QG.Scalar.Scattering.AnnularFrames.CellAnnularSpectatorBoseRestAction

/-! Conjugated momentum reversal on every screened Bose occupation. -/

noncomputable section

open Filter Function MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding
open BindingSourceRotation (spinMix spinEntry spinWeight)

private def restSpinConjReal (n : ℕ) : FixedTotalSpin n ≃ₗᵢ[ℝ] FixedTotalSpin n :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => Complex.conjLIE)

private def restSpinConj (n : ℕ) : FixedTotalSpin n ≃ₗᵢ⋆[ℂ] FixedTotalSpin n where
  toEquiv := (restSpinConjReal n).toEquiv
  map_add' := (restSpinConjReal n).map_add
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    funext i
    exact map_mul conj c (x.ofLp i)
  norm_map' := (restSpinConjReal n).norm_map

private theorem restSpinConj_apply (n : ℕ) (v : FixedTotalSpin n) :
    restSpinConj n v = WithLp.toLp 2 (fun i => conj (v.ofLp i)) := rfl

private theorem restSpinScreened_conj_neg {m : ℕ} {q : Shell m} {v : Spins m → ℂ}
    (hv : SpinScreened q v) : SpinScreened (-q) (fun i => conj (v i)) := by
  have hn : SpinScreened (-q) v := by
    simpa only [neg_one_smul] using (spinScreened_smul_momenta_iff
      (m := -1) (by norm_num : (-1 : ℝ) ≠ 0)).mpr hv
  intro l i
  refine ⟨fun a b => congrArg conj ((hn l i).1 a b), ?_, fun b => ?_⟩
  · simpa only [map_sum, map_zero] using congrArg conj (hn l i).2.1
  · simpa only [map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg conj ((hn l i).2.2 b)

private theorem occupationRestMeasure_neg (n : ℕ) :
    MeasurePreserving (fun q : Shell (2+n) => -q) (occupationRestMeasure n)
      (occupationRestMeasure n) :=
  occupationRestMeasure_orthogonal (LinearIsometryEquiv.neg ℝ (E := Space3)) n

private abbrev restNegLp (n : ℕ) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (occupationRestMeasure_neg n) (E := FixedTotalSpin n) (p := 2)

private abbrev restConjLp (n : ℕ) :=
  annularMapLp (occupationRestMeasure n) (restSpinConj n).toLinearIsometry

private def restMateAmbient (n : ℕ) (f : RestOccupation n) :
    FixedTotalOccupationAmbient n (1, 0) := restConjLp n (restNegLp n f.val)

private theorem ae_restMateAmbient (n : ℕ) (f : RestOccupation n) :
    ⇑(restMateAmbient n f) =ᵐ[occupationRestMeasure n]
      fun q => WithLp.toLp 2 (fun i => conj ((f.val (-q)).ofLp i)) := by
  have h := ae_annularMapLp (occupationRestMeasure n) (restSpinConj n).toLinearIsometry
    (restNegLp n f.val)
  filter_upwards [h, Lp.coeFn_compMeasurePreserving f.val (occupationRestMeasure_neg n)] with q hq hp
  change restMateAmbient n f q = restSpinConj n (restNegLp n f.val q) at hq
  rw [hq, show restNegLp n f.val q = f.val (-q) from hp, restSpinConj_apply]

private theorem restMateAmbient_valid (n : ℕ) (f : RestOccupation n) :
    FixedTotalOccupationValid n (1, 0) (restMateAmbient n f) := by
  have hf : FixedTotalOccupationValid n (1, 0) f.val := f.property
  constructor
  · filter_upwards [ae_restMateAmbient n f, (occupationRestMeasure_neg n).quasiMeasurePreserving.ae hf.1]
      with q he hs
    rw [he]
    simpa only [neg_neg] using restSpinScreened_conj_neg hs
  · intro σ
    filter_upwards [ae_restMateAmbient n f,
      (occupationFibreMeasure_perm_preserving n unitOccupationTotal_future σ).quasiMeasurePreserving.ae
        (ae_restMateAmbient n f),
      (occupationRestMeasure_neg n).quasiMeasurePreserving.ae (hf.2 σ)] with q h₁ h₂ h₃ i
    change restMateAmbient n f (q ∘ σ) =
      WithLp.toLp 2 (fun j => conj ((f.val (-(q ∘ σ))).ofLp j)) at h₂
    rw [h₁, h₂]
    exact congrArg conj (h₃ i)

private def restMateMap (n : ℕ) : RestOccupation n →ₛₗᵢ[starRingEnd ℂ] RestOccupation n where
  toFun f := ⟨restMateAmbient n f, restMateAmbient_valid n f⟩
  map_add' f g := Subtype.ext (((restConjLp n).comp (restNegLp n)).map_add f.val g.val)
  map_smul' c f := Subtype.ext (((restConjLp n).comp (restNegLp n)).map_smulₛₗ c f.val)
  norm_map' f := ((restConjLp n).norm_map _).trans ((restNegLp n).norm_map f.val)

private theorem restMateMap_involutive (n : ℕ) : Involutive (restMateMap n) := by
  intro f
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_restMateAmbient n (restMateMap n f),
    (occupationRestMeasure_neg n).quasiMeasurePreserving.ae (ae_restMateAmbient n f)] with q h₁ h₂
  change restMateAmbient n f (-q) = WithLp.toLp 2 (fun j => conj ((f.val (-(-q))).ofLp j)) at h₂
  rw [show (restMateMap n (restMateMap n f)).val q = _ from h₁]
  change WithLp.toLp 2 (fun j => conj ((restMateAmbient n f (-q)).ofLp j)) = f.val q
  rw [h₂, neg_neg]
  apply WithLp.ofLp_injective 2
  funext i
  simp only [starRingEnd_self_apply]

/-- The physical antiunitary is Cartesian complex conjugation after reversing
every momentum. -/
def restOccupationMate (n : ℕ) : RestOccupation n ≃ₗᵢ⋆[ℂ] RestOccupation n :=
  LinearIsometryEquiv.ofSurjective (restMateMap n) (restMateMap_involutive n).surjective

theorem ae_restOccupationMate (n : ℕ) (f : RestOccupation n) :
    ⇑(restOccupationMate n f).val =ᵐ[occupationRestMeasure n]
      fun q => WithLp.toLp 2 (fun i => conj ((f.val (-q)).ofLp i)) :=
  ae_restMateAmbient n f

theorem restOccupationMate_involutive (n : ℕ) : Involutive (restOccupationMate n) :=
  restMateMap_involutive n

private theorem spinEntry_conj (R : Space3 ≃ₗᵢ[ℝ] Space3) (i j : Component) :
    conj (spinEntry R i j) = spinEntry R i j := by
  rcases i with ⟨a, b⟩ | _ <;> rcases j with ⟨r, s⟩ | _ <;> simp [spinEntry]

theorem restOccupationMate_commutes (n : ℕ) (g : VacancySO3) :
    Function.Commute (restOccupationMate n) (restOccupationRotation n g) := by
  intro f
  apply Subtype.ext
  apply Lp.ext
  let R := (tripleMatrixRotation g⁻¹).val
  filter_upwards [ae_restOccupationMate n (restOccupationRotation n g f),
    (occupationRestMeasure_neg n).quasiMeasurePreserving.ae (ae_restOccupationRotation n g f),
    ae_restOccupationRotation n g (restOccupationMate n f),
    (occupationRestMeasure_rotation (tripleMatrixRotation g⁻¹) n).quasiMeasurePreserving.ae
      (ae_restOccupationMate n f)] with q h₁ h₂ h₃ h₄
  change (restOccupationRotation n g f).val (-q) =
    WithLp.toLp 2 (spinMix (tripleMatrixRotation g).val (f.val (R ∘ (-q))).ofLp) at h₂
  change (restOccupationMate n f).val (R ∘ q) =
    WithLp.toLp 2 (fun i => conj ((f.val (-(R ∘ q))).ofLp i)) at h₄
  rw [h₁, h₃, h₂, h₄, show R ∘ (-q) = -(R ∘ q) from funext fun i => map_neg R (q i)]
  apply WithLp.ofLp_injective 2
  funext i
  simp only [spinMix, spinWeight, map_sum, map_mul, map_prod, spinEntry_conj]

end QG.Scalar.Scattering.AnnularFrame
