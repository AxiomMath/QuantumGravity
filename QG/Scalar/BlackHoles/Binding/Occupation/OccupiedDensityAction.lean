import QG.Scalar.BlackHoles.Binding.Occupation.NativeSelected

/-! Covariance under the native half-density transport. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel.BH QG.Canonical
open QG.ScalarModel hiding Index
open scoped ENNReal

namespace QG.Scalar.Binding.OccupiedDensityAction

open NativeAmbient (Eligible Row)
open NativeRows (Index multiplier)

/-- Reversal preserves the half-density when it preserves both fine-label laws. -/
theorem multiplier_reverse {ρ μ : Measure Front.Fine} [SigmaFinite ρ] [IsFiniteMeasure μ]
    (h : ρ ≪ μ) (hρ : MeasurePreserving Front.reverse ρ ρ)
    (hμ : MeasurePreserving Front.reverse μ μ) :
    ∀ᵐ q ∂μ, multiplier ρ μ (Front.reverse q) = multiplier ρ μ q := by
  let e : Front.Fine ≃ᵐ Front.Fine := {
    toFun := Front.reverse
    invFun := Front.reverse
    left_inv := Front.reversal
    right_inv := Front.reversal
    measurable_toFun := hμ.measurable
    measurable_invFun := hμ.measurable }
  have hRN := e.measurableEmbedding.rnDeriv_map_aux h
  change (fun q => (ρ.map Front.reverse).rnDeriv (μ.map Front.reverse) (Front.reverse q)) =ᵐ[μ]
    ρ.rnDeriv μ at hRN
  rw [hρ.map_eq, hμ.map_eq] at hRN
  exact hRN.mono fun _ hq => congrArg (fun a : ℝ≥0∞ => Real.sqrt a.toReal) hq

private theorem transport {H : Hilbert} {ρ μ : Measure Front.Fine}
    [SigmaFinite ρ] [IsFiniteMeasure μ] (h : ρ ≪ μ)
    {T : Front.Fine → Front.Fine} (hT : T = Front.reverse ∨ T = id)
    (hρ : MeasurePreserving T ρ ρ) (hμ : MeasurePreserving Front.reverse μ μ)
    (U : Unitary H H) (D : Space3 ≃ₗᵢ[ℝ] Space3) {a b : Index → H.E}
    (he : ∀ᵐ p : Index ∂ρ.prod volume, a p = U (b (T p.1, D p.2))) :
    ∀ᵐ p : Index ∂μ.prod volume,
      (multiplier ρ μ p.1 : ℂ) • a p =
        U ((multiplier ρ μ (T p.1) : ℂ) • b (T p.1, D p.2)) := by
  have hMul : ∀ᵐ q ∂μ, multiplier ρ μ (T q) = multiplier ρ μ q := by
    rcases hT with rfl | rfl
    · exact multiplier_reverse h hρ hμ
    · exact ae_of_all _ fun _ => rfl
  have hMulProd := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure Space3))).ae hMul
  filter_upwards [NativeDensity.ae_of_density_ne_zero h he, hMulProd] with p hp hq
  change multiplier ρ μ (T p.1) = multiplier ρ μ p.1 at hq
  rw [map_smul, hq]
  by_cases hz : (ρ.rnDeriv μ p.1).toReal = 0
  · simp [multiplier, hz]
  · rw [hp hz]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {e : ℝ} {ρread : Measure Mat3} {C : Front.Centre}
  (read : QG.Canonical.BH.Front.Read B e ρread C)
  (σ : ℕ → ℝ → ℝ → Measure Row) (hσ : ∀ j b z, Eligible B j b z → SFinite (σ j b z))
  (S : SpatialInput.Residual x)
  (hfinite : ∀ j b z, Eligible B j b z → SigmaFinite (NativeSelected.law σ j b z))
  {T : Front.Fine → Front.Fine} (hT : T = Front.reverse ∨ T = id)
  (hρ : ∀ j b z, Eligible B j b z →
    MeasurePreserving T (NativeSelected.law σ j b z) (NativeSelected.law σ j b z))
  (U L : Unitary x.H x.H) (D : Space3 ≃ₗᵢ[ℝ] Space3)

local notation "μ" => NativePreplacement.measure read σ hσ

include hfinite hT hρ in
/-- Full-column covariance passes from eligible rows to every parameter of
the common native spatial read. -/
theorem full
    (he : ∀ j b z, Eligible B j b z → ∀ v, ∀ᵐ p : Index ∂(NativeSelected.law σ j b z).prod volume,
      S.full j b z (L v) p = U (S.full j b z v (T p.1, D p.2)))
    (j : ℕ) (b z : ℝ) (v : x.H.E) :
    ∀ᵐ p : Index ∂(μ).prod volume,
      (NativeSelected.spatial read σ hσ S).full j b z (L v) p =
        U ((NativeSelected.spatial read σ hσ S).full j b z v (T p.1, D p.2)) := by
  let k := NativeSelected.select B j b z
  let _ : SigmaFinite (NativeSelected.law σ j k.val.1 k.val.2) := hfinite j k.val.1 k.val.2 k.property
  exact transport (ρ := NativeSelected.law σ j k.val.1 k.val.2)
    (NativePreplacement.row_dominated read σ hσ k.property) hT
    (hρ j k.val.1 k.val.2 k.property) (NativePreplacement.reverse read σ hσ) U D
    (he j k.val.1 k.val.2 k.property v)

include hfinite hT hρ in
/-- Read covariance passes through the same selected half-density. -/
theorem read_covariant
    (he : ∀ j b z, Eligible B j b z → ∀ v, ∀ᵐ p : Index ∂(NativeSelected.law σ j b z).prod volume,
      S.read j b z (L v) p = U (S.read j b z v (T p.1, D p.2)))
    (j : ℕ) (b z : ℝ) (v : x.H.E) :
    ∀ᵐ p : Index ∂(μ).prod volume,
      (NativeSelected.spatial read σ hσ S).read j b z (L v) p =
        U ((NativeSelected.spatial read σ hσ S).read j b z v (T p.1, D p.2)) := by
  let k := NativeSelected.select B j b z
  let _ : SigmaFinite (NativeSelected.law σ j k.val.1 k.val.2) := hfinite j k.val.1 k.val.2 k.property
  exact transport (ρ := NativeSelected.law σ j k.val.1 k.val.2)
    (NativePreplacement.row_dominated read σ hσ k.property) hT
    (hρ j k.val.1 k.val.2 k.property) (NativePreplacement.reverse read σ hσ) U D
    (he j k.val.1 k.val.2 k.property v)

end QG.Scalar.Binding.OccupiedDensityAction
