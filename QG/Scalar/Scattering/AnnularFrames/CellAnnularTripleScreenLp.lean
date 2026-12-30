import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleSpinChart

/-! Onto screened (L^2) wave coordinates on each sorted cut. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open BindingSourceRotation (spinMix)

variable {X : Type*} [MeasurableSpace X]

set_option maxHeartbeats 800000

/-- Square-integrable labelled waves with every tensor leg screened at the
corresponding physical momentum. -/
def screenedTripleWave (μ : Measure X) (q : X → Shell 3) :
    Submodule ℂ (Lp (FixedTotalSpin 1) 2 μ) where
  carrier := {f | ∀ᵐ z ∂μ, SpinScreened (q z) (f z).ofLp}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero (FixedTotalSpin 1) 2 μ] with z hz
    rw [hz]
    intro l i
    exact screen_zero _
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with z hf hg he
    rw [he]
    intro l i
    exact screen_add (hf l i) (hg l i)
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with z hf he
    rw [he]
    intro l i
    exact screen_smul c (hf l i)

private theorem tripleSpinRotate_add (g : VacancySO3) (v w : FixedTotalSpin 1) :
    tripleSpinRotate g (v + w) = tripleSpinRotate g v + tripleSpinRotate g w := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [tripleSpinRotate, WithLp.ofLp_add, WithLp.ofLp_toLp, spinMix, Pi.add_apply,
    mul_add, Finset.sum_add_distrib]

private theorem tripleSpinRotate_smul (g : VacancySO3) (c : ℂ) (v : FixedTotalSpin 1) :
    tripleSpinRotate g (c • v) = c • tripleSpinRotate g v := by
  apply WithLp.ofLp_injective 2
  funext i
  simp only [tripleSpinRotate, WithLp.ofLp_smul, WithLp.ofLp_toLp, spinMix, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private theorem ae_tripleSpinRotate_norm {μ : Measure X} {p : X → Shell 3}
    (g : X → VacancySO3) (hp : ∀ᵐ z ∂μ, ∀ i, p z i ≠ 0)
    (f : screenedTripleWave μ p) :
    ∀ᵐ z ∂μ, ‖tripleSpinRotate (g z) (f.val z)‖ = ‖f.val z‖ := by
  have hs : ∀ᵐ z ∂μ, SpinScreened (p z) (f.val z).ofLp := f.property
  filter_upwards [hp, hs] with z hpz hsz
  exact norm_tripleSpinRotate (g z) hpz hsz

private theorem memLp_tripleSpinRotate {μ : Measure X} {p : X → Shell 3}
    (g : X → VacancySO3) (hg : Measurable g)
    (hp : ∀ᵐ z ∂μ, ∀ i, p z i ≠ 0) (f : screenedTripleWave μ p) :
    MemLp (fun z => tripleSpinRotate (g z) (f.val z)) 2 μ := by
  have hm : Measurable (fun z => tripleSpinRotate (g z) (f.val z)) :=
    (show Measurable ((fun z : VacancySO3 × FixedTotalSpin 1 => tripleSpinRotate z.1 z.2) ∘
      fun z : X => (g z, f.val z)) from measurable_tripleSpinRotate.comp
        (hg.prodMk (Lp.stronglyMeasurable f.val).measurable))
  exact (Lp.memLp f.val).congr_norm hm.aestronglyMeasurable
    ((ae_tripleSpinRotate_norm g hp f).mono fun _ h => h.symm)

private def tripleSpinRotateClass {μ : Measure X} {p q : X → Shell 3}
    (g : X → VacancySO3) (hg : Measurable g) (hp : ∀ᵐ z ∂μ, ∀ i, p z i ≠ 0)
    (hq : ∀ᵐ z ∂μ, (tripleMatrixRotation (g z)).val ∘ p z = q z)
    (f : screenedTripleWave μ p) : screenedTripleWave μ q := by
  let H := memLp_tripleSpinRotate g hg hp f
  refine ⟨H.toLp _, ?_⟩
  have hs : ∀ᵐ z ∂μ, SpinScreened (p z) (f.val z).ofLp := f.property
  change ∀ᵐ z ∂μ, SpinScreened (q z) ((H.toLp _) z).ofLp
  filter_upwards [MemLp.coeFn_toLp H, hp, hq, hs] with z hz hpz hqz hf
  rw [hz, ← hqz]
  exact tripleSpinRotate_screen (g z) hpz hf

private theorem ae_tripleSpinRotateClass {μ : Measure X} {p q : X → Shell 3}
    (g : X → VacancySO3) (hg : Measurable g) (hp : ∀ᵐ z ∂μ, ∀ i, p z i ≠ 0)
    (hq : ∀ᵐ z ∂μ, (tripleMatrixRotation (g z)).val ∘ p z = q z)
    (f : screenedTripleWave μ p) :
    ⇑(tripleSpinRotateClass g hg hp hq f).val =ᵐ[μ] fun z => tripleSpinRotate (g z) (f.val z) :=
  MemLp.coeFn_toLp (memLp_tripleSpinRotate g hg hp f)

private def rotateScreenedTripleWave {μ : Measure X} {p q : X → Shell 3}
    (g : X → VacancySO3) (hg : Measurable g) (hp : ∀ᵐ z ∂μ, ∀ i, p z i ≠ 0)
    (hq : ∀ᵐ z ∂μ, (tripleMatrixRotation (g z)).val ∘ p z = q z) :
    screenedTripleWave μ p →ₗᵢ[ℂ] screenedTripleWave μ q where
  toFun := tripleSpinRotateClass g hg hp hq
  map_add' f h := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_tripleSpinRotateClass g hg hp hq (f + h),
      ae_tripleSpinRotateClass g hg hp hq f, ae_tripleSpinRotateClass g hg hp hq h,
      Lp.coeFn_add f.val h.val,
      Lp.coeFn_add (tripleSpinRotateClass g hg hp hq f).val (tripleSpinRotateClass g hg hp hq h).val]
      with z hfh hf hh he hs
    change (tripleSpinRotateClass g hg hp hq (f + h)).val z =
      ((tripleSpinRotateClass g hg hp hq f).val + (tripleSpinRotateClass g hg hp hq h).val) z
    rw [hfh, hs, Pi.add_apply, hf, hh]
    change tripleSpinRotate (g z) ((f.val + h.val) z) = _
    rw [he, Pi.add_apply, tripleSpinRotate_add]
  map_smul' a f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_tripleSpinRotateClass g hg hp hq (a • f),
      ae_tripleSpinRotateClass g hg hp hq f, Lp.coeFn_smul a f.val,
      Lp.coeFn_smul a (tripleSpinRotateClass g hg hp hq f).val] with z haf hf he hs
    change (tripleSpinRotateClass g hg hp hq (a • f)).val z =
      (a • (tripleSpinRotateClass g hg hp hq f).val) z
    rw [haf, hs, Pi.smul_apply, hf]
    change tripleSpinRotate (g z) ((a • f.val) z) = _
    rw [he, Pi.smul_apply, tripleSpinRotate_smul]
  norm_map' f := by
    change ‖(tripleSpinRotateClass g hg hp hq f).val‖ = ‖f.val‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    exact (ae_tripleSpinRotateClass g hg hp hq f).mp ((ae_tripleSpinRotate_norm g hp f).mono
      fun z h hz => (congrArg norm hz).trans h)

/-- The physical normalized Haar measure times the cut's exact length measure. -/
def tripleCoefficientMeasure (b : Bool) : Measure (VacancySO3 × sortedTriplePieceLengths b) :=
  vacancySO3Haar.prod (sortedTriplePieceLengthMeasure b)

abbrev TripleBodyScreenLp (b : Bool) :=
  screenedTripleWave (tripleCoefficientMeasure b) (tripleBodyMomentum b ∘ Prod.snd)

abbrev TripleChartScreenLp (b : Bool) :=
  screenedTripleWave (tripleCoefficientMeasure b)
    (fun z => tripleChartMomentum b z.1 z.2)

private def tripleBodyToChart (b : Bool) : TripleBodyScreenLp b →ₗᵢ[ℂ] TripleChartScreenLp b :=
  rotateScreenedTripleWave Prod.fst measurable_fst
    (ae_of_all _ fun z => tripleBodyMomentum_nonzero b z.2)
    (ae_of_all _ fun z => (tripleChartMomentum_body b z.1 z.2).symm)

private theorem tripleChartMomentum_rotate_toBody (b : Bool) (g : VacancySO3)
    (d : sortedTriplePieceLengths b) :
    (tripleMatrixRotation g⁻¹).val ∘ tripleChartMomentum b g d = tripleBodyMomentum b d := by
  calc
    _ = tripleChartMomentum b (g⁻¹ * g) d := (tripleChartMomentum_rotate b g⁻¹ g d).symm
    _ = tripleBodyMomentum b d := congrArg (fun h : VacancySO3 => tripleChartMomentum b h d)
      (inv_mul_cancel g)

private def tripleChartToBody (b : Bool) : TripleChartScreenLp b →ₗᵢ[ℂ] TripleBodyScreenLp b :=
  rotateScreenedTripleWave (μ := tripleCoefficientMeasure b)
    (p := fun z => tripleChartMomentum b z.1 z.2) (q := tripleBodyMomentum b ∘ Prod.snd)
    (fun z => z.1⁻¹) measurable_fst.inv
    (ae_of_all _ fun z => tripleChartMomentum_nonzero b z.1 z.2)
    (ae_of_all _ fun z => tripleChartMomentum_rotate_toBody b z.1 z.2)

theorem ae_tripleBodyToChart (b : Bool) (f : TripleBodyScreenLp b) :
    ⇑(tripleBodyToChart b f).val =ᵐ[tripleCoefficientMeasure b]
      fun z => tripleSpinRotate z.1 (f.val z) := by
  exact ae_tripleSpinRotateClass Prod.fst measurable_fst
    (ae_of_all _ fun z => tripleBodyMomentum_nonzero b z.2)
    (ae_of_all _ fun z => (tripleChartMomentum_body b z.1 z.2).symm) f

theorem ae_tripleChartToBody (b : Bool) (f : TripleChartScreenLp b) :
    ⇑(tripleChartToBody b f).val =ᵐ[tripleCoefficientMeasure b]
      fun z => tripleSpinRotate z.1⁻¹ (f.val z) := by
  exact ae_tripleSpinRotateClass (μ := tripleCoefficientMeasure b)
    (p := fun z => tripleChartMomentum b z.1 z.2) (q := tripleBodyMomentum b ∘ Prod.snd)
    (fun z => z.1⁻¹) measurable_fst.inv
    (ae_of_all _ fun z => tripleChartMomentum_nonzero b z.1 z.2)
    (ae_of_all _ fun z => tripleChartMomentum_rotate_toBody b z.1 z.2) f

/-- Onto isometry between the body-frame screens and the physical screens
over the same Haar-times-length measure. -/
def tripleBodyScreenEquiv (b : Bool) : TripleBodyScreenLp b ≃ₗᵢ[ℂ] TripleChartScreenLp b := by
  apply LinearIsometryEquiv.ofSurjective (tripleBodyToChart b)
  intro f
  refine ⟨tripleChartToBody b f, ?_⟩
  apply Subtype.ext
  apply Lp.ext
  have hs : ∀ᵐ z ∂tripleCoefficientMeasure b,
      SpinScreened (tripleChartMomentum b z.1 z.2) (f.val z).ofLp := f.property
  filter_upwards [ae_tripleBodyToChart b (tripleChartToBody b f), ae_tripleChartToBody b f, hs]
    with z h₁ h₂ hs
  rw [h₁, h₂]
  exact tripleSpinRotate_body_chart_inverse b z.1 z.2 hs

section Pullback
variable {Y : Type*} [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

private def pullbackScreened (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (q : Y → Shell 3) :
    screenedTripleWave ν q →ₗᵢ[ℂ] screenedTripleWave μ (q ∘ e) := by
  let L := Lp.compMeasurePreservingₗᵢ ℂ e he (E := FixedTotalSpin 1) (p := 2)
  let hL (f : screenedTripleWave ν q) : L f.val ∈ screenedTripleWave μ (q ∘ e) := by
    change ∀ᵐ x ∂μ, SpinScreened (q (e x)) ((L f.val) x).ofLp
    have hf : ∀ᵐ y ∂ν, SpinScreened (q y) (f.val y).ofLp := f.property
    filter_upwards [he.quasiMeasurePreserving.ae hf,
      Lp.coeFn_compMeasurePreserving f.val he] with x hs hx
    change (L f.val) x = f.val (e x) at hx
    rwa [hx]
  exact { toFun := fun f => ⟨L f.val, hL f⟩
          map_add' := fun f g => Subtype.ext (L.map_add f.val g.val)
          map_smul' := fun a f => Subtype.ext (L.map_smul a f.val)
          norm_map' := fun f => L.norm_map f.val }

private theorem ae_pullbackScreened (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (q : Y → Shell 3) (f : screenedTripleWave ν q) :
    ⇑(pullbackScreened e he q f).val =ᵐ[μ] f.val ∘ e :=
  Lp.coeFn_compMeasurePreserving f.val he

/-- Pullback through a measure-preserving coordinate equivalence preserves
and identifies the full screened submodule. -/
def pullbackScreenedTripleWave (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (q : Y → Shell 3) :
    screenedTripleWave ν q ≃ₗᵢ[ℂ] screenedTripleWave μ (q ∘ e) := by
  apply LinearIsometryEquiv.ofSurjective (pullbackScreened e he q)
  intro f
  let e' := pullbackScreened e.symm (MeasurePreserving.symm e he) (q ∘ e) f
  have hscreen : e'.val ∈ screenedTripleWave ν q := by
    simpa only [Function.comp_assoc, MeasurableEquiv.self_comp_symm, Function.comp_id] using e'.property
  let f' : screenedTripleWave ν q := ⟨e'.val, hscreen⟩
  refine ⟨f', ?_⟩
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_pullbackScreened e he q f',
    he.quasiMeasurePreserving.ae (ae_pullbackScreened e.symm (MeasurePreserving.symm e he) (q ∘ e) f)]
    with x h₁ h₂
  change (pullbackScreened e he q f').val x = f.val x
  rw [h₁]
  change e'.val (e x) = f.val x
  simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using h₂

end Pullback

abbrev SortedTripleScreenLp (b : Bool) :=
  screenedTripleWave
    (Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3) (occupationRestMeasure 1))
    (Subtype.val : sortedTriplePiece b → Shell 3)

/-- On each sorted cut the ordinary screened wave carrier, with its actual
physical measure, is the full body-screen product wave carrier. -/
def sortedTripleScreenEquiv (b : Bool) : TripleBodyScreenLp b ≃ₗᵢ[ℂ] SortedTripleScreenLp b := by
  let e := sortedTriplePieceChart b
  let p (z : VacancySO3 × sortedTriplePieceLengths b) := tripleChartMomentum b z.1 z.2
  have hp : p ∘ e = (Subtype.val : sortedTriplePiece b → Shell 3) := by
    funext x
    change (e.symm (e x)).val = x.val
    rw [MeasurableEquiv.symm_apply_apply]
  let μ := Measure.comap (Subtype.val : sortedTriplePiece b → Shell 3) (occupationRestMeasure 1)
  let P := pullbackScreenedTripleWave e (sortedTriplePieceChart_measurePreserving b) p
  let Q : screenedTripleWave μ (p ∘ e) ≃ₗᵢ[ℂ] SortedTripleScreenLp b :=
    LinearIsometryEquiv.ofEq _ _ (congrArg (screenedTripleWave μ) hp)
  exact (tripleBodyScreenEquiv b).trans (P.trans Q)

end QG.Scalar.Scattering.AnnularFrame
