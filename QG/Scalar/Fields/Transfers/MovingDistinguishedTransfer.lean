import QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

/-! The distinguished midpoint transfer, integrated over the soft slots
with the hard momentum translated on its original Lebesgue measure. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel
open private regularIntegralMul_le_sqrt from QG.Scalar.Fields.Energy.Traces.RegularSpatialPairFourier

variable {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]

private def movingTransferMomentum {Y : Type*} (q : Y → Space3)
    (p : Y × (Space3 × X)) : Y × (Space3 × X) :=
  (p.1, (p.2.1 + q p.1, p.2.2))

private theorem movingTransferMomentum_preserving {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} {ρ : Measure X} [SigmaFinite ρ] {q : Y → Space3} (hq : Measurable q) :
    MeasurePreserving (movingTransferMomentum (X := X) q)
      (ν.prod (volume.prod ρ)) (ν.prod (volume.prod ρ)) := by
  have hm : Measurable (movingTransferMomentum (X := X) q) :=
    measurable_fst.prodMk ((measurable_snd.fst.add (hq.comp measurable_fst)).prodMk measurable_snd.snd)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro y
  let t (p : Space3 × X) := (p.1 + q y, p.2)
  have ht : MeasurePreserving t (volume.prod ρ) (volume.prod ρ) :=
    (measurePreserving_add_right (volume : Measure Space3) (q y)).prod (MeasurePreserving.id ρ)
  change (volume.prod ρ) (t ⁻¹' (Prod.mk y ⁻¹' s)) = (volume.prod ρ) (Prod.mk y ⁻¹' s)
  rw [← Measure.map_apply ht.measurable (measurable_prodMk_left hs), ht.map_eq]

private def movingTransferOrder (A B Z : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Z] : (A × Z) × B ≃ᵐ (A × B) × Z :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl A).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

private theorem movingTransferOrder_preserving (μ : Measure A) (ν : Measure B) {Z : Type*}
    [MeasurableSpace Z] (η : Measure Z) [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite η] :
    MeasurePreserving (movingTransferOrder A B Z) ((μ.prod η).prod ν) ((μ.prod ν).prod η) := by
  have hSwap : MeasurePreserving (MeasurableEquiv.prodComm (α := Z) (β := B))
      (η.prod ν) (ν.prod η) := Measure.measurePreserving_swap
  exact (measurePreserving_prodAssoc μ ν η).symm.comp
    (((MeasurePreserving.id μ).prod hSwap).comp (measurePreserving_prodAssoc μ η ν))

/-- The output of a midpoint kernel on the hard momentum and two
sets of soft coordinates. Remaining coordinates are untouched. -/
def movingDistinguishedTransfer (ν : Measure B) (q : A × B → Space3)
    (K : (A × (Space3 × X)) × B → ℂ) (v : B × (Space3 × X) → ℂ)
    (p : A × (Space3 × X)) : ℂ :=
  ∫ b, K (p,b) * v (b,(p.2.1 + q (p.1,b),p.2.2)) ∂ν

set_option maxHeartbeats 1000000 in
/-- A square-integrable majorant in the active soft variables gives the
same bound as an ordinary Hilbert–Schmidt contraction. The distinguished
variable undergoes its exact momentum transfer, with no extra volume
or dependence on any spectator measure. -/
private theorem movingDistinguished_transfer_bound_aux (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ} {v : B × (Space3 × X) → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod (volume.prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν)) (hv : MemLp v 2 (ν.prod (volume.prod ρ)))
    (hMajor : ∀ᵐ p ∂(μ.prod (volume.prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    (∀ᵐ p ∂μ.prod (volume.prod ρ),
      Integrable (fun b => K (p,b) * v (b,(p.2.1 + q (p.1,b),p.2.2))) ν) ∧
    MemLp (movingDistinguishedTransfer ν q K v) 2 (μ.prod (volume.prod ρ)) ∧
      (∫ p, ‖movingDistinguishedTransfer ν q K v p‖^2 ∂μ.prod (volume.prod ρ)) ≤
        (∫ p, ‖D p‖^2 ∂μ.prod ν) * (∫ p, ‖v p‖^2 ∂ν.prod (volume.prod ρ)) := by
  let η := (volume : Measure Space3).prod ρ
  let U (p : (A × (Space3 × X)) × B) := v (p.2,(p.1.2.1 + q (p.1.1,p.2),p.1.2.2))
  let D' (p : (A × (Space3 × X)) × B) := D (p.1.1,p.2)
  let F (p : (A × (Space3 × X)) × B) := K p * U p
  let G (a : A) := ∫ b, ‖D (a,b)‖^2 ∂ν
  let W (p : A × (Space3 × X)) := ∫ b, ‖U (p,b)‖^2 ∂ν
  let C := ∫ p, ‖v p‖^2 ∂ν.prod η
  have hOrder := movingTransferOrder_preserving μ ν η
  have hS := movingTransferMomentum_preserving (ν := μ.prod ν) (ρ := ρ) hq
  have hU : AEStronglyMeasurable U ((μ.prod η).prod ν) :=
    (((hv.aestronglyMeasurable.comp_snd).comp_quasiMeasurePreserving
      (measurePreserving_prodAssoc μ ν η).quasiMeasurePreserving).comp_quasiMeasurePreserving
      hS.quasiMeasurePreserving).comp_quasiMeasurePreserving hOrder.quasiMeasurePreserving
  have hF : AEStronglyMeasurable F ((μ.prod η).prod ν) := hK.mul hU
  have hDInt := hD.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hG : Integrable G μ := hDInt.integral_prod_left
  have hPa (a : A) : MeasurePreserving (movingTransferMomentum (X := X) (q ∘ Prod.mk a))
      (ν.prod η) (ν.prod η) :=
    movingTransferMomentum_preserving (hq.comp measurable_prodMk_left)
  have hV := hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hUa (a : A) : Integrable (fun p : B × (Space3 × X) => ‖U ((a,p.2),p.1)‖^2) (ν.prod η) :=
    (hPa a).integrable_comp_of_integrable hV
  have hSliceInt (a : A) : Integrable (fun z => W (a,z)) η := (hUa a).integral_prod_right
  have hSlice (a : A) : (∫ z, W (a,z) ∂η) = C := calc
    _ = ∫ p : B × (Space3 × X), ‖U ((a,p.2),p.1)‖^2 ∂ν.prod η :=
      (integral_prod_symm _ (hUa a)).symm
    _ = _ := by
      change (∫ p, ‖v (movingTransferMomentum (q ∘ Prod.mk a) p)‖^2 ∂ν.prod η) = _
      have he := integral_map (hPa a).measurable.aemeasurable
        (f := fun p => ‖v p‖^2) (by rw [(hPa a).map_eq]; exact hV.aestronglyMeasurable)
      rw [(hPa a).map_eq] at he
      exact he.symm
  have hUi : ∀ᵐ p ∂μ.prod η, Integrable (fun b => ‖U (p,b)‖^2) ν := by
    let U' := hU.mk U
    have he : ∀ᵐ p ∂μ.prod η, ∀ᵐ b ∂ν, U (p,b) = U' (p,b) :=
      Measure.ae_ae_of_ae_prod hU.ae_eq_mk
    have he' := Measure.ae_ae_of_ae_prod he
    have hm : MeasurableSet {p : A × (Space3 × X) | Integrable (fun b => ‖U' (p,b)‖^2) ν} :=
      measurableSet_integrable (f := fun p b => ‖U' (p,b)‖^2) (hU.stronglyMeasurable_mk.norm.pow 2)
    have hU'i := (Measure.ae_prod_iff_ae_ae hm).mpr
      (he'.mono fun a ha => ((hUa a).prod_left_ae.and ha).mono fun z hz =>
        hz.1.congr (hz.2.mono fun _ hb => congrArg (fun z : ℂ => ‖z‖^2) hb))
    exact (hU'i.and he).mono fun p hp => hp.1.congr (hp.2.mono fun _ hb => congrArg (fun z : ℂ => ‖z‖^2) hb.symm)
  have hDi : ∀ᵐ p ∂μ.prod η, MemLp (fun b => D' (p,b)) 2 ν := by
    have hRow : ∀ᵐ a ∂μ, MemLp (fun b => D (a,b)) 2 ν := by
      filter_upwards [hD.aestronglyMeasurable.prodMk_left,hDInt.prod_right_ae] with a ha hb
      exact (memLp_two_iff_integrable_sq_norm ha).mpr hb
    exact Measure.quasiMeasurePreserving_fst.ae hRow
  have hRow : ∀ᵐ p ∂μ.prod η, Integrable (fun b => F (p,b)) ν := by
    filter_upwards [hK.prodMk_left,hU.prodMk_left,hUi,hDi,
      Measure.ae_ae_of_ae_prod hMajor] with p hk hu huInt hd hp
    have hu₂ := (memLp_two_iff_integrable_sq_norm hu).mpr huInt
    exact (hd.mono hk hp).integrable_mul hu₂
  have hPoint : ∀ᵐ p ∂μ.prod η, ‖∫ b, F (p,b) ∂ν‖^2 ≤ G p.1 * W p := by
    filter_upwards [hK.prodMk_left,hU.prodMk_left,hUi,hDi,Measure.ae_ae_of_ae_prod hMajor] with p hk hu huInt hd hm
    have hu₂ : MemLp (fun b => U (p,b)) 2 ν := (memLp_two_iff_integrable_sq_norm hu).mpr huInt
    have hk₂ : MemLp (fun b => K (p,b)) 2 ν := hd.mono hk hm
    have h₀ := regularIntegralMul_le_sqrt hk₂.norm hu₂.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have h₁ : (∫ b, ‖K (p,b)‖^2 ∂ν) ≤ G p.1 :=
      integral_mono_ae (hk₂.integrable_norm_pow (by decide)) (hd.integrable_norm_pow (by decide))
        (hm.mono fun b hb => pow_le_pow_left₀ (norm_nonneg _) hb 2)
    have h₂ := (norm_integral_le_integral_norm (fun b => F (p,b))).trans
      ((show (∫ b, ‖F (p,b)‖ ∂ν) ≤ _ by simpa only [F,norm_mul] using h₀).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h₁) (Real.sqrt_nonneg _)))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  have hGW : Integrable (fun p : A × (Space3 × X) => G p.1 * W p) (μ.prod η) := by
    have hW : AEStronglyMeasurable W (μ.prod η) := (hU.norm.pow 2).integral_prod_right'
    have hGW : AEStronglyMeasurable (fun p : A × (Space3 × X) => G p.1 * W p) (μ.prod η) :=
      hG.aestronglyMeasurable.comp_fst.mul hW
    apply (integrable_prod_iff hGW).mpr
    refine ⟨ae_of_all _ fun a => ?_, ?_⟩
    · change Integrable (fun z => G a * W (a,z)) η
      exact (hSliceInt a).const_mul (G a)
    · have hEq (a : A) : (∫ z, ‖G a * W (a,z)‖ ∂η) = G a * C := by
        have hG₀ : 0 ≤ G a := integral_nonneg fun _ => sq_nonneg _
        have hW₀ (z : Space3 × X) : 0 ≤ W (a,z) := integral_nonneg fun _ => sq_nonneg _
        simp only [Real.norm_of_nonneg (mul_nonneg hG₀ (hW₀ _)),
          integral_const_mul, hSlice]
      simp_rw [hEq]
      exact hG.mul_const C
  have hOut := hF.integral_prod_right'
  have hInt : Integrable (fun p => ‖∫ b, F (p,b) ∂ν‖^2) (μ.prod η) :=
    hGW.mono' (hOut.norm.pow 2) (hPoint.mono fun _ hp => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hp)
  refine ⟨hRow,(memLp_two_iff_integrable_sq_norm hOut).mpr hInt, ?_⟩
  calc
    _ ≤ ∫ p : A × (Space3 × X), G p.1 * W p ∂μ.prod η := integral_mono_ae hInt hGW hPoint
    _ = _ := by
      rw [integral_prod _ hGW]
      simp_rw [integral_const_mul, hSlice, integral_mul_const, G, integral_prod _ hDInt]
      rfl

/-- The translated contraction has its Hilbert–Schmidt price on
the original product measure. -/
theorem movingDistinguished_transfer_bound (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ} {v : B × (Space3 × X) → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod (volume.prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν)) (hv : MemLp v 2 (ν.prod (volume.prod ρ)))
    (hMajor : ∀ᵐ p ∂(μ.prod (volume.prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    MemLp (movingDistinguishedTransfer ν q K v) 2 (μ.prod (volume.prod ρ)) ∧
      (∫ p, ‖movingDistinguishedTransfer ν q K v p‖^2 ∂μ.prod (volume.prod ρ)) ≤
        (∫ p, ‖D p‖^2 ∂μ.prod ν) * (∫ p, ‖v p‖^2 ∂ν.prod (volume.prod ρ)) :=
  (movingDistinguished_transfer_bound_aux μ ν ρ hq hK hD hv hMajor).2

/-- The Bochner integral defining the contraction exists on almost
every outgoing fibre. -/
theorem movingDistinguished_transfer_integrable (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ} {v : B × (Space3 × X) → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod (volume.prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν)) (hv : MemLp v 2 (ν.prod (volume.prod ρ)))
    (hMajor : ∀ᵐ p ∂(μ.prod (volume.prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    ∀ᵐ p ∂μ.prod (volume.prod ρ),
      Integrable (fun b => K (p,b) * v (b,(p.2.1 + q (p.1,b),p.2.2))) ν :=
  (movingDistinguished_transfer_bound_aux μ ν ρ hq hK hD hv hMajor).1

end QG.Scalar.Fields
