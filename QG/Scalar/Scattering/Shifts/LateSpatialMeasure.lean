import QG.Scalar.Scattering.Shifts.FieldChart
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! The weighted chart fibre at fixed physical spatial momentum. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set MeasurableSpace
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private spectralNormalization lintegral_occupationSpectralMeasure_cartesian
  from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian

private theorem late_spatial_measure_ae_ext {A Y : Type*}
    [MeasurableSpace A] [MeasurableSpace Y] [CountablyGenerated Y]
    {α : Measure A} (ν : Measure Y) [SigmaFinite ν] (M : A → Measure Y)
    (h : ∀ B : Set Y, MeasurableSet B → ∀ᵐ v ∂α, M v B = ν B) :
    ∀ᵐ v ∂α, M v = ν := by
  let C₀ := countableGeneratingSet Y ∪ range (spanningSets ν)
  let C := generatePiSystem C₀
  have h₀ : C₀.Countable := countable_countableGeneratingSet.union (countable_range _)
  have hM₀ (B : Set Y) (hB : B ∈ C₀) : MeasurableSet B := by
    rcases hB with hB | ⟨i, rfl⟩
    · exact measurableSet_countableGeneratingSet hB
    · exact measurableSet_spanningSets ν i
  have hGen : ‹MeasurableSpace Y› = generateFrom C := by
    rw [show C = generatePiSystem C₀ from rfl, generateFrom_generatePiSystem_eq]
    apply le_antisymm
    · rw [← generateFrom_countableGeneratingSet (α := Y)]
      exact generateFrom_mono subset_union_left
    · exact generateFrom_le hM₀
  have hC : C.Countable := by
    apply ((Set.countable_ofPred_finite_subset h₀).image sInter).mono
    intro B hB
    induction hB using generatePiSystem_induction with
    | base B hB =>
      exact ⟨{B}, ⟨finite_singleton B, singleton_subset_iff.mpr hB⟩, sInter_singleton B⟩
    | inter U V hu hv hUV ihu ihv =>
      obtain ⟨U', ⟨hfU, hsU⟩, rfl⟩ := ihu
      obtain ⟨V', ⟨hfV, hsV⟩, rfl⟩ := ihv
      exact ⟨U' ∪ V', ⟨hfU.union hfV, union_subset hsU hsV⟩, sInter_union _ _⟩
  let : Countable C := hC.to_subtype
  have hAll : ∀ᵐ v ∂α, ∀ B : C, M v B = ν B :=
    ae_all_iff.mpr fun B => h B (generatePiSystem_measurableSet hM₀ B B.2)
  filter_upwards [hAll] with v hv
  symm
  exact ext_of_generateFrom_of_iUnion C (spanningSets ν) hGen (isPiSystem_generatePiSystem C₀)
    (iUnion_spanningSets ν) (fun i => subset_generatePiSystem_self C₀ (Or.inr (mem_range_self i)))
    (fun i => (measure_spanningSets_lt_top ν i).ne) (fun B hB => (hv ⟨B, hB⟩).symm)

/-- After inverse scaling to wave vectors, the conditional chart measure is
the Cartesian measure at the corresponding spatial total. -/
theorem late_spatial_measure {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {m r : ℕ} (d : FieldChart μ m) (c : Constants)
    (e : Space3 × Shell r ≃ᵐ Shell (2+m))
    (he : MeasurePreserving e ((volume : Measure Space3).prod volume) volume)
    (hsum : ∀ v y, ∑ i, e (v,y) i = v) :
    ∀ᵐ v : Space3 ∂volume, Measure.map (fun z => c.hbar⁻¹ • d.point (v,z))
      ((μ.restrict {z | (v,z) ∈ d.domain}).withDensity
        fun z => ENNReal.ofReal (jac c (d.point (v,z)) ^ 2)) =
      ENNReal.ofReal (((2*Real.pi)^4 : ℝ)/c.hbar^3) •
        Measure.map (fun y => e (c.hbar⁻¹ • v,y)) (volume : Measure (Shell r)) := by
  let α : Measure Space3 := volume
  let ν : Measure (Shell r) := volume
  let K := ENNReal.ofReal (((2*Real.pi)^4 : ℝ)/c.hbar^3)
  let Q (z : Space3 × X) := c.hbar⁻¹ • d.point z
  let W (p : Shell (2+m)) := ENNReal.ofReal (jac c p ^ 2)
  let P (z : Space3 × X) := (e.symm (Q z)).2
  let D (v : Space3) := {z | (v,z) ∈ d.domain}
  let M (v : Space3) := (μ.restrict (D v)).withDensity (fun z => W (d.point (v,z)))
  have hQ : Measurable Q := (measurable_const_smul _).comp d.measurable
  have hW : Measurable W := by unfold W jac; fun_prop
  have hP : Measurable P := measurable_snd.comp (e.symm.measurable.comp hQ)
  have hD (v : Space3) : MeasurableSet (D v) := (measurable_const.prodMk measurable_id) d.meas
  have hCoord (z : Space3 × X) (hz : z ∈ d.domain) :
      (e.symm (Q z)).1 = c.hbar⁻¹ • z.1 := by
    have ht := d.total_eq z hz
    simp only [total, Prod.snd_sum, nullVec] at ht
    rw [← hsum (e.symm (Q z)).1 (e.symm (Q z)).2, Prod.mk.eta, e.apply_symm_apply]
    simp only [Q, Pi.smul_apply, ← Finset.smul_sum, ht]
  have hJoint (F : Space3 × Shell r → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z in d.domain, W (d.point z) * F (z.1,P z) ∂α.prod μ) =
        K * ∫⁻ z, F z ∂α.prod ν := by
    let S (p : Space3 × Shell r) := (c.hbar • p.1, p.2)
    let G := F ∘ S ∘ e.symm
    have hS : Measurable S := ((measurable_const_smul _).comp measurable_fst).prodMk measurable_snd
    have hG : Measurable G := hF.comp (hS.comp e.symm.measurable)
    have hd : MeasurePreserving d.point ((α.prod μ).restrict d.domain)
        (occupationSpectralMeasure m) := ⟨d.measurable, d.law⟩
    calc
      _ = ∫⁻ z in d.domain, W (d.point z) * G (Q z) ∂α.prod μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem d.meas] with z hz
        change W (d.point z) * F (z.1,P z) =
          W (d.point z) * F (c.hbar • (e.symm (Q z)).1,P z)
        rw [hCoord z hz, smul_inv_smul₀ c.quantum.ne']
      _ = ∫⁻ p, W p * G (c.hbar⁻¹ • p) ∂occupationSpectralMeasure m :=
        hd.lintegral_comp (hW.mul (hG.comp (measurable_const_smul _)))
      _ = spectralNormalization * ∫⁻ p, G p :=
        lintegral_occupationSpectralMeasure_cartesian c m hG
      _ = _ := by
        rw [← he.lintegral_comp hG]
        simp only [G, Function.comp_apply, e.symm_apply_apply]
        rw [← lintegral_map hF hS]
        have hMap : (α.prod ν).map S = ((α.map (c.hbar • ·)).prod ν) := by
          rw [show S = Prod.map (c.hbar • ·) id from rfl]
          simpa only [Measure.map_id] using
            (Measure.map_prod_map α ν (measurable_const_smul c.hbar) (measurable_id (α := Shell r))).symm
        rw [hMap, show α = volume from rfl, Measure.map_addHaar_smul volume c.quantum.ne',
          show Module.finrank ℝ Space3 = 3 from by simp [Space3],
          abs_of_pos (inv_pos.mpr (pow_pos c.quantum _)), Measure.prod_smul_left,
          lintegral_smul_measure, smul_eq_mul, ← mul_assoc, spectralNormalization,
          ← ENNReal.ofReal_mul (by positivity)]
        dsimp only [K]
        rw [div_eq_mul_inv]
  let N (v : Space3) := Measure.map (fun z => P (v,z)) (M v)
  have hTest (B : Set (Shell r)) (hB : MeasurableSet B) : ∀ᵐ v ∂α, N v B = (K • ν) B := by
    let G (z : Space3 × X) := d.domain.indicator (fun z => W (d.point z) * B.indicator 1 (P z)) z
    have hG : Measurable G :=
      ((hW.comp d.measurable).mul ((measurable_one.indicator hB).comp hP)).indicator d.meas
    have hEval (v : Space3) : N v B = ∫⁻ z, G (v,z) ∂μ := by
      have hpv : Measurable (fun z => P (v,z)) := hP.comp (measurable_const.prodMk measurable_id)
      change Measure.map (fun z => P (v,z))
        ((μ.restrict (D v)).withDensity fun z => W (d.point (v,z))) B = _
      rw [Measure.map_apply hpv hB, withDensity_apply _ (hpv hB),
        ← lintegral_indicator (hpv hB), ← lintegral_indicator (hD v)]
      apply lintegral_congr
      intro z
      by_cases hz : (v,z) ∈ d.domain <;> by_cases hPz : P (v,z) ∈ B <;>
        simp [G, Set.indicator, D, hz, hPz]
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (show Measurable (fun v => N v B) by simp_rw [hEval]; exact hG.lintegral_prod_right')
      measurable_const (fun s hs _ => ?_)
    let F : Space3 × Shell r → ℝ≥0∞ := (s ×ˢ B).indicator 1
    let H : Space3 × X → ℝ≥0∞ := (Prod.fst ⁻¹' s).indicator G
    have hH : Measurable H := hG.indicator (measurable_fst hs)
    calc
      _ = ∫⁻ v, ∫⁻ z, H (v,z) ∂μ ∂α := by
        rw [← lintegral_indicator hs]
        apply lintegral_congr
        intro v
        by_cases hv : v ∈ s <;> simp [H, Set.indicator, hv, hEval]
      _ = ∫⁻ z in d.domain, W (d.point z) * F (z.1,P z) ∂α.prod μ := by
        rw [← lintegral_prod _ hH.aemeasurable, ← lintegral_indicator d.meas]
        apply lintegral_congr
        intro z
        by_cases hsz : z.1 ∈ s <;> by_cases hdz : z ∈ d.domain <;>
          by_cases hBz : P z ∈ B <;> simp [H, G, F, Set.indicator, hsz, hdz, hBz]
      _ = K * ∫⁻ z, F z ∂α.prod ν := hJoint F (measurable_one.indicator (hs.prod hB))
      _ = _ := by
        rw [show F = (s ×ˢ B).indicator 1 from rfl, lintegral_indicator_one (hs.prod hB),
          Measure.prod_prod, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
          univ_inter, Measure.smul_apply, smul_eq_mul]
        ac_rfl
  have : SigmaFinite (K • ν) := by
    have hK : K ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← ENNReal.coe_toNNReal hK]
    change SigmaFinite (K.toNNReal • ν)
    infer_instance
  have hN := late_spatial_measure_ae_ext (K • ν) N hTest
  filter_upwards [hN] with v hv
  let g (y : Shell r) := e (c.hbar⁻¹ • v,y)
  have hg : Measurable g := e.measurable.comp (measurable_const.prodMk measurable_id)
  have hpv : Measurable (fun z => P (v,z)) := hP.comp (measurable_const.prodMk measurable_id)
  have hcomp : (fun z => Q (v,z)) =ᵐ[M v] g ∘ (fun z => P (v,z)) := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem (hD v)] with z hz
    have hc := hCoord (v,z) hz
    change Q (v,z) = e (c.hbar⁻¹ • v,(e.symm (Q (v,z))).2)
    rw [← hc, Prod.mk.eta, e.apply_symm_apply]
  change Measure.map (fun z => Q (v,z)) (M v) = K • ν.map g
  rw [Measure.map_congr hcomp, ← Measure.map_map hg hpv, ← show N v = (M v).map _ from rfl,
    hv, Measure.map_smul _ hg.aemeasurable]

end QG.Scalar.Scattering
