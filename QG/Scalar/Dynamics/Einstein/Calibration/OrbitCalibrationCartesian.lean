import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianPairing
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialRelabel
import Mathlib.Logic.Equiv.Fin.Rotate

/-! The exact Cartesian pairing in exterior-first coordinates. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering
open Canonical.CellFrame (atSpatial)
open private atSpatial_eq_snoc from QG.Scalar.Scattering.Reserves.ReserveSpatialFibre
open private trialIncomingChart trialIncomingChart_preserving trialShellSnoc from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianRow
open private trialWaveVector_toSpatial_measurePreserving from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianPairing

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

private theorem orbit_calibration_fibre_measurable (c : Constants) {m n : ℕ}
    (σ : Equiv.Perm (Fin (m+1))) (ρ : Equiv.Perm (Fin (n+1))) :
    Measurable (fun z : Space3 × (Shell m × Shell n) =>
      (z.1, trialSpatialFibrePerm c z.1 σ z.2.1, trialSpatialFibrePerm c z.1 ρ z.2.2)) := by
  refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
    (Measurable.of_eval fun i => ?_))
  · exact (measurable_pi_apply (σ i.castSucc)).comp ((measurable_atSpatial c m).comp
      (measurable_fst.prodMk measurable_snd.fst))
  · exact (measurable_pi_apply (ρ i.castSucc)).comp ((measurable_atSpatial c n).comp
      (measurable_fst.prodMk measurable_snd.snd))

private def orbitCalibrationFibre (c : Constants) {m n : ℕ}
    (σ : Equiv.Perm (Fin (m+1))) (ρ : Equiv.Perm (Fin (n+1))) :
    Space3 × (Shell m × Shell n) ≃ᵐ Space3 × (Shell m × Shell n) where
  toFun z := (z.1, trialSpatialFibrePerm c z.1 σ z.2.1, trialSpatialFibrePerm c z.1 ρ z.2.2)
  invFun z :=
    (z.1, trialSpatialFibrePerm c z.1 σ⁻¹ z.2.1, trialSpatialFibrePerm c z.1 ρ⁻¹ z.2.2)
  left_inv z := Prod.ext rfl (Prod.ext
    ((trialSpatialFibrePermEquiv c z.1 σ).symm_apply_apply z.2.1)
    ((trialSpatialFibrePermEquiv c z.1 ρ).symm_apply_apply z.2.2))
  right_inv z := Prod.ext rfl (Prod.ext
    ((trialSpatialFibrePermEquiv c z.1 σ).apply_symm_apply z.2.1)
    ((trialSpatialFibrePermEquiv c z.1 ρ).apply_symm_apply z.2.2))
  measurable_toFun := orbit_calibration_fibre_measurable c σ ρ
  measurable_invFun := orbit_calibration_fibre_measurable c σ⁻¹ ρ⁻¹

private theorem orbit_calibration_fibre_preserving (c : Constants) {m n : ℕ}
    (σ : Equiv.Perm (Fin (m+1))) (ρ : Equiv.Perm (Fin (n+1))) :
    MeasurePreserving (orbitCalibrationFibre c σ ρ)
      ((trialSpatialMeasure c).prod ((volume : Measure (Shell m)).prod volume))
      ((trialSpatialMeasure c).prod ((volume : Measure (Shell m)).prod volume)) := by
  exact (MeasurePreserving.id (trialSpatialMeasure c)).skew_product
    (g := fun (P : Space3) (z : Shell m × Shell n) =>
      (trialSpatialFibrePerm c P σ z.1, trialSpatialFibrePerm c P ρ z.2))
    (orbit_calibration_fibre_measurable c σ ρ).snd
    (Eventually.of_forall fun P => ((trialSpatialFibrePerm_measurePreserving c P σ).prod
      (trialSpatialFibrePerm_measurePreserving c P ρ)).map_eq)

private theorem atSpatial_orbit_calibration_fibre (c : Constants) (P : Space3)
    {n : ℕ} (z : Shell n) :
    atSpatial c P (trialSpatialFibrePerm c P (finRotate (n+1)).symm z) =
      Fin.cons (c.hbar⁻¹ • P - ∑ i, z i) z := by
  rw [atSpatial_trialSpatialFibrePerm, atSpatial_eq_snoc]
  funext i
  simp only [Fin.snoc_eq_cons_rotate, Equiv.apply_symm_apply]

private def orbitCalibrationWaveTotal (m n : ℕ) :
    (Shell m × Shell n) × Space3 ≃ᵐ Space3 × (Shell m × Shell n) where
  toFun z := (z.2 + ∑ i, z.1.1 i, z.1)
  invFun z := (z.2, z.1 - ∑ i, z.2.1 i)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  measurable_toFun := (measurable_snd.add (Finset.measurable_sum _ fun i _ =>
    (measurable_pi_apply i).comp measurable_fst.fst)).prodMk measurable_fst
  measurable_invFun := measurable_snd.prodMk (measurable_fst.sub
    (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd.fst))

private theorem orbit_calibration_wave_total_preserving (m n : ℕ) :
    MeasurePreserving (orbitCalibrationWaveTotal m n) volume volume := by
  let μ := (volume : Measure (Shell m)).prod (volume : Measure (Shell n))
  have h : MeasurePreserving (fun z : (Shell m × Shell n) × Space3 =>
      (z.1, z.2 + ∑ i, z.1.1 i)) (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun z p => p + ∑ i, z.1 i)
      (orbitCalibrationWaveTotal m n).measurable.fst
      (Eventually.of_forall fun z => (measurePreserving_add_right volume (∑ i, z.1 i)).map_eq)
  exact measurePreserving_swap.comp h

/-- The unchanged zero-time Cartesian row has an exterior-first pairing
on arbitrary L² inputs, provided the product on this chart is integrable. -/
theorem orbit_calibration_cartesian (c : Constants) {m n : ℕ} {R C : ℝ}
    {K : Shell (m+1) × Shell ((n+1)+1) → ℂ} (hR : 0 ≤ R) (hmK : Measurable K)
    (hC : ∀ z, ‖K z‖ ≤ C)
    (hK : ∀ {z}, K z ≠ 0 → (∀ i, ‖z.1 i‖ ≤ R) ∧ (∀ i, ‖z.2 i‖ ≤ R))
    {u : Shell ((n+1)+1) → ℂ} {v : Shell (m+1) → ℂ}
    (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume)
    (hInt : Integrable (fun z : (Shell m × Shell (n+1)) × Space3 =>
      let o := Fin.cons z.2 z.1.1
      let i := Fin.cons (z.2 - ((∑ t, z.1.2 t) - ∑ t, z.1.1 t)) z.1.2
      conj (v o) * K (o,i) * u i)) :
    ⟪hv₂.toLp, spatialTrialCartesianRow c hR hmK hC hK 0 hu₂.toLp⟫_ℂ =
      ∫ z : (Shell m × Shell (n+1)) × Space3,
        let o := Fin.cons z.2 z.1.1
        let i := Fin.cons (z.2 - ((∑ t, z.1.2 t) - ∑ t, z.1.1 t)) z.1.2
        conj (v o) * K (o,i) * u i := by
  let F (z : Space3 × (Shell m × Shell (n+1))) := conj (v (atSpatial c z.1 z.2.1)) *
    K (atSpatial c z.1 z.2.1, atSpatial c z.1 z.2.2) * u (atSpatial c z.1 z.2.2)
  let G (z : (Shell m × Shell (n+1)) × Space3) :=
    let o := Fin.cons z.2 z.1.1
    let i := Fin.cons (z.2 - ((∑ t, z.1.2 t) - ∑ t, z.1.1 t)) z.1.2
    conj (v o) * K (o,i) * u i
  let νm : Measure (Shell m) := volume
  let νn : Measure (Shell (n+1)) := volume
  let σ := trialSpatialMeasure c
  let scale : Space3 ≃ᵐ Space3 := (Homeomorph.smulOfNeZero c.hbar c.quantum.ne').toMeasurableEquiv
  let e := ((orbitCalibrationWaveTotal m (n+1)).trans
    (scale.prodCongr (MeasurableEquiv.refl (Shell m × Shell (n+1))))).trans
    (orbitCalibrationFibre c (finRotate (m+1)).symm (finRotate ((n+1)+1)).symm)
  have hE : MeasurePreserving e volume (σ.prod (νm.prod νn)) :=
    (orbit_calibration_fibre_preserving c (finRotate (m+1)).symm (finRotate ((n+1)+1)).symm).comp
      (((trialWaveVector_toSpatial_measurePreserving c).prod (MeasurePreserving.id (νm.prod νn))).comp
        (orbit_calibration_wave_total_preserving m (n+1)))
  have hEval : F ∘ e = G := by
    funext z
    let p : Space3 := c.hbar • (z.2 + ∑ t, z.1.1 t)
    let k := atSpatial c p (trialSpatialFibrePerm c p (finRotate (m+1)).symm z.1.1)
    let l := atSpatial c p (trialSpatialFibrePerm c p (finRotate ((n+1)+1)).symm z.1.2)
    change conj (v k) * K (k,l) * u l = G z
    have hk : k = Fin.cons z.2 z.1.1 := by
      dsimp only [k, p]
      rw [atSpatial_orbit_calibration_fibre, inv_smul_smul₀ c.quantum.ne', add_sub_cancel_right]
    have hl : l = Fin.cons (z.2 - ((∑ t, z.1.2 t) - ∑ t, z.1.1 t)) z.1.2 := by
      dsimp only [l, p]
      rw [atSpatial_orbit_calibration_fibre, inv_smul_smul₀ c.quantum.ne']
      congr 1
      abel
    rw [hk, hl]
  have hFi : Integrable F (σ.prod (νm.prod νn)) := by
    apply (hE.integrable_comp_emb e.measurableEmbedding).mp
    rw [hEval]
    exact hInt
  have hvu := (trialSpatialChart_measurePreserving c m).quasiMeasurePreserving.ae hv₂.coeFn_toLp
  have hv' := (trialSpatialLp_ae_eq c m hv₂.toLp).trans hvu
  have hu' := (trialIncomingChart_preserving c n).quasiMeasurePreserving.ae hu₂.coeFn_toLp
  have he := spatialTrialCartesianRow_ae_eq c hR hmK hC hK 0 hu₂.toLp
  have : SFinite νn := inferInstanceAs (SFinite (volume : Measure (Fin (n+1) → Space3)))
  have : SFinite νm := inferInstanceAs (SFinite (volume : Measure (Fin m → Space3)))
  calc
    _ = ∫ y : Space3 × Shell m, ∫ z : Shell (n+1), F (y.1,y.2,z) ∂νn ∂σ.prod νm := by
      rw [← (trialSpatialLp c m).inner_map_map, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hv', he, (quasiMeasurePreserving_fst (ν := νm)).ae (ae_ae_of_ae_prod hu')]
        with y h1 h2 h3
      rw [RCLike.inner_apply, h1, h2, ← integral_mul_const,
        ← (shell_snoc_volume_preserving n).integral_comp (trialShellSnoc n).measurableEmbedding]
      apply integral_congr_ae
      filter_upwards [h3] with z hz
      change (⇑(hu₂.toLp) : Shell ((n+1)+1) → ℂ) (atSpatial c y.1 (Fin.snoc z.1 z.2)) =
        u (atSpatial c y.1 (Fin.snoc z.1 z.2)) at hz
      simp [F, hz, forward, mul_left_comm, mul_comm, trialSpatialChart]
    _ = ∫ z, F z ∂σ.prod (νm.prod νn) := by
      let a : (Space3 × Shell m) × Shell (n+1) ≃ᵐ Space3 × (Shell m × Shell (n+1)) :=
        MeasurableEquiv.prodAssoc
      have ha := measurePreserving_prodAssoc σ νm νn
      rw [← ha.integral_comp a.measurableEmbedding F]
      exact (integral_prod (F ∘ a) (ha.integrable_comp_of_integrable hFi)).symm
    _ = ∫ z, G z := by
      rw [← hE.integral_comp e.measurableEmbedding F]
      exact congrArg (fun a => ∫ z, a z) hEval

end QG.Scalar.Dynamics.Einstein
