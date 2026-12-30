import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleBandTensor
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleEndpointScreen

/-! The ordered chart reads scalar kernels in the original momentum and spin measures. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Scalar.Laboratory
open private AmbientSector sectorRep sectorRep_memLp sectorInner_rep from QG.Boson.Completion
open private sectorRep_smul from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private middle_join_preserving from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleEndpointScreen

private theorem middle_sector_modes_memLp {n : ℕ} {v : Sector n}
    (hv : ∀ p, MemLp (fun q => v q p) 2 volume) :
    MemLp (fun z : Modes n => v z.1 z.2) 2 (dm n) := by
  let V (z : Modes n) := v z.1 z.2
  have hm : AEStronglyMeasurable V (dm n) := by
    let W (p : Spins n) : Set (Modes n) := Prod.snd ⁻¹' {p}
    have he (z : Modes n) : V z = ∑ p, (W p).indicator (fun w => v w.1 p) z := by
      rw [Finset.sum_eq_single_of_mem z.2 (Finset.mem_univ _)]
      · simp [V, W]
      · intro p _ hp
        simp [W, Ne.symm hp]
    rw [funext he]
    exact Finset.aestronglyMeasurable_fun_sum _ fun p _ =>
      ((hv p).aestronglyMeasurable.comp_fst).indicator (measurable_snd (measurableSet_singleton p))
  apply (memLp_two_iff_integrable_sq_norm hm).2
  apply (integrable_prod_iff (hm.norm.pow 2)).2
  refine ⟨ae_of_all _ (fun q => integrable_count_iff.2 (hasSum_fintype _).summable), ?_⟩
  simp only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ)), integral_count]
  exact integrable_finsetSum _ fun p _ => (hv p).integrable_norm_pow (by decide)

private theorem middle_sector_modes_sections {n : ℕ} {v : Sector n}
    (hv : MemLp (fun z : Modes n => v z.1 z.2) 2 (dm n)) :
    ∀ p, MemLp (fun q => v q p) 2 volume := by
  intro p
  exact (memLp_two_iff_integrable_sq_norm
    (Measure.ae_count_iff.mp hv.aestronglyMeasurable.prodMk_right p)).2
    (Measure.ae_count_iff.mp ((hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).prod_left_ae) p)

private def middle_scalarRead {l k : ℕ} (v : AmbientSector (l + k)) :
    Lp ℂ 2 ((dm l).prod (dm k)) :=
  ((middle_sector_modes_memLp (sectorRep_memLp v)).comp_measurePreserving
    (middle_join_preserving l k)).toLp
    (fun z => sectorRep v (joinEquiv l k z).1 (joinEquiv l k z).2)

private theorem middle_scalarRead_rep {l k : ℕ} (v : AmbientSector (l + k)) :
    middle_scalarRead (l := l) (k := k) v =ᵐ[(dm l).prod (dm k)]
      fun z => sectorRep v (join z.1 z.2).1 (join z.1 z.2).2 := by
  unfold middle_scalarRead
  simpa only [Function.comp_def, joinEquiv_apply] using (MemLp.coeFn_toLp
    ((middle_sector_modes_memLp (sectorRep_memLp v)).comp_measurePreserving
      (middle_join_preserving l k)))

private theorem middle_scalarRead_inner {l k : ℕ} (v w : AmbientSector (l + k)) :
    ⟪middle_scalarRead (l := l) (k := k) v, middle_scalarRead (l := l) (k := k) w⟫_ℂ =
      ⟪v,w⟫_ℂ := by
  let F (z : Modes (l + k)) := conj (sectorRep v z.1 z.2) * sectorRep w z.1 z.2
  have hF : Integrable F (dm (l + k)) :=
    (middle_sector_modes_memLp (sectorRep_memLp v)).star.integrable_mul
      (middle_sector_modes_memLp (sectorRep_memLp w))
  rw [L2.inner_def, ← sectorInner_rep, sectorInner]
  calc
    _ = ∫ z, F (joinEquiv l k z) ∂(dm l).prod (dm k) := by
      apply integral_congr_ae
      filter_upwards [middle_scalarRead_rep (l := l) (k := k) v,
        middle_scalarRead_rep (l := l) (k := k) w] with z hzv hzw
      simp only [RCLike.inner_apply', hzv, hzw, F, joinEquiv_apply]
    _ = ∫ z, F z ∂dm (l + k) := (middle_join_preserving l k).integral_comp' F
    _ = _ := by rw [dm, integral_prod _ hF]; simp only [integral_count, F]

private def middle_orderedRead (l k : ℕ) :
    dialOrderedSpace (l + k) →L[ℂ] Lp ℂ 2 ((dm l).prod (dm k)) := by
  let T : dialOrderedSpace (l + k) →ₗ[ℂ] Lp ℂ 2 ((dm l).prod (dm k)) :=
    { toFun := fun v => middle_scalarRead (v : AmbientSector (l + k))
      map_add' := fun v w => by
        let a : AmbientSector (l + k) := v
        let b : AmbientSector (l + k) := w
        have h : sectorRep (a + b) =ᵐ[volume] (sectorRep a + sectorRep b) :=
          (Lp.coeFn_add a b).mono (fun q hq => congrArg WithLp.ofLp hq)
        apply Lp.ext
        filter_upwards [middle_scalarRead_rep (l := l) (k := k) (a + b),
          middle_scalarRead_rep (l := l) (k := k) a, middle_scalarRead_rep (l := l) (k := k) b,
          Lp.coeFn_add (middle_scalarRead (l := l) (k := k) a) (middle_scalarRead (l := l) (k := k) b),
          ae_join h] with z hz ha hb hab hs
        change middle_scalarRead (l := l) (k := k) (a+b) z =
          (middle_scalarRead (l := l) (k := k) a + middle_scalarRead (l := l) (k := k) b) z
        rw [hz, hab, Pi.add_apply, ha, hb, hs, Pi.add_apply, Pi.add_apply]
      map_smul' := fun c v => by
        let a : AmbientSector (l + k) := v
        apply Lp.ext
        filter_upwards [middle_scalarRead_rep (l := l) (k := k) (c • a),
          middle_scalarRead_rep (l := l) (k := k) a,
          Lp.coeFn_smul c (middle_scalarRead (l := l) (k := k) a),
          ae_join (sectorRep_smul c a)] with z hz ha hca hs
        change middle_scalarRead (l := l) (k := k) (c • a) z =
          (c • middle_scalarRead (l := l) (k := k) a) z
        rw [hz, hca, Pi.smul_apply, ha, hs, Pi.smul_apply, Pi.smul_apply] }
  refine T.mkContinuous 1 fun v => ?_
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact le_of_eq (congrArg Complex.re (middle_scalarRead_inner (l := l) (k := k)
    (v : AmbientSector (l + k)) (v : AmbientSector (l + k))))

end QG.Scalar.Fields
