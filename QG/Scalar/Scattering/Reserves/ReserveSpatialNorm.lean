import QG.Scalar.Scattering.Reserves.ReserveSpatialFibre
import QG.Canonical.CellReserve

/-! Fibrewise norm of the screened radial return. -/

noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open Canonical.CellFrame (atSpatial)

private theorem lintegral_occupationLogMassProduct (n : ℕ) {f : OccupationLogMassSpace n → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z ∂occupationLogMassProduct n) =
      ∫⁻ P : Space3, ∫⁻ q, (∫⁻ y : ℝ, f ((P,q),y)) ∂occupationRestMeasure n := by
  rw [occupationLogMassProduct, lintegral_prod _ hf.aemeasurable]
  exact lintegral_prod _ hf.lintegral_prod_right'.aemeasurable

/-- Relabel the occupation without changing the spatial or momentum measures. -/
def spatialShell (c : Constants) (P : Space3) {n l : ℕ} (h : l + 1 = 2 + n) (q : Shell l) : Shell (2+n) :=
  h ▸ atSpatial c P q

theorem measurable_spatialShell (c : Constants) {n l : ℕ} (h : l + 1 = 2 + n) :
    Measurable (fun z : Space3 × Shell l => spatialShell c z.1 h z.2) := by
  unfold spatialShell
  generalize 2 + n = b at h ⊢
  subst b
  exact measurable_atSpatial c l

private theorem lintegral_spatialShell (c : Constants) {n l : ℕ} (h : l + 1 = 2 + n)
    {F : Shell (2+n) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ k, F k) = ENNReal.ofReal ((c.hbar ^ 3)⁻¹) *
      ∫⁻ P : Space3, ∫⁻ q : Shell l, F (spatialShell c P h q) := by
  unfold spatialShell
  generalize 2 + n = b at h F hF ⊢
  subst b
  exact lintegral_atSpatial c l hF

private theorem total_spatialShell (c : Constants) (P : Space3) {n l : ℕ}
    (h : l + 1 = 2 + n) (q : Shell l) :
    (total (c.hbar • spatialShell c P h q)).2 = P := by
  unfold spatialShell
  generalize 2 + n = b at h ⊢
  subst b
  exact total_atSpatial c P q

/-- Null sets in the Cartesian sector are null in almost every spatial fibre. -/
theorem ae_spatialShell_of_ae (c : Constants) {n l : ℕ} (h : l + 1 = 2 + n)
    {T : Shell (2+n) → Prop} (hT : ∀ᵐ k ∂volume, T k) :
    ∀ᵐ P : Space3 ∂volume, ∀ᵐ q : Shell l ∂volume, T (spatialShell c P h q) := by
  let μ := (volume : Measure Space3).prod (volume : Measure (Shell l))
  let f := fun z : Space3 × Shell l => spatialShell c z.1 h z.2
  let b := ENNReal.ofReal ((c.hbar ^ 3)⁻¹)
  have hf : Measurable f := measurable_spatialShell c h
  have hb : b ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos c.quantum 3))).ne'
  have hm : volume = b • Measure.map f μ := by
    refine Measure.ext fun S hS => ?_
    have hg : Measurable (S.indicator (1 : Shell (2+n) → ℝ≥0∞)) :=
      measurable_const.indicator hS
    calc
      volume S = ∫⁻ k, S.indicator 1 k := (lintegral_indicator_one hS).symm
      _ = b * ∫⁻ z, S.indicator 1 (f z) ∂μ := by
        rw [lintegral_spatialShell c h hg]
        congr 1
        exact (lintegral_prod (μ := (volume : Measure Space3)) (ν := (volume : Measure (Shell l)))
          (S.indicator 1 ∘ f) (hg.comp hf).aemeasurable).symm
      _ = (b • Measure.map f μ) S := by
        rw [← lintegral_map hg hf, lintegral_indicator_one hS, Measure.smul_apply, smul_eq_mul]
  have hac : Measure.map f μ ≪ volume := by
    rw [hm]
    intro S hS
    exact (mul_eq_zero.mp hS).resolve_left hb
  exact ae_ae_of_ae_prod ((show QuasiMeasurePreserving f μ volume from ⟨hf, hac⟩).ae hT)

/-- The localized Cartesian Jacobian exactly converts the screened log-mass
return to an isometry in almost every fixed-momentum fibre. -/
theorem ae_lintegral_spatialShell_radialReturn_norm_sq (c : Constants) (ϑ : Cutoff)
    {n l : ℕ} (h : l + 1 = 2 + n) {a : OccupationLogMassSpace n → Spins (2+n) → ℂ}
    (ha : ∀ i, Measurable (fun z => a z i))
    (hs : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n, SpinScreened z.1.2 (a z)) :
    ∀ᵐ P : Space3 ∂volume,
      ENNReal.ofReal ((c.hbar ^ 3)⁻¹) *
        (∫⁻ q : Shell l, ENNReal.ofReal
          (∑ i, ‖cartesian c (occupationRadialReturn ϑ a) (spatialShell c P h q) i‖ ^ 2)) =
        ∫⁻ q, (∫⁻ y : ℝ, ENNReal.ofReal (∑ i, ‖a ((P,q),y) i‖ ^ 2)) ∂occupationRestMeasure n := by
  let F (k : Shell (2+n)) := ENNReal.ofReal (∑ i, ‖cartesian c (occupationRadialReturn ϑ a) k i‖ ^ 2)
  let G (z : OccupationLogMassSpace n) := ENNReal.ofReal (∑ i, ‖a z i‖ ^ 2)
  let b := ENNReal.ofReal ((c.hbar ^ 3)⁻¹)
  let L (P : Space3) := ∫⁻ q : Shell l, F (spatialShell c P h q)
  let R (P : Space3) := ∫⁻ q, (∫⁻ y : ℝ, G ((P,q),y)) ∂occupationRestMeasure n
  have hF : Measurable F := (Finset.measurable_sum _ fun i _ =>
    (measurable_cartesian_component c (measurable_occupationRadialReturn ϑ ha i)).norm.pow_const _).ennreal_ofReal
  have hG : Measurable G := (Finset.measurable_sum _ fun i _ => (ha i).norm.pow_const _).ennreal_ofReal
  have hL : Measurable L := (hF.comp (measurable_spatialShell c h)).lintegral_prod_right'
  have hR : Measurable R := (hG.lintegral_prod_right' (ν := (volume : Measure ℝ))).lintegral_prod_right'
  change (fun P => b * L P) =ᵐ[volume] R
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_const.mul hL) hR
  intro S hS _
  let aS (z : OccupationLogMassSpace n) := S.indicator (fun _ => a z) z.1.1
  have haS (i : Spins (2+n)) : Measurable (fun z => aS z i) := by
    let E : Set (OccupationLogMassSpace n) := (fun z => z.1.1) ⁻¹' S
    have hE : MeasurableSet E := hS.preimage (measurable_fst.comp measurable_fst)
    have heq : (fun z => aS z i) = E.indicator (fun z => a z i) := by
      funext z
      by_cases hz : z.1.1 ∈ S <;> simp [aS, E, Set.indicator, hz]
    rw [heq]
    exact (ha i).indicator hE
  have hsS : ∀ᵐ z : OccupationLogMassSpace n ∂occupationLogMassProduct n, SpinScreened z.1.2 (aS z) := by
    filter_upwards [hs] with z hsz
    by_cases hz : z.1.1 ∈ S
    · simpa [aS, hz] using hsz
    · rw [show aS z = 0 from Set.indicator_of_notMem hz _]
      simpa only [zero_mul, ← Pi.zero_def] using spinScreened_const_mul 0 hsz
  have he := lintegral_occupationRadialReturn_cartesian_norm_sq c ϑ n haS hsS
  have hFS : Measurable (fun k => ENNReal.ofReal
      (∑ i, ‖cartesian c (occupationRadialReturn ϑ aS) k i‖ ^ 2)) :=
    (Finset.measurable_sum _ fun i _ =>
      (measurable_cartesian_component c (measurable_occupationRadialReturn ϑ haS i)).norm.pow_const _).ennreal_ofReal
  have hGS : Measurable (fun z => ENNReal.ofReal (∑ i, ‖aS z i‖ ^ 2)) :=
    (Finset.measurable_sum _ fun i _ => (haS i).norm.pow_const _).ennreal_ofReal
  rw [lintegral_spatialShell c h hFS, lintegral_occupationLogMassProduct n hGS] at he
  have hl (P : Space3) :
      (∫⁻ q : Shell l, ENNReal.ofReal
        (∑ i, ‖cartesian c (occupationRadialReturn ϑ aS) (spatialShell c P h q) i‖ ^ 2)) =
      S.indicator L P := by
    by_cases hp : P ∈ S
    · rw [Set.indicator_of_mem hp]
      refine lintegral_congr fun q => ?_
      simp [F, aS, cartesian, occupationRadialReturn, occupationLogMassCoordinates, total_spatialShell, hp]
    · rw [Set.indicator_of_notMem hp]
      simp [aS, cartesian, occupationRadialReturn, occupationLogMassCoordinates, total_spatialShell,
        hp, radialReconstruct, transport]
  have hr (P : Space3) :
      (∫⁻ q, (∫⁻ y : ℝ, ENNReal.ofReal (∑ i, ‖aS ((P,q),y) i‖ ^ 2)) ∂occupationRestMeasure n) =
      S.indicator R P := by
    by_cases hp : P ∈ S <;> simp [R, G, aS, hp]
  simp_rw [hl, hr] at he
  change (∫⁻ P in S, b * L P ∂(volume : Measure Space3)) = ∫⁻ P in S, R P ∂(volume : Measure Space3)
  have hleft : S.indicator (fun P => b * L P) = fun P => b * S.indicator L P := by
    funext P
    by_cases hp : P ∈ S <;> simp [hp]
  rw [← lintegral_indicator hS (fun P => b * L P), ← lintegral_indicator hS R, hleft,
    lintegral_const_mul'' _ (hL.indicator hS).aemeasurable]
  exact he

end QG.Scalar.Scattering
