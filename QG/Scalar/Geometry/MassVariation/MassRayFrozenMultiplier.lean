import QG.Scalar.Geometry.MassVariation.MassRayFrozenHessian
import QG.Scalar.Geometry.MassVariation.MassRayWeakMultiplierLimit
import QG.Scalar.Geometry.MassVariation.MassRayWeakCoordinateLimit

/-! Strong convergence of lapse-shift corrections from the exact
radial entrance inverse. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 650000

private local instance frozenMultiplierThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

@[reducible] private local instance frozenMultiplierNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

open private weakGradientSlot weakGradientSlot_eq from QG.Scalar.Geometry.MassVariation.MassRayWeakUniqueness

/-- The completed weak convergence of the correcting fields gives
strong convergence of each actual gradient in spatial Lebesgue L². -/
theorem physical_gradient_tendsto_of_weakAuxiliary {ι : Type*} {l : Filter ι}
    {d : ι → Aux} {u : ι → AuxiliarySlot → ScalarCompletion 6}
    (hu : ∀ᶠ s in l, ∀ q x, dirichletValue 4 (u s q) x = auxiliarySlot (d s) q x)
    (h : Tendsto (fun s => strongAuxiliaryForget (u s)) l (𝓝 0))
    (q : AuxiliarySlot) (i : Axis) :
    Tendsto (fun s => lpNorm (partialD (auxiliarySlot (d s) q) i) 2 volume) l (𝓝 0) := by
  let L := weakGradientSlot i
  have hq := (PiLp.continuous_apply 2 (fun _ : AuxiliarySlot => ScalarCompletion 0) q).continuousAt.tendsto.comp h
  have hg := (L.continuous.continuousAt.tendsto.comp hq).norm
  simp only [PiLp.zero_apply, map_zero, norm_zero] at hg
  refine hg.congr' ?_
  filter_upwards [hu] with s hs
  change ‖weakGradientSlot i (dirichletForget (by decide) (u s q))‖ =
    lpNorm (partialD (auxiliarySlot (d s) q) i) 2 volume
  rw [weakGradientSlot_eq, Lp.norm_def, toReal_eLpNorm]
  let v : ScalarCompletion 2 := dirichletForget (by decide) (u s q)
  have hrep : ⇑(scalarDerivativeBCF [] (by simp) v) = auxiliarySlot (d s) q := funext (hs q)
  rw [← hrep, scalarDerivativeBCF_partialD]
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (scalarDerivativeBCF_ae_L2 [i] (by simp) (by simp) v).symm)

/-- At a continuation entrance, convergence of the frozen ADM values
and rates forces strong L² convergence of the actual multiplier
correction. This uses the given radial inverse and affine lapse-shift
dependence even if the unfrozen endpoints have no known strong limit. -/
theorem continuation_frozen_multiplier_gradient_tendsto
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) (t : ℝ)
    (y : ℝ → Amp) (a d : ℝ → Aux) (u : ℝ → AuxiliarySlot → ScalarCompletion 6)
    (hpath : ∀ᶠ s in 𝓝 (0 : ℝ), Energy.RegularPoint units (y s) (a s) ∧ SmoothEnergy (y s) ∧
      (∀ f ∈ auxFields (a s), ContDiff ℝ 2 f) ∧ (∀ f ∈ auxFields (d s), ContDiff ℝ 2 f) ∧
      (∀ x, IsMultiplierJet (auxiliaryJetAt (d s) x)) ∧
      Energy.Stationary units (y s) 0 (a s + d s) ∧
      (∀ q x, dirichletValue 4 (u s q) x = auxiliarySlot (d s) q x)) :
    let V (s : ℝ) (x : Space3) := (baseDensityValues units (y s) (a s) x).coords
    let D (s : ℝ) (x : Space3) := (baseDensityRates units (y s) (a s) x).coords
    let V₀ (x : Space3) := (baseDensityValues units (A.y t) (A.a t) x).coords
    let D₀ (x : Space3) := (baseDensityRates units (A.y t) (A.a t) x).coords
    (∀ᶠ s in 𝓝 (0 : ℝ), Continuous (V s) ∧ Continuous (D s) ∧ MemLp (D s) 3 volume) →
    (∀ e > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ‖V s x - V₀ x‖ < e) →
    Tendsto (fun s => lpNorm (D s - D₀) 3 volume) (𝓝 0) (𝓝 0) →
    (∃ Z : ℝ → WeakADMCoordinates, ∃ Z₀ : WeakADMCoordinates,
      RepresentsWeakADMCoordinates units Z₀ (A.y t) (A.a t) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), RepresentsWeakADMCoordinates units (Z s) (y s) (a s)) ∧
      Tendsto Z (𝓝 0) (𝓝 Z₀)) →
    ∀ q : AuxiliarySlot, ∀ i : Axis,
      Tendsto (fun s => lpNorm (partialD (auxiliarySlot (d s) q) i) 2 volume) (𝓝 0) (𝓝 0) := by
  intro V D V₀ D₀ hreg hvalue hrate hZ q i
  obtain ⟨Z,Z₀,hZ₀,hrep,hlim⟩ := hZ
  obtain ⟨_,hy₀,_,_,_,ha₀,_⟩ := A.lift t
  obtain ⟨R,m,hm,hcentre⟩ := continuation_centre_value_margin A t
  have hcoords (v : DensityValues) : DensityValues.ofCoords v.coords = v := by cases v; rfl
  have hV₀ : V 0 = V₀ := by
    funext x
    by_contra hneq
    have hpos : 0 < ‖V 0 x - V₀ x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
    exact (lt_irrefl _) ((mem_of_mem_nhds (hvalue _ hpos)) x)
  obtain ⟨r,hr,K,hK,hKm,hVK⟩ := massRay_compact_value_range V hm
    (by rw [hV₀]; exact fun x => (hcentre x).1)
    (by rw [hV₀]; exact fun x => (hcentre x).2)
    (by rw [hV₀]; exact hvalue)
  obtain ⟨M,hM⟩ := (hK.image valueCoord_det_continuous).bddAbove
  have hdet' (s : ℝ) (hs : s ∈ Metric.ball 0 r) (x : Space3) :
      m/2 ≤ (DensityValues.ofCoords (V s x)).metric.det ∧
        (DensityValues.ofCoords (V s x)).metric.det ≤ M :=
    ⟨hKm _ (hVK s hs x), hM ⟨_,hVK s hs x,rfl⟩⟩
  have hdet₀ (x : Space3) : m/2 ≤ (baseDensityValues units (A.y t) (A.a t) x).metric.det ∧
      (baseDensityValues units (A.y t) (A.a t) x).metric.det ≤ M := by
    have hs := hdet' 0 (Metric.mem_ball_self hr) x
    rw [hV₀] at hs
    simpa only [V₀,hcoords] using hs
  have hdet : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, m/2 ≤ (baseDensityValues units (y s) (a s) x).metric.det ∧
      (baseDensityValues units (y s) (a s) x).metric.det ≤ M := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with s hs x
    simpa only [V,hcoords] using hdet' s hs x
  obtain ⟨res,hres,hpair⟩ := exists_weakADMResidual_tendsto_zero units y a (A.y t) (A.a t)
    hy₀ ha₀ Z Z₀ hlim hZ₀ hrep (half_pos hm) ((hdet₀ 0).1.trans (hdet₀ 0).2) hdet₀ hdet
  obtain ⟨_,_,B,hB⟩ := A.stationary {t} isCompact_singleton 6
  obtain ⟨T,hT,hInv⟩ := continuationCentreHessian_inverse A t (hB t (by simp)).2.2.1
  let C := max (B 0) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCinv (z : WeakAuxiliary) : ‖T.symm z‖ ≤ C * ‖z‖ :=
    (hInv z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z))
  let N := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2
  let Q := C*N
  have hQ : 0 ≤ Q := mul_nonneg hC (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let ε := (1/2) / (Q+1)
  have hε : 0 < ε := div_pos (by norm_num) (by positivity)
  have hsmall : C * (N * ε) ≤ 1/2 := by
    rw [← mul_assoc]
    change Q * ((1/2) / (Q+1)) ≤ 1/2
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hK := continuation_frozen_hessian_eventually_kernelBound A t y a hε hreg hvalue hrate
  have h := weakMultiplierCorrection_tendsto_zero units y a d u res hres T hC hsmall hCinv (by
    filter_upwards [hpath,hpair,hK] with s hs hp hks
    obtain ⟨hr,hy,ha,hd,hm,hstat,hu⟩ := hs
    obtain ⟨K,hK,hb⟩ := hks
    refine ⟨hr,hy,ha,hd,hm,hstat,hu,hp,K,hK,?_⟩
    rw [hT]
    let U := weakHessianOperator (continuationCentreHessianCoefficients A t)
    let V := weakHessianOperator K
    have hUV : ‖U - V‖ = ‖V - U‖ := by
      rw [← norm_neg (V - U), neg_sub]
    exact hUV.trans_le (weakHessianOperator_sub_le_of_kernelBound K (continuationCentreHessianCoefficients A t)
      hε.le hK (continuationCentreHessianCoefficients_ae A t) hb))
  exact physical_gradient_tendsto_of_weakAuxiliary
    (hpath.mono fun _ hs => hs.2.2.2.2.2.2) h q i

end QG.Scalar.Geometry.Dirichlet
