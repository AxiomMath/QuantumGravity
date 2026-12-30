import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleIntegrability
import QG.Canonical.FlatCone

/-! The compact-annular Fourier trace supplies the integrable positive-ray
pairing. The matched-ray identification is exposed as a trace equality. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Laboratory

open private markFrequency markFrequency_ne_zero rayIntegral rayExp
  from QG.Scalar.Measurements.Area.Multipoles.QuadrupoleRadial
open private isCompact_momentumAnnulus continuous_markFrequency continuous_rayExp
  continuousOn_raySlope from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleAnnular
open private oddQuadrupoleFixedMarkPlane_eq markFrequency_square_div_four
  from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupolePlanePairing

private def oddRadialKernel (k : Space3) (r : ℝ) : ℂ :=
  (markFrequency k ^ 2 / 4)⁻¹ * scalarQuadrupoleRadialCone (markFrequency k) r

private theorem oddRadialKernel_hasDerivAt {k : Space3} (hk : k ≠ 0) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (oddRadialKernel k) (oddQuadrupoleRaySlope k r) r := by
  have hJ := markFrequency_ne_zero hk
  have h := (scalarQuadrupoleRadialCone_hasDerivAt hJ hr).const_mul
    (markFrequency k ^ 2 / 4)⁻¹
  refine h.congr_deriv ?_
  rw [← mul_assoc, inv_mul_cancel₀ (div_ne_zero (pow_ne_zero 2 hJ) (by norm_num)), one_mul]
  rfl

private theorem continuousOn_oddRadialKernel {s t a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ContinuousOn (fun p : Space3 × ℝ => oddRadialKernel p.1 p.2)
      (momentumAnnulus s t ×ˢ Ici a) := by
  let K := momentumAnnulus s t ×ˢ Ici a
  have hJ : ContinuousOn (fun p : Space3 × ℝ => markFrequency p.1) K :=
    (continuous_markFrequency.comp continuous_fst).continuousOn
  have hR : ContinuousOn (fun p : Space3 × ℝ => (p.2 : ℂ)) K :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn
  have hE := continuous_rayExp.continuousOn (s := K)
  have hn (p : Space3 × ℝ) (hp : p ∈ K) : markFrequency p.1 ≠ 0 :=
    markFrequency_ne_zero (norm_pos_iff.mp (hs.trans_le hp.1.1))
  have hr (p : Space3 × ℝ) (hp : p ∈ K) : (p.2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ha.trans_le hp.2).ne'
  unfold oddRadialKernel scalarQuadrupoleRadialCone rayIntegral
  apply ((hJ.pow 2).div_const 4 |>.inv₀ fun p hp =>
    div_ne_zero (pow_ne_zero 2 (hn p hp)) (by norm_num)).mul
  exact ((continuousOn_const.mul hE).div hR hr).add
    (((((hJ.pow 2).div_const 4).add ((continuousOn_const.mul hJ).div
      (continuousOn_const.mul hR) (fun p hp => mul_ne_zero (by norm_num) (hr p hp)))).add
      (continuousOn_const.div (hR.pow 2) (fun p hp => pow_ne_zero 2 (hr p hp)))).mul
      ((hE.sub continuousOn_const).div hJ hn))

/-- The real Fourier trace with the normalized odd degree-two radial kernel.
The coefficient contains the solid-angle contraction and the phase at the mark. -/
def oddQuadrupoleAnnularTrace (s t : ℝ) (w : Space3 → ℂ) (r : ℝ) : ℝ :=
  (∫ k in momentumAnnulus s t, w k * oddRadialKernel k r).re

/-- A real TT plane superposition at time `T-r` has the normalized trace. -/
theorem oddQuadrupoleAnnularTrace_eq_plane (H : Harmonics) (j : Fin 5) (T : ℝ)
    {s t : ℝ} (hs : 0 < s) {Z : Space3 → Mat3} {m : Space3 → ℂ}
    (hZ : ∀ k ∈ momentumAnnulus s t, (Z k).IsSymm ∧
      (Z k).trace = 0 ∧ Z k *ᵥ k.ofLp = 0) {r : ℝ} (hr : 0 < r) :
    oddQuadrupoleAnnularTrace s t (oddQuadrupoleMarkedWeight H j Z T m) r =
      (∫ k in momentumAnnulus s t, m k * oddQuadrupoleFixedMarkPlane H j (Z k) k T r).re := by
  unfold oddQuadrupoleAnnularTrace
  congr 1
  apply setIntegral_congr_fun (isCompact_momentumAnnulus s t).measurableSet
  intro k hk
  obtain ⟨hSymm,hTr,hTrans⟩ := hZ k hk
  dsimp only
  rw [oddQuadrupoleFixedMarkPlane_eq H j (Z k) hSymm hTr (norm_pos_iff.mp (hs.trans_le hk.1))
    hTrans T hr]
  unfold oddQuadrupoleMarkedWeight oddRadialKernel
  rw [markFrequency_square_div_four, inv_neg, div_eq_mul_inv (-1 : ℂ)]
  ring

theorem oddQuadrupoleAnnularTrace_hasDerivAt {s t : ℝ} (hs : 0 < s)
    {w : Space3 → ℂ} (hw : ContinuousOn w (momentumAnnulus s t)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (oddQuadrupoleAnnularTrace s t w)
      (∫ k in momentumAnnulus s t, w k * oddQuadrupoleRaySlope k r).re r := by
  let S := momentumAnnulus s t
  let μ := (volume : Measure Space3).restrict S
  let a := r / 2
  let b := r + 1
  let K := S ×ˢ Icc a b
  have ha : 0 < a := half_pos hr
  have hK : IsCompact K := (isCompact_momentumAnnulus s t).prod isCompact_Icc
  have hS := (isCompact_momentumAnnulus s t).measurableSet
  let : IsFiniteMeasure μ := ⟨(Measure.restrict_apply_univ S).trans_lt
    (isCompact_momentumAnnulus s t).measure_lt_top⟩
  let F (u : ℝ) (k : Space3) := w k * oddRadialKernel k u
  let D (u : ℝ) (k : Space3) := w k * oddQuadrupoleRaySlope k u
  have hFK : ContinuousOn (fun p : Space3 × ℝ => F p.2 p.1) K :=
    (hw.comp continuous_fst.continuousOn fun _ hp => hp.1).mul
      ((continuousOn_oddRadialKernel hs ha).mono (prod_mono_right fun _ hp => hp.1))
  have hDK : ContinuousOn (fun p : Space3 × ℝ => D p.2 p.1) K :=
    (hw.comp continuous_fst.continuousOn fun _ hp => hp.1).mul
      ((continuousOn_raySlope hs ha).mono (prod_mono_right fun _ hp => hp.1))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hDK
  have hN : Ioo a b ∈ 𝓝 r := Ioo_mem_nhds (half_lt_self hr) (by dsimp [b]; linarith)
  have hF (u : ℝ) (hu : u ∈ Icc a b) : ContinuousOn (F u) S :=
    hFK.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hk => ⟨hk, hu⟩
  have hD (u : ℝ) (hu : u ∈ Icc a b) : ContinuousOn (D u) S :=
    hDK.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hk => ⟨hk, hu⟩
  have hrr : r ∈ Icc a b := Ioo_subset_Icc_self (mem_of_mem_nhds hN)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := D) (bound := fun _ => C) hN
    (mem_of_superset hN fun u hu => (hF u (Ioo_subset_Icc_self hu)).aestronglyMeasurable hS)
    ((hF r hrr).integrableOn_compact (isCompact_momentumAnnulus s t))
    ((hD r hrr).aestronglyMeasurable hS)
    ((ae_restrict_mem hS).mono fun k hk u hu => hC (x := (k,u)) ⟨hk, Ioo_subset_Icc_self hu⟩)
    (integrable_const C)
    ((ae_restrict_mem hS).mono fun k hk u hu =>
      (oddRadialKernel_hasDerivAt (norm_pos_iff.mp (hs.trans_le hk.1))
        (ha.trans hu.1)).const_mul (w k))).2
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h

/-- Once the matched first variation agrees with the Fourier trace, its
modal flux is integrable on the whole positive ray and has the compact pairing. -/
theorem oddQuadrupoleMatchedFlux_of_trace_eq (c : Constants) (H : Harmonics) (z : Amp)
    (U : ℝ → Rays) (j : Fin 5) {s t : ℝ} (hs : 0 < s) (hst : s < t)
    {w : Space3 → ℂ} (hw : ContDiff ℝ ∞ w) (hSupp : ∀ k ∉ momentumAnnulus s t, w k = 0)
    (hTrace : EqOn (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j))
      (oddQuadrupoleAnnularTrace s t w) (Ioi 0))
    {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (h₀ : ∀ r ≤ a, g r = 0) (h₁ : ∀ r ≥ b, g r = 0) :
    let flux := fun r => deriv (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j)) r *
      tensorT g r
    IntegrableOn flux (Ioi 0) ∧ (∫ r in Ioi (0 : ℝ), flux r) =
      (∫ k in momentumAnnulus s t, w k * oddQuadrupolePositiveTransform g k).re := by
  intro flux
  let f (r : ℝ) := ((∫ k in momentumAnnulus s t, w k * oddQuadrupoleRaySlope k r) *
    (tensorT g r : ℂ)).re
  have hEq (r : ℝ) (hr : r ∈ Ioi a) : flux r = f r := by
    have hr₀ : 0 < r := ha.trans hr
    have hNear : Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j) =ᶠ[𝓝 r]
        oddQuadrupoleAnnularTrace s t w := by
      filter_upwards [Ioi_mem_nhds hr₀] with u hu
      exact hTrace hu
    change deriv (Canonical.FlatCone.profile c H z U (oddQuadrupoleMode j)) r * tensorT g r = _
    rw [hNear.deriv_eq, (oddQuadrupoleAnnularTrace_hasDerivAt hs hw.continuous.continuousOn hr₀).deriv]
    simp [f, Complex.mul_re]
  have hFlux := (oddQuadrupoleAnnularFlux_integrable hs hst hw hSupp hg ha h₁).congr_fun
    (fun r hr => (hEq r hr).symm) measurableSet_Ioi
  have hZero (r : ℝ) (hr : r ∈ Ioi (0 : ℝ) \ Ioi a) : flux r = 0 := by
    have hle : r ≤ a := le_of_not_gt hr.2
    have hi : (∫ y in (0 : ℝ)..r, g y) = 0 := by
      calc
        (∫ y in (0 : ℝ)..r, g y) = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro y hy
          rw [uIcc_of_le hr.1.le] at hy
          exact h₀ y (hy.2.trans hle)
        _ = 0 := intervalIntegral.integral_zero
    simp [flux, tensorT, h₀ r hle, hi]
  have hSub : Ioi a ⊆ Ioi (0 : ℝ) := fun _ hr => ha.trans hr
  constructor
  · exact hFlux.of_forall_sdiff_eq_zero measurableSet_Ioi hZero
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hSub hZero,
      setIntegral_congr_fun measurableSet_Ioi hEq]
    exact oddQuadrupoleAnnularPairing hs hw.continuous.continuousOn hg ha h₀ h₁
      (oddQuadrupoleAnnularFlux_integrable hs hst hw hSupp hg ha h₁)

end QG.Scalar.Laboratory
