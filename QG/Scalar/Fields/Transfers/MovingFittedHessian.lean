import QG.Canonical.BlackHoles.ClockFit
import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The Hessian of the scheduled fitted energy on a smooth parameter
chart. The dyadic partition is differentiated on its actual support,
including transition dates when the partition derivatives contribute. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Canonical.BH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem fitted_prefix (s : Schedule) (b : Fits) (R M : ℝ)
    (y : E → Amp) (p : E) (hM : R * e₀ (y p) < M)
    (h : ContinuousAt (fun z => R * e₀ (y z)) p) :
    ∃ N : ℕ, (∀ j ≥ N, M < r j / 2) ∧
      (fun z => fitted s b R (y z)) =ᶠ[𝓝 p]
        fun z => ∑ j ∈ Finset.range N,
          s.χ j (R * e₀ (y z)) ^ 2 * (r j / R) * b.energy j (native R j (y z)) := by
  have hpow : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hpow.eventually (eventually_gt_atTop (2 * M)))
  refine ⟨N, fun j hj => (lt_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm M] using hN j hj), ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds hM)] with z hz
  unfold fitted
  refine tsum_eq_sum (s := Finset.range N) (fun j hj => ?_)
  have hle : N ≤ j := Nat.le_of_not_gt (fun hj' => hj (Finset.mem_range.mpr hj'))
  have hcut : s.χ j (R * e₀ (y z)) = 0 := by
    by_contra hc
    have hs := (s.support j).2.1 (subset_tsupport _ hc)
    have hlow : r j / 2 ≤ R * e₀ (y z) := hs.1
    linarith [hN j hle]
  simp [hcut]

private theorem fitted_second_apply {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) (v w : E) :
    iteratedFDeriv ℝ 2 f p ![v, w] = fderiv ℝ (fun z => fderiv ℝ f z w) p v := by
  have hd := hf.differentiableAt_iteratedFDeriv (m := 1) (by decide)
  rw [hd.iteratedFDeriv_succ_apply_left' (m := ![v, w])]
  simp [iteratedFDeriv_one_apply]

private theorem fitted_second_mul {a b : E → ℝ} {p : E}
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) (v w : E) :
    iteratedFDeriv ℝ 2 (fun z => a z * b z) p ![v, w] =
      a p * iteratedFDeriv ℝ 2 b p ![v, w] +
      fderiv ℝ a p v * fderiv ℝ b p w + fderiv ℝ a p w * fderiv ℝ b p v +
      iteratedFDeriv ℝ 2 a p ![v, w] * b p := by
  have ha' := ha.differentiableAt (by decide)
  have hb' := hb.differentiableAt (by decide)
  have hda := (ha.fderiv_right_succ : ContDiffAt ℝ 1 (fderiv ℝ a) p).differentiableAt_one
  have hdb := (hb.fderiv_right_succ : ContDiffAt ℝ 1 (fderiv ℝ b) p).differentiableAt_one
  have hda' : DifferentiableAt ℝ (fun z => fderiv ℝ a z w) p := hda.clm_apply (differentiableAt_const w)
  have hdb' : DifferentiableAt ℝ (fun z => fderiv ℝ b z w) p := hdb.clm_apply (differentiableAt_const w)
  have hFirst : (fun z => fderiv ℝ (fun u => a u * b u) z w) =ᶠ[𝓝 p]
      fun z => a z * fderiv ℝ b z w + fderiv ℝ a z w * b z := by
    filter_upwards [ha.eventually (by decide), hb.eventually (by decide)] with z ha hb
    change fderiv ℝ (a * b) z w = _
    simpa only [add_apply, smul_apply,
      smul_eq_mul, mul_comm (b z)] using congrArg (fun A : E →L[ℝ] ℝ => A w)
      ((ha.differentiableAt (by decide)).hasFDerivAt.mul
        (hb.differentiableAt (by decide)).hasFDerivAt).fderiv
  rw [fitted_second_apply (ha.mul hb), fitted_second_apply ha, fitted_second_apply hb,
    hFirst.fderiv_eq]
  have hProd := ((ha'.hasFDerivAt.mul hdb'.hasFDerivAt).add (hda'.hasFDerivAt.mul hb'.hasFDerivAt)).fderiv
  change fderiv ℝ (fun z => a z * fderiv ℝ b z w + fderiv ℝ a z w * b z) p = _ at hProd
  rw [hProd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem fitted_second_gate {a b : E → ℝ} {p : E}
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) (v w : E) :
    iteratedFDeriv ℝ 2 (fun z => a z ^ 2 * b z) p ![v, w] =
      a p ^ 2 * iteratedFDeriv ℝ 2 b p ![v, w] +
      2 * a p * (fderiv ℝ a p v * fderiv ℝ b p w + fderiv ℝ a p w * fderiv ℝ b p v) +
      (2 * fderiv ℝ a p v * fderiv ℝ a p w +
        2 * a p * iteratedFDeriv ℝ 2 a p ![v, w]) * b p := by
  simp only [pow_two]
  have hA := (ha.differentiableAt (by decide)).hasFDerivAt
  have hSq := (hA.mul hA).fderiv
  change fderiv ℝ (fun z => a z * a z) p = _ at hSq
  rw [fitted_second_mul (ha.mul ha) hb, fitted_second_mul ha ha, hSq]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- The actual scheduled fitted function has a finite Hessian on a smooth
parameter chart. The same finite prefix works on the two sides of the
base point, including the derivatives of both gates multiplying each
native energy row. -/
theorem fittedSchedule_hessian (s : Schedule) (b : Fits) (R : ℝ)
    (y : E → Amp) (p : E)
    (hE : ContDiffAt ℝ 2 (fun z => R * e₀ (y z)) p)
    (hB : ∀ j, ContDiffAt ℝ 2 (fun z => b.energy j (native R j (y z))) p) :
    let a (j : ℕ) (z : E) := s.χ j (R * e₀ (y z))
    let g (j : ℕ) (z : E) := (r j / R) * b.energy j (native R j (y z))
    ContDiffAt ℝ 2 (fun z => fitted s b R (y z)) p ∧
      ∃ N : ℕ, ∀ v w : E,
        iteratedFDeriv ℝ 2 (fun z => fitted s b R (y z)) p ![v, w] =
        ∑ j ∈ Finset.range N,
          (a j p ^ 2 * iteratedFDeriv ℝ 2 (g j) p ![v, w] +
          2 * a j p * (fderiv ℝ (a j) p v * fderiv ℝ (g j) p w +
            fderiv ℝ (a j) p w * fderiv ℝ (g j) p v) +
          (2 * fderiv ℝ (a j) p v * fderiv ℝ (a j) p w +
            2 * a j p * iteratedFDeriv ℝ 2 (a j) p ![v, w]) * g j p) := by
  dsimp only
  obtain ⟨N, _, hPrefix⟩ := fitted_prefix s b R (R * e₀ (y p) + 1) y p
    (lt_add_one _) hE.continuousAt
  let a (j : ℕ) (z : E) := s.χ j (R * e₀ (y z))
  let g (j : ℕ) (z : E) := (r j / R) * b.energy j (native R j (y z))
  have ha (j : ℕ) : ContDiffAt ℝ 2 (a j) p :=
    ((s.support j).1 2).contDiffAt.comp p hE
  have hg (j : ℕ) : ContDiffAt ℝ 2 (g j) p := contDiffAt_const.mul (hB j)
  have hj (j : ℕ) : ContDiffAt ℝ 2 (fun z => a j z ^ 2 * g j z) p :=
    ((ha j).pow 2).mul (hg j)
  have hPrefix' : (fun z => fitted s b R (y z)) =ᶠ[𝓝 p]
      fun z => ∑ j ∈ Finset.range N, a j z ^ 2 * g j z := by
    filter_upwards [hPrefix] with z hz
    rw [hz]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_assoc _ _ _
  refine ⟨(ContDiffAt.sum fun j _ => hj j).congr_of_eventuallyEq hPrefix', N, ?_⟩
  intro v w
  rw [(hPrefix'.iteratedFDeriv ℝ 2).eq_of_nhds, iteratedFDeriv_fun_sum_apply (fun j _ => hj j),
    sum_apply]
  exact Finset.sum_congr rfl (fun j _ => fitted_second_gate (ha j) (hg j) v w)


open private labelEnergyAmplitude labelEnergyAmplitude_norm
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-- On an affine finite-dimensional plane of input labels the mass argument
of the scheduled gates is smooth, including at the vacuum. -/
theorem fittedSchedule_labelEnergy_smooth [FiniteDimensional ℝ E]
    (R : ℝ) (a : Label) (A : E →ₗ[ℝ] Label) :
    ContDiff ℝ ∞ (fun z => R * e₀ (energyData units (a + A z))) := by
  let L := labelEnergyAmplitude units
  let T : E →L[ℝ] Boson.RealFrameAmbient := (L.comp A).toContinuousLinearMap
  have h (z : E) : e₀ (energyData units (a + A z)) = ‖L a + T z‖ ^ 2 := by
    change normAmp (energyData units (a + A z)) ^ 2 = ‖L a + L (A z)‖ ^ 2
    rw [← QG.Scalar.Geometry.Dirichlet.freeEnergy_eq_normAmp_sq, ← map_add]
    exact (labelEnergyAmplitude_norm units _).symm
  simp_rw [h]
  exact contDiff_const.mul ((contDiff_const.add T.contDiff).norm_sq ℝ)

section MovingOneBody

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The fitted one-body expectation contributes derivatives of both
amplitude slots and of the operator itself. This is the coefficient of the
ordered one-body term on an affine amplitude chart before Wick ordering. -/
theorem moving_affine_oneBody_hessian (U : E → V →L[ℝ] V)
    (q : V) (A : E →L[ℝ] V) {p : E} (hU : ContDiffAt ℝ 2 U p) (v w : E) :
    let x (z : E) := q + A z
    let Uv := fderiv ℝ U p v
    let Uw := fderiv ℝ U p w
    let Uvw := fderiv ℝ (fun z => fderiv ℝ U z w) p v
    iteratedFDeriv ℝ 2 (fun z => ⟪x z, U z (x z)⟫_ℝ) p ![v, w] =
      ⟪A v, U p (A w)⟫_ℝ + ⟪A w, U p (A v)⟫_ℝ +
      ⟪A v, Uw (x p)⟫_ℝ + ⟪A w, Uv (x p)⟫_ℝ +
      ⟪x p, Uv (A w)⟫_ℝ + ⟪x p, Uw (A v)⟫_ℝ +
      ⟪x p, Uvw (x p)⟫_ℝ := by
  dsimp only
  let x (z : E) := q + A z
  change iteratedFDeriv ℝ 2 (fun z => ⟪x z, U z (x z)⟫_ℝ) p ![v, w] = _
  have hx (z : E) : HasFDerivAt x A z := by
    change HasFDerivAt ((fun _ : E => q) + (A : E → V)) A z
    simpa only [zero_add] using (hasFDerivAt_const q z).add A.hasFDerivAt
  have hxC : ContDiff ℝ 2 x := contDiff_const.add A.contDiff
  have hBody : ContDiffAt ℝ 2 (fun z => ⟪x z, U z (x z)⟫_ℝ) p :=
    hxC.contDiffAt.inner ℝ (hU.clm_apply hxC.contDiffAt)
  let dU (z : E) := fderiv ℝ U z w
  have hFirst : (fun z => fderiv ℝ (fun y => ⟪x y, U y (x y)⟫_ℝ) z w) =ᶠ[𝓝 p]
      fun z => ⟪x z, U z (A w) + dU z (x z)⟫_ℝ + ⟪A w, U z (x z)⟫_ℝ := by
    filter_upwards [hU.eventually (by decide)] with z hz
    have hUz := (hz.differentiableAt (by decide)).hasFDerivAt
    rw [fderiv_inner_apply ℝ (hx z).differentiableAt (hUz.clm_apply (hx z)).differentiableAt,
      (hx z).fderiv, (hUz.clm_apply (hx z)).fderiv]
    rfl
  rw [fitted_second_apply hBody, hFirst.fderiv_eq]
  have hUp := (hU.differentiableAt (by decide)).hasFDerivAt
  have hdU := (hU.fderiv_right_succ : ContDiffAt ℝ 1 (fderiv ℝ U) p).differentiableAt_one
  have hdUp := (hdU.clm_apply (differentiableAt_const w)).hasFDerivAt
  have h₁ := hUp.clm_apply (hasFDerivAt_const (A w) p)
  have h₂ := hdUp.clm_apply (hx p)
  have h₃ := hUp.clm_apply (hx p)
  have hD := (((hx p).inner ℝ (h₁.add h₂)).add
    ((hasFDerivAt_const (A w) p).inner ℝ h₃)).fderiv
  change fderiv ℝ (fun z => ⟪x z, U z (A w) + dU z (x z)⟫_ℝ + ⟪A w, U z (x z)⟫_ℝ) p = _ at hD
  rw [hD]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero,
    fderivInnerCLM_apply, inner_add_right, inner_zero_left, zero_add, add_zero, x, Pi.add_apply]
  abel

end MovingOneBody

end QG.Scalar.Fields
