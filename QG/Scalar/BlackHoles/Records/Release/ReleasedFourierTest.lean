import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentTransfersCutoff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The actual age, window and centre analysis commutes with every
constant operator on the physical fibre. The compact formulas use
Bochner integrals which need not exist at all parameter values. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.ReleasedColumn QG.Scalar.Barriers

namespace QG.Scalar.Records

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f J F}

private theorem releaseFourier_comp_boundedBelow {H : Hilbert}
    (A : Op H) (hA : AntilipschitzWith 1 A) (g : ℝ → ℝ) (b : ℝ)
    (v : ReleaseIndex → H.E) (p : JointIndex) :
    releaseFourier g b (A ∘ v) p = A (releaseFourier g b v p) := by
  unfold releaseFourier momentumFourier shiftedWindow doubleFourier negativeFourier hardTransform
  simp only [Function.comp_apply, ← map_smul, ← ContinuousLinearMap.map_smul_of_tower,
    A.integral_comp_comm' hA]

private theorem releasedFourier_compact (I : QG.Canonical.BH.Inputs B) (R : ℝ)
    (A : Op x.H) (hA : AntilipschitzWith 1 A)
    (v : ReleaseIndex → x.H.E)
    (hv : MemLp v 2 ((I.released.placement R).labelMeasure.prod volume)) (N : ℕ)
    (hN : ∀ q u X, (N:ℝ) < |u| ∨ (N:ℝ) < ‖X‖ → v (q,u,X) = 0) :
    let T := I.released.fourier R true
    T (A.compLpL 2 _ (hv.toLp v)) = A.compLpL 2 _ (T (hv.toLp v)) := by
  intro T
  have hm := A.comp_memLp' hv
  have he : A.compLpL 2 _ (hv.toLp v) = hm.toLp (A ∘ v) := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (hv.toLp v),hv.coeFn_toLp,hm.coeFn_toLp] with z hz h₁ h₂
    rw [hz,h₁,h₂,Function.comp_apply]
  rw [he]
  have hc : ∀ q u X, (N:ℝ) < |u| ∨ (N:ℝ) < ‖X‖ → (A ∘ v) (q,u,X) = 0 :=
    fun q u X h => by rw [Function.comp_apply,hN q u X h,map_zero]
  apply Lp.ext
  filter_upwards [I.released.fourierCompact R (A ∘ v) hm N hc,
    A.coeFn_compLpL (T (hv.toLp v)), I.released.fourierCompact R v hv N hN] with p h₁ h₂ h₃
  exact h₁.trans ((releaseFourier_comp_boundedBelow A hA _ _ _ p).trans
    ((congrArg A h₃.symm).trans h₂.symm))

private theorem releasedFourier_boundedBelow (I : QG.Canonical.BH.Inputs B) (R : ℝ)
    (A : Op x.H) (hA : AntilipschitzWith 1 A)
    (v : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)) :
    let T := I.released.fourier R true
    T (A.compLpL 2 _ v) = A.compLpL 2 _ (T v) := by
  intro T
  let ν := ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)
  let μ := ((I.released.placement R).labelMeasure.prod volume : Measure JointIndex)
  let g (N : ℕ) := (transferCut N).indicator (⇑v)
  have hg (N : ℕ) : MemLp (g N) 2 ν :=
    (Lp.memLp v).indicator (measurableSet_transferCut N).nullMeasurableSet
  let vN (N : ℕ) := (hg N).toLp (g N)
  have hlim : Tendsto vN atTop (𝓝 v) := by
    have hl := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg _ (Lp.memLp v)).2
      (tendsto_eLpNorm_transferCut_sub (Lp.memLp v))
    rwa [Lp.toLp_coeFn] at hl
  have he (N : ℕ) : T (A.compLpL 2 ν (vN N)) = A.compLpL 2 μ (T (vN N)) := by
    apply releasedFourier_compact I R A hA (g N) (hg N) N
    intro q u X h
    exact indicator_of_notMem
      (fun hin : (q,u,X) ∈ transferCut N => h.elim (not_lt_of_ge hin.1) (not_lt_of_ge hin.2)) _
  have hl := (T.continuous.comp (A.compLpL 2 ν).continuous).continuousAt.tendsto.comp hlim
  have hr := ((A.compLpL 2 μ).continuous.comp T.continuous).continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique (hl.congr he) hr

private theorem released_id_comp {H : Hilbert} {α : Type} [MeasurableSpace α] {μ : Measure α}
    (v : Lp H.E 2 μ) : (1 : Op H).compLpL 2 μ v = v := by
  apply Lp.ext
  exact (1 : Op H).coeFn_compLpL v

/-- On the full direct integral one can remove the bounded-below
hypothesis by adding a scalar multiple of the identity. -/
theorem releasedFourier_test (I : QG.Canonical.BH.Inputs B) (R : ℝ)
    (A : Op x.H)
    (v : Lp x.H.E 2 ((I.released.placement R).labelMeasure.prod volume : Measure ReleaseIndex)) :
    let T := I.released.fourier R true
    T (A.compLpL 2 _ v) = A.compLpL 2 _ (T v) := by
  intro T
  let s : ℂ := ↑(‖A‖+1)
  let D := A + s • (1 : Op x.H)
  have hs : ‖s‖ = ‖A‖+1 := by rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  have hD : AntilipschitzWith 1 D := by
    apply D.antilipschitz_of_bound
    intro z
    rw [NNReal.coe_one, one_mul]
    change ‖z‖ ≤ ‖A z + s • z‖
    have h := norm_sub_le (A z + s • z) (A z)
    rw [add_sub_cancel_left, norm_smul, hs] at h
    linarith only [h,A.le_opNorm z]
  have h : T (D.compLpL 2 _ v) = D.compLpL 2 _ (T v) := releasedFourier_boundedBelow I R D hD v
  simp only [D, ContinuousLinearMap.add_compLpL, ContinuousLinearMap.smul_compLpL,
    add_apply, smul_apply, released_id_comp,
    map_add, map_smul, add_left_inj] at h
  exact h

end QG.Scalar.Records
