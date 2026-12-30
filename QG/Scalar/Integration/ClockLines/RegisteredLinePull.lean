import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions

/-! The compact release formula determines the scalar and rest rotation
actions of the positive Fourier isometry on the full line. -/

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH
open Canonical.ReleasedColumn (JointIndex ReleaseIndex releaseFourier)
open Barriers (transferCut measurableSet_transferCut tendsto_eLpNorm_transferCut_sub)
open private pullRelease pullJoint release_preserving joint_preserving releaseFourier_pull
  from QG.Scalar.BlackHoles.Binding.Occupation.OccupiedFourierActions
open private releaseFourier_comp_boundedBelow released_id_comp from QG.Scalar.BlackHoles.Records.Release.ReleasedFourierTest

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (μ : Measure Front.Fine)

local notation "inputMeasure" => (μ.prod (volume : Measure (ℝ × Space3)))
local notation "jointMeasure" => (μ.prod (volume : Measure (ℝ × ℝ × Space3)))

private theorem lineFourier_pull_boundedBelow
    (bump : ℝ → ℝ) (shear : ℝ)
    (U : Lp x.H.E 2 inputMeasure →ₗᵢ[ℂ] Lp x.H.E 2 jointMeasure)
    (hCompact : ∀ (g : ReleaseIndex → x.H.E) (hg : MemLp g 2 inputMeasure) (N : ℕ),
      (∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → g (q, u, X) = 0) →
        U (hg.toLp g) =ᵐ[jointMeasure] releaseFourier (H := x.H) bump shear g)
    (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T μ μ) (hDyad : ∀ q, (T q).1.1 = q.1.1)
    (D : Space3 ≃ₗᵢ[ℝ] Space3) (A : Op x.H) (hA : AntilipschitzWith 1 A)
    (v : Lp x.H.E 2 inputMeasure) :
    U (A.compLpL 2 inputMeasure
      (Lp.compMeasurePreserving (pullRelease T D) (release_preserving hT D) v)) =
      A.compLpL 2 jointMeasure
        (Lp.compMeasurePreserving (pullJoint T D) (joint_preserving hT D) (U v)) := by
  let P := Lp.compMeasurePreservingₗᵢ (E := x.H.E) (p := 2) ℂ (pullRelease T D) (release_preserving hT D)
  let Q := Lp.compMeasurePreservingₗᵢ (E := x.H.E) (p := 2) ℂ (pullJoint T D) (joint_preserving hT D)
  let P' := (A.compLpL 2 inputMeasure).comp P.toContinuousLinearMap
  let Q' := (A.compLpL 2 jointMeasure).comp Q.toContinuousLinearMap
  change U (P' v) = Q' (U v)
  let g (N : ℕ) := (transferCut N).indicator (⇑v)
  have hg (N : ℕ) : MemLp (g N) 2 inputMeasure :=
    (Lp.memLp v).indicator (measurableSet_transferCut N).nullMeasurableSet
  let vN (N : ℕ) := (hg N).toLp (g N)
  have hlim : Tendsto vN atTop (𝓝 v) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg _ (Lp.memLp v)).2
      (tendsto_eLpNorm_transferCut_sub (Lp.memLp v))
    rwa [Lp.toLp_coeFn] at h
  have hcompact (N : ℕ) : U (P' (vN N)) = Q' (U (vN N)) := by
    let gD := g N ∘ pullRelease T D
    let gA := A ∘ gD
    have hgD : MemLp gD 2 inputMeasure := (hg N).comp_measurePreserving (release_preserving hT D)
    have hgA : MemLp gA 2 inputMeasure := A.comp_memLp' hgD
    have hc (q : Front.Fine) (u : ℝ) (X : Space3) (h : (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖) :
        g N (q, u, X) = 0 :=
      indicator_of_notMem
        (fun hin : (q, u, X) ∈ transferCut N => h.elim (not_lt_of_ge hin.1) (not_lt_of_ge hin.2)) _
    have hcA (q : Front.Fine) (u : ℝ) (X : Space3) (h : (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖) :
        gA (q, u, X) = 0 := by
      change A (g N (T q, u, D X)) = 0
      rw [hc (T q) u (D X) (by simpa only [D.norm_map] using h), map_zero]
    have hP : P (vN N) = hgD.toLp gD := rfl
    have hPA : P' (vN N) = hgA.toLp gA := by
      change A.compLpL 2 inputMeasure (P (vN N)) = _
      rw [hP]
      apply Lp.ext
      filter_upwards [A.coeFn_compLpL (hgD.toLp gD), hgD.coeFn_toLp, hgA.coeFn_toLp] with p hp hd ha
      rw [hp, hd, ha]
      rfl
    change U (P' (vN N)) = A.compLpL 2 jointMeasure (Q (U (vN N)))
    rw [hPA]
    apply Lp.ext
    filter_upwards [hCompact gA hgA N hcA, A.coeFn_compLpL (Q (U (vN N))),
      Lp.coeFn_compMeasurePreserving (U (vN N)) (joint_preserving hT D),
      (joint_preserving hT D).quasiMeasurePreserving.ae (hCompact (g N) (hg N) N hc)]
      with p hp hOp hQ hU
    calc
      _ = releaseFourier (H := x.H) bump shear gA p := hp
      _ = A (releaseFourier (H := x.H) bump shear gD p) :=
        releaseFourier_comp_boundedBelow A hA bump shear gD p
      _ = A (releaseFourier (H := x.H) bump shear (g N) (pullJoint T D p)) :=
        congrArg A (releaseFourier_pull bump shear T hDyad D (g N) p)
      _ = A (Q (U (vN N)) p) := congrArg A (hU.symm.trans hQ.symm)
      _ = _ := hOp.symm
  have hleft := (U.continuous.comp P'.continuous).continuousAt.tendsto.comp hlim
  have hright := (Q'.continuous.comp U.continuous).continuousAt.tendsto.comp hlim
  exact tendsto_nhds_unique (hleft.congr hcompact) hright

private theorem lineFourier_pull_op
    (bump : ℝ → ℝ) (shear : ℝ)
    (U : Lp x.H.E 2 inputMeasure →ₗᵢ[ℂ] Lp x.H.E 2 jointMeasure)
    (hCompact : ∀ (g : ReleaseIndex → x.H.E) (hg : MemLp g 2 inputMeasure) (N : ℕ),
      (∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → g (q, u, X) = 0) →
        U (hg.toLp g) =ᵐ[jointMeasure] releaseFourier (H := x.H) bump shear g)
    (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T μ μ) (hDyad : ∀ q, (T q).1.1 = q.1.1)
    (D : Space3 ≃ₗᵢ[ℝ] Space3) (A : Op x.H) (v : Lp x.H.E 2 inputMeasure) :
    U (A.compLpL 2 inputMeasure
      (Lp.compMeasurePreserving (pullRelease T D) (release_preserving hT D) v)) =
      A.compLpL 2 jointMeasure
        (Lp.compMeasurePreserving (pullJoint T D) (joint_preserving hT D) (U v)) := by
  let s : ℂ := ↑(‖A‖ + 1)
  let B := A + s • (1 : Op x.H)
  have hs : ‖s‖ = ‖A‖ + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hB : AntilipschitzWith 1 B := by
    apply B.antilipschitz_of_bound
    intro z
    rw [NNReal.coe_one, one_mul]
    change ‖z‖ ≤ ‖A z + s • z‖
    have h := norm_sub_le (A z + s • z) (A z)
    rw [add_sub_cancel_left, norm_smul, hs] at h
    linarith only [h, A.le_opNorm z]
  have hI : AntilipschitzWith 1 (1 : Op x.H) := by
    apply (1 : Op x.H).antilipschitz_of_bound
    intro z
    rw [NNReal.coe_one, one_mul, one_apply_eq_self]
  have h := lineFourier_pull_boundedBelow x μ bump shear U hCompact T hT hDyad D B hB v
  have h₀ := lineFourier_pull_boundedBelow x μ bump shear U hCompact T hT hDyad D (1 : Op x.H) hI v
  simp only [released_id_comp] at h₀
  simp only [B, add_compLpL, smul_compLpL, add_apply, smul_apply, released_id_comp, map_add, map_smul] at h
  rw [h₀] at h
  exact add_right_cancel h

/-- The positive Fourier map intertwines a dyad-preserving label and centre
pullback with the same momentum pullback and the same constant fibre operator. -/
theorem lineFourier_covariance [IsFiniteMeasure μ]
    (bump : ℝ → ℝ) (shear : ℝ)
    (U : Lp x.H.E 2 inputMeasure →ₗᵢ[ℂ] Lp x.H.E 2 jointMeasure)
    (hCompact : ∀ (g : ReleaseIndex → x.H.E) (hg : MemLp g 2 inputMeasure) (N : ℕ),
      (∀ q u X, (N : ℝ) < |u| ∨ (N : ℝ) < ‖X‖ → g (q, u, X) = 0) →
        U (hg.toLp g) =ᵐ[jointMeasure] releaseFourier (H := x.H) bump shear g)
    (T : Front.Fine → Front.Fine)
    (hT : MeasurePreserving T μ μ) (hDyad : ∀ q, (T q).1.1 = q.1.1)
    (D : Space3 ≃ₗᵢ[ℝ] Space3) (A : Op x.H) (v w : Lp x.H.E 2 inputMeasure)
    (hw : ∀ᵐ p : ReleaseIndex ∂inputMeasure, w p = A (v (T p.1, p.2.1, D p.2.2))) :
    ∀ᵐ p : JointIndex ∂jointMeasure,
      U w p = A (U v (T p.1, p.2.1, p.2.2.1, D p.2.2.2)) := by
  let P := Lp.compMeasurePreserving (pullRelease T D) (release_preserving hT D) v
  let Q := Lp.compMeasurePreserving (pullJoint T D) (joint_preserving hT D) (U v)
  have hP : w = A.compLpL 2 inputMeasure P := by
    apply Lp.ext
    filter_upwards [hw, A.coeFn_compLpL P, Lp.coeFn_compMeasurePreserving v (release_preserving hT D)]
      with p hp hA hv
    exact hp.trans ((congrArg A hv.symm).trans hA.symm)
  have hU : U w = A.compLpL 2 jointMeasure Q := by
    rw [hP]
    exact lineFourier_pull_op x μ bump shear U hCompact T hT hDyad D A v
  change ∀ᵐ p ∂jointMeasure, U w p = A (U v (pullJoint T D p))
  rw [hU]
  filter_upwards [A.coeFn_compLpL Q, Lp.coeFn_compMeasurePreserving (U v) (joint_preserving hT D)]
    with p hp hQ
  exact hp.trans (congrArg A hQ)

end QG.Scalar.Integration.RegisteredClockBlocks
