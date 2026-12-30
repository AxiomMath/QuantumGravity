import QG.Scalar.Fields.Newton.Cubic.NewtonInitialFrame
import QG.Scalar.Laboratory.NewtonEscapeOverlap
import QG.Scalar.Laboratory.NewtonEscapeSensor
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowPull

/-! The true low-energy projection at a Newton entrance. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Recognition QG.Spectral
open private fieldMap_preserves_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnKickPower
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {F : Factors x}

private theorem escape_rate {b C K : ℝ} (hb : b ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ d : ℝ,
      L * |b| * d^2 ≤ C * (K * L^(3/4:ℝ) + L^(3/4:ℝ)) → d < ε := by
  have hb' := abs_pos.mpr hb
  have hTop := tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hTop.eventually_gt_atTop (C * (K + 1) / (|b| * ε^2))] with L hL hLarge d hd
  have hLimit := (div_lt_iff₀ (by positivity : 0 < |b| * ε^2)).mp hLarge
  have hLt : L * |b| * d^2 < L * |b| * ε^2 := calc
    _ ≤ C * (K * L^(3/4:ℝ) + L^(3/4:ℝ)) := hd
    _ = C * (K + 1) * L^(3/4:ℝ) := by ring
    _ < L^(1/4:ℝ) * (|b| * ε^2) * L^(3/4:ℝ) :=
      mul_lt_mul_of_pos_right hLimit (by positivity)
    _ = L^(1/4:ℝ) * L^(3/4:ℝ) * (|b| * ε^2) := by ring
    _ = L * |b| * ε^2 := by
      rw [← Real.rpow_add hL, show (1/4:ℝ) + 3/4 = 1 by norm_num, Real.rpow_one, mul_assoc]
  have hs := lt_of_mul_lt_mul_left hLt (mul_nonneg hL.le hb'.le)
  nlinarith

/-- At every fixed positive strength on any of the seven trials the
true energy escapes the growing cut. The auxiliary quadrature sees a
signal proportional to L, whereas pulling the low projection through
the installed field and dilation costs only three quarters of a power. -/
theorem newton_launch_escape_first (hF : Assigned x F) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (inverse : PathFirstInverse x) {p q f : Test} {E : TT} {z h : Label}
    (hz : NewtonTrial p q f E z h) (hc : calibrationData p q f E) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => ‖x.D.energy.P (Iic (L^(1/4:ℝ))) (launch w (a • z) L)‖)
      atTop (𝓝 0) := by
  have hFree : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have ho : x.o = S.vac := by
    change x.C.D.S.vacuum = S.vac
    rw [x.Q.vacuum, hx]
    rfl
  have hVac : x.J S.vac = x.o := ho ▸ fieldMap_preserves_vacuum hF
  let Z := a • z
  obtain ⟨g, b, hb, hPair⟩ := newton_escape_sensor A hz hc ha
  obtain ⟨C, _, hOverlap⟩ := newton_escape_overlap (c := c) S g
  obtain ⟨K, _, hPull⟩ := newton_low_pull_first S hFree inverse
  have hQuadratic := newton_initial_residual_graph A S B {Z} isCompact_singleton 1
    (3/4) (by norm_num)
  let ev : Events x.H ℝ :=
    ⟨x.D.energy.P, x.D.energy.unit, x.D.energy.symm, x.D.energy.inter⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), hQuadratic, escape_rate (C := C) (K := K) hb hε]
    with L hLarge hQ hRate
  have hL := zero_lt_one.trans_le hLarge
  let u := launch w Z L
  let y := ev.P (Iic (L^(1/4:ℝ))) u
  let W := x.J.symm.trans (S.scaling L).symm
  let r := amplitude c.hbar Z
  let d := responseLargeKickCenterLabel A hL r
  let Q := (responseLargeKickQuadratic A hL r).action S B (-1/c.hbar)
  let v := Q S.vac
  let D := S.displacement (L • d)
  have hu : ‖u‖ = 1 := by
    unfold u launch
    rw [LinearIsometryEquiv.norm_map, ho, S.vac_norm]
  have hy : ‖W y‖ ≤ 1 := by
    rw [W.norm_map]
    exact (ev.contract measurableSet_Iic u).trans hu.le
  have hv : ‖v‖ ≤ 1 := (Q.norm_map S.vac).le.trans S.vac_norm.le
  obtain ⟨hd, ζ, hζ, hSplit⟩ := response_large_first_kick_displaced_center w A S B hx hL
    (amplitude_valid c.quantum Z)
  have hW : W u = ζ • D v := by
    have he := hSplit S.vac
    have hDilate : dilate L (L • r) = L • dilate L r := dilate_smul_amp L (L : ℂ) _
    rw [S.scaling_vac hL, hVac, hDilate] at he
    change (S.scaling L).symm (x.J.symm (w.W (L • dilate L (amplitude c.hbar Z)) x.o)) = _
    rw [he, map_smul, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨s, hs, hsN⟩ := hQ hL Z rfl S.vac S.vac
    (relativeEntry_vacuum_joint_graph S c.hbar _)
  rw [S.vac_norm, mul_one] at hsN
  obtain ⟨t, ht, htN⟩ := (QG.Scalar.Integration.JointOrders.marginals c.quantum (Nat.cast_nonneg 1) hs).2
  obtain ⟨t', ht', ht'N⟩ := powerMono (S.energyScale c.quantum).nonnegative
    (show (1/2:ℝ) ≤ ((1:ℕ):ℝ) by norm_num) ht
  have hHalf : (S.fock c.hbar).energy.graphBound (1/2) v (L^(3/4:ℝ)) :=
    ⟨t', ht', ht'N.trans (htN.trans hsN)⟩
  have hTest : ‖⟪W y, D v⟫_ℂ‖ = ‖y‖^2 := calc
    _ = ‖⟪W y, W u⟫_ℂ‖ := by rw [hW, inner_smul_right, norm_mul, hζ, one_mul]
    _ = ‖⟪u, y⟫_ℂ‖ := by rw [W.inner_map_map, norm_inner_symm]
    _ = ‖y‖^2 := by
      unfold y
      rw [ev.expect measurableSet_Iic, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  apply hRate ‖y‖
  rw [← hTest]
  exact hOverlap hL hd (hPair hL) hy hv (hPull hLarge u hu.le) hHalf

theorem newton_launch_escape (hF : Assigned x F) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    (inverse : PathInverse x) {p q f : Test} {E : TT} {z h : Label}
    (hz : NewtonTrial p q f E z h) (hc : calibrationData p q f E) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun L : ℝ => ‖x.D.energy.P (Iic (L^(1/4:ℝ))) (launch w (a • z) L)‖)
      atTop (𝓝 0) :=
  newton_launch_escape_first hF w A S B hx inverse.first hz hc ha

end QG.Scalar.Laboratory
