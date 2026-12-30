import QG.Scalar.Scattering.LateTime.Angles.LateAngularFactors
import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Uniform polynomial secants of the exact scalar and mixed angular factors. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private charge_hStar_pos from QG.Scalar.Scattering.Collision.Angular.ChargeFixedPoint
open private contDiff_dividedCharge_scaled_exp from QG.Scalar.Scattering.Collision.Angular.MixedAngularSmooth
open private exists_iteratedDeriv_dividedCharge_scaled_exp_le
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
open private lateAngularEdge_congr from QG.Scalar.Scattering.LateTime.Angles.LateAngularEdge

private theorem lateAngularFactorCharge {X : Type} [NormedAddCommGroup X] {S : ℝ → Set X}
    {y : ℝ → X → ℝ} (A : CollisionData) (c : Constants) (hc : OrderedChargeEquation c A)
    (hy : LateLocal S y) (hf : LateFloor S y) :
    LateLocal S (fun δ x => A.u (y δ x) / y δ x) := by
  let F (x : ℝ) := A.u (Real.exp x) / Real.exp x
  obtain ⟨C, hC, hder⟩ := exists_iteratedDeriv_dividedCharge_scaled_exp_le A c hc 1
  have hF : ContDiff ℝ 1 F := by
    simpa [F] using
      (contDiff_dividedCharge_scaled_exp A c hc 1 (a := 1) zero_le_one)
  have hLip : ∃ L ≥ (0 : ℝ), ∀ x y, ‖F x - F y‖ ≤ L * ‖x-y‖ := by
    refine ⟨C, hC, fun x y => ?_⟩
    exact Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun t _ => hF.differentiable one_ne_zero t) (fun t _ => by
        simpa only [F, one_mul, iteratedDeriv_one, Real.norm_eq_abs] using hder 1 one_pos t)
      convex_univ (mem_univ y) (mem_univ x)
  apply lateAngularEdge_congr hy hf ((hy.log hf).comp F hLip)
  intro δ x hpos
  simp only [F, Real.exp_log hpos]

set_option maxHeartbeats 800000 in
theorem late_angular_factor_price (A : CollisionData) (c : Constants)
    (hc : OrderedChargeEquation c A) {M : ℝ} (hM : 0 ≤ M) :
    ∃ a : ℕ, ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ ξ ∈ Icc δ 1, ∀ r ∈ Icc δ (1-δ),
      ∀ h : ℝ, |h| ≤ M → ‖lateAngularFactors A ξ r h‖ ≤ (δ^a)⁻¹ ∧
        ∀ᶠ s in 𝓝 r, ‖lateAngularFactors A ξ r h - lateAngularFactors A ξ s h‖ ≤ (δ^a)⁻¹*|r-s| := by
  let X := ℝ × ℝ × ℝ
  let S (δ : ℝ) : Set X :=
    {x | 0 < δ ∧ x.1 ∈ Icc δ 1 ∧ x.2.1 ∈ Icc δ (1-δ) ∧ |x.2.2| ≤ M}
  let ξ (_ : ℝ) (x : X) := x.1
  let r (_ : ℝ) (x : X) := x.2.1
  let h (_ : ℝ) (x : X) := x.2.2
  have hInput : LateLocal S (fun _ x => x) := by
    apply LateLocal.input (M := 1+M)
    rintro δ x ⟨hδ, hξ, hr, hh⟩
    have hr₁ : x.2.1 ≤ 1 := hr.2.trans (sub_le_self _ hδ.le)
    have hOne : (1 : ℝ) ≤ 1+M := le_add_of_nonneg_right hM
    rw [Prod.norm_def, Prod.norm_def, Real.norm_of_nonneg (hδ.le.trans hξ.1),
      Real.norm_of_nonneg (hδ.le.trans hr.1), Real.norm_eq_abs]
    exact max_le (hξ.2.trans hOne) (max_le (hr₁.trans hOne)
      (hh.trans (le_add_of_nonneg_left zero_le_one)))
  have hξ : LateLocal S ξ := hInput.fst
  have hr : LateLocal S r := hInput.snd.fst
  have hh : LateLocal S h := hInput.snd.snd
  have hξFloor : LateFloor S ξ :=
    ⟨1, Eventually.of_forall fun δ x hx => (pow_one δ).trans_le hx.2.1.1⟩
  have hrFloor : LateFloor S r :=
    ⟨1, Eventually.of_forall fun δ x hx => (pow_one δ).trans_le hx.2.2.1.1⟩
  have huFloor : LateFloor S (fun δ x => 1-r δ x) := by
    refine ⟨1, Eventually.of_forall fun δ x hx => ?_⟩
    rw [pow_one]
    exact le_sub_comm.mp hx.2.2.1.2
  let d (δ : ℝ) (x : X) := r δ x * (1-r δ x)
  let w (δ : ℝ) (x : X) := ξ δ x * Real.sqrt (1-d δ x)
  let v (δ : ℝ) (x : X) := d δ x / (1-d δ x)^(3/2 : ℝ)
  let z (δ : ℝ) (x : X) := 4*w δ x / v δ x
  let y (δ : ℝ) (x : X) := hStar*w δ x
  let Q (δ : ℝ) (x : X) := edgeQ A.χ (w δ x) (v δ x)
  have hEdge : LateLocal S w ∧ LateFloor S w ∧ LateLocal S z ∧ LateLocal S Q :=
    LateLocal.angular_edge A hξ hr hξFloor hrFloor huFloor
  obtain ⟨hw, hwFloor, hz, hQ⟩ := hEdge
  have hCharge : LateLocal S (fun δ x => A.u (y δ x) / y δ x) :=
    lateAngularFactorCharge A c hc ((LateLocal.const hStar).mul hw)
      ((LateFloor.const charge_hStar_pos).mul hwFloor)
  have hSupp : HasCompactSupport A.bump :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (A.adjustment.2.1.trans Ioo_subset_Icc_self)
  obtain ⟨C, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hSupp
    ((A.adjustment.1 1).1) (by norm_num)
  have hBump := ((LateLocal.const 1).sub ((LateLocal.const 2).mul hr)).comp A.bump
    ⟨(C : ℝ), C.coe_nonneg, hLip.norm_sub_le⟩
  have hLoop := LateLocal.loop_re A hξ hr hξFloor hrFloor huFloor
  have hFactors : LateLocal S (fun _ x => lateAngularFactors A x.1 x.2.1 x.2.2) :=
    ((((LateLocal.const Real.pi).mul hz).mul hQ).add ((hQ.pow 2).mul hLoop)).pair
      ((hQ.mul hCharge).add (hh.mul hBump))
  obtain ⟨a, ha⟩ := hFactors
  refine ⟨a, ?_⟩
  filter_upwards [ha, Ioc_mem_nhdsGT one_pos] with δ hsec hδ ξ₀ hξ₀ r₀ hr₀ h₀ hh₀
  let x : X := (ξ₀,r₀,h₀)
  have hx : x ∈ S δ := ⟨hδ.1, hξ₀, hr₀, hh₀⟩
  refine ⟨(hsec x hx x (by rw [sub_self, norm_zero]; exact pow_nonneg hδ.1.le _)).left, ?_⟩
  have hdist (s : ℝ) : ‖x - ((ξ₀,s,h₀) : X)‖ = |r₀-s| := by
    change max ‖ξ₀-ξ₀‖ (max ‖r₀-s‖ ‖h₀-h₀‖) = _
    simp only [sub_self, norm_zero]
    rw [max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _), Real.norm_eq_abs]
  filter_upwards [Metric.ball_mem_nhds r₀ (pow_pos hδ.1 a)] with s hs
  rw [Metric.mem_ball, dist_comm, Real.dist_eq] at hs
  have hnear : ‖x - ((ξ₀,s,h₀) : X)‖ ≤ δ^a := (hdist s).trans_le hs.le
  have hdiff := (hsec x hx (ξ₀,s,h₀) hnear).diff
  rw [hdist s] at hdiff
  exact hdiff

end QG.Scalar.Scattering
