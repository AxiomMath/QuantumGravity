import QG.Scalar.Fields.Reconstruction.ReadingOrbit
import QG.Scalar.Geometry.Flow.CutLimit
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFaces
import QG.Scalar.Dynamics.Einstein.Transport.OrbitBounds

/-! Convergence at the closing faces of the actual signed waits. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Fields.ReadingOrbit (OrbitStability)
open QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private coordinates_dist_le normAmp_sub_le_dist solves_restrict
  from QG.Scalar.Fields.Reconstruction.ReadingOrbit

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The analytic gradient bounds the order-zero coordinate velocity uniformly
on any certified interval with the evolution's order-six bound. -/
private theorem exact_date_dist_le {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
    {T : ℝ} {y : Amp} {f : ℝ → Amp} (hf : solves e.radius e.grad y f T)
    (hBound : ∀ s, |s| ≤ T → xNorm 6 (f s) ≤ e.bound * e.small)
    {a b : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) :
    dist (coordinates 0 (f b)) (coordinates 0 (f a)) ≤
      (e.bound * (e.bound * e.small)) * |b - a| := by
  have hVel (s : ℝ) (hs : s ∈ Icc (-T) T) :
      ‖coordinates 0 (vectorField (e.grad (f s)))‖ ≤ e.bound * (e.bound * e.small) := by
    obtain ⟨hBall, hSmooth, _⟩ := hf.2 s hs
    obtain ⟨hGrad, hAnalytic, _⟩ := e.analytic (f s) hBall
    have hInput := (lower_X (n := 2) (by decide) (hSmooth 6)).2
    calc
      _ ≤ xNorm 0 (vectorField (e.grad (f s))) :=
        coordinates_norm_le_xNorm (vectorField_X0 hGrad)
      _ = normAmp (vectorField (e.grad (f s))) := xNorm_zero_eq_normAmp _
      _ ≤ xNorm 2 (e.grad (f s)) := (vectorField_amplitude_bound hGrad).2
      _ ≤ e.bound * xNorm 2 (f s) :=
        (le_add_of_nonneg_left (abs_nonneg (e.E (f s)))).trans hAnalytic
      _ ≤ _ := mul_le_mul_of_nonneg_left (hInput.trans (hBound s (abs_le.mpr hs)))
        (zero_le_one.trans e.positive.2.2.2.1)
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (solves_coordinates_hasDerivAt hf 0 s hs).hasDerivWithinAt)
    hVel (convex_Icc (-T) T) (abs_le.mp ha) (abs_le.mp hb)

/-- At a live marked wait, convergence of the exact restart and signed date
implies convergence of the exact next prefix, including at the endpoints of
the limiting closed evolution interval. -/
theorem orbit_exact_exit {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {U : Set History} {d h : ℕ → History}
    (he : OrbitStability e) (hU : Canonical.GoodFamily e U)
    (hd : ∀ n, d n ∈ U) (hm : ∀ n, Mark (d n) (h n)) (i : ℕ)
    (hi : ∀ n, i < (h n).length) {u : Amp} {t : ℝ}
    (hu : SmoothEnergy u) (huPos : 0 < xNorm 6 u) (huSmall : xNorm 6 u ≤ e.small)
    (ht : |t| * xNorm 6 u ≤ e.time)
    (hRestart : ∀ m, Tendsto (fun n => xNorm m (Canonical.restart e (h n) i - u))
      atTop (𝓝 0))
    (hDate : Tendsto (fun n => waitTime (h n) i) atTop (𝓝 t)) :
    ∀ m, Tendsto (fun n => xNorm m (Canonical.follow e ((h n).take (i + 1)) - e.flow u t))
      atTop (𝓝 0) := by
  let T := e.time / xNorm 6 u
  let w (n : ℕ) := waitTime (h n) i
  let v (n : ℕ) := Canonical.segment e (h n) i
  let M := e.bound * e.small
  have hBound : 0 ≤ e.bound := zero_le_one.trans e.positive.2.2.2.1
  have hM : 0 ≤ M := mul_nonneg hBound e.positive.2.1.le
  have hT : 0 ≤ T := (div_pos e.positive.2.2.1 huPos).le
  have htT : |t| ≤ T := (le_div_iff₀ huPos).mpr ht
  obtain ⟨hFixed, _, hFixedBound⟩ :=
    e.evolution u (xNorm 6 u) hu le_rfl ⟨huPos, huSmall⟩
  have hFixedSix (r : ℝ) (hr : |r| ≤ T) : xNorm 6 (e.flow u r) ≤ M :=
    (hFixedBound r hr).1.trans (mul_le_mul_of_nonneg_left huSmall hBound)
  have hFixedThree (r : ℝ) (hr : |r| ≤ T) : xNorm 3 (e.flow u r) ≤ M :=
    (lower_X (n := 3) (by decide) ((hFixed.2 r (abs_le.mp hr)).2.1 6)).2.trans
      (hFixedSix r hr)
  have hStart (n : ℕ) :=
    regular_restart e (regularMark e (regular_of_goodFamily e hU (hd n)) (hm n)) (hi n)
  choose δ hδ hSize hWait using fun n => (hStart n).2
  let S (n : ℕ) := e.time / δ n
  have hDevelop (n : ℕ) := e.evolution _ _ (hStart n).1 (hSize n) (hδ n)
  have hMoving (n : ℕ) : solves e.radius e.grad (Canonical.restart e (h n) i) (v n) (S n) :=
    (hDevelop n).1
  have hMovingSix (n : ℕ) (r : ℝ) (hr : |r| ≤ S n) : xNorm 6 (v n r) ≤ M :=
    ((hDevelop n).2.2 r hr).1.trans (mul_le_mul_of_nonneg_left (hδ n).2 hBound)
  -- Clip each comparison date to the limiting interval while keeping it
  -- inside the moving interval.
  let clip (r : ℝ) := max (-T) (min T r)
  let s (n : ℕ) := clip (w n)
  have hsT (n : ℕ) : |s n| ≤ T :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hsWait (n : ℕ) : |s n| ≤ |w n| :=
    abs_le.mpr ⟨(le_min ((neg_nonpos.mpr (abs_nonneg _)).trans hT) (neg_abs_le _)).trans
      (le_max_right _ _), max_le ((neg_nonpos.mpr hT).trans (abs_nonneg _))
      ((min_le_right _ _).trans (le_abs_self _))⟩
  have hsDate : Tendsto s atTop (𝓝 t) := by
    have hClip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
    have hClipT : clip t = t :=
      (congrArg (max (-T)) (min_eq_right (abs_le.mp htT).2)).trans
        (max_eq_right (abs_le.mp htT).1)
    rw [← hClipT]
    exact hClip.continuousAt.tendsto.comp hDate
  obtain ⟨A, hA, hStability⟩ := he
  let E := Real.exp (A * M * T)
  have hCompare (n : ℕ) :
      dist (coordinates 0 (v n (s n))) (coordinates 0 (e.flow u (s n))) ≤
        2 * xNorm 0 (Canonical.restart e (h n) i - u) * E := by
    have hsS := (hsWait n).trans (hWait n)
    have hStable := hStability (solves_restrict (min_le_left (S n) T) (hMoving n))
      (solves_restrict (min_le_right (S n) T) hFixed)
      (fun r hr => hFixedThree r (hr.trans (min_le_right _ _))) (s n) (le_min hsS (hsT n))
    have hExp : Real.exp (A * M * |s n|) ≤ E :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsT n) (mul_nonneg hA.le hM))
    calc
      _ ≤ xNorm 0 (v n (s n) - e.flow u (s n)) :=
        coordinates_dist_le (((hMoving n).2 (s n) (abs_le.mp hsS)).2.1 0)
          ((hFixed.2 (s n) (abs_le.mp (hsT n))).2.1 0)
      _ ≤ _ := by
        simp only [xNorm_zero_eq_normAmp]
        exact hStable.trans (mul_le_mul_of_nonneg_left hExp
          (by rw [← xNorm_zero_eq_normAmp]; exact mul_nonneg (by norm_num) (xNorm_nonneg _ _)))
  let D := e.bound * M
  have hMovingDate (n : ℕ) :
      dist (coordinates 0 (v n (w n))) (coordinates 0 (v n (s n))) ≤ D * |w n - s n| :=
    exact_date_dist_le (hMoving n) (hMovingSix n) ((hsWait n).trans (hWait n)) (hWait n)
  have hFixedDate (n : ℕ) :
      dist (coordinates 0 (e.flow u (s n))) (coordinates 0 (e.flow u t)) ≤ D * |s n - t| :=
    exact_date_dist_le hFixed hFixedSix htT (hsT n)
  have hSmallMoving : Tendsto (fun n => D * |w n - s n|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using (hDate.sub hsDate).abs.const_mul D
  have hSmallFixed : Tendsto (fun n => D * |s n - t|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero] using
      (hsDate.sub (tendsto_const_nhds (x := t))).abs.const_mul D
  have hSmallCompare : Tendsto
      (fun n => 2 * xNorm 0 (Canonical.restart e (h n) i - u) * E) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using ((hRestart 0).const_mul 2).mul_const E
  have hSmall := (hSmallMoving.add hSmallCompare).add hSmallFixed
  rw [add_zero, add_zero] at hSmall
  have hDist : Tendsto (fun n => dist (coordinates 0 (v n (w n)))
      (coordinates 0 (e.flow u t))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSmall
      (.of_forall fun _ => dist_nonneg) (.of_forall fun n => ?_)
    exact (dist_triangle _ (coordinates 0 (e.flow u (s n))) _).trans
      (add_le_add ((dist_triangle _ (coordinates 0 (v n (s n))) _).trans
        (add_le_add (hMovingDate n) (hCompare n))) (hFixedDate n))
  have hEnd := (hFixed.2 t (abs_le.mp htT)).2.1
  have hMark (n : ℕ) := marked_take (hm n) (i + 1)
  have hExit (n : ℕ) := (mark_bound e hU (hd n) (hMark n)).1
  refine xNorm_tendsto_zero_of_normAmp (fun n m => x_sub (hExit n m) (hEnd m)) ?_ ?_
  · intro m
    obtain ⟨K, _, hK⟩ := marked_follow_xNorm_bound e hU m
    exact ⟨K + xNorm m (e.flow u t), fun n =>
      (xNorm_sub_le_add (hExit n m) (hEnd m)).trans
        (add_le_add (hK _ (hd n) _ (hMark n)) le_rfl)⟩
  · have hSmallAmp := hDist.const_mul (Real.sqrt (Fintype.card Component))
    rw [mul_zero] at hSmallAmp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSmallAmp
      (.of_forall fun _ => by rw [← xNorm_zero_eq_normAmp]; exact xNorm_nonneg _ _)
      (.of_forall fun n => ?_)
    rw [followTakeSucc e (hi n)]
    exact normAmp_sub_le_dist (((hMoving n).2 (w n) (abs_le.mp (hWait n))).2.1 0) (hEnd 0)

end QG.Scalar.Dynamics.Einstein
