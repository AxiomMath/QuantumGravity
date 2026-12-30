import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadFrequencyForce
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyGrowth
import QG.Scalar.Dynamics.Radiation.Profiles.BroadFlat
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadSquareExponents

/-! The physical squared frequency along the same two signed opening arcs. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {W : Windows} {N j₀ : ℕ} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool}
    {L b : ℕ → ℝ} {x y : ℕ → Amp} {f : ℕ → ℝ → Amp} {H A : ℝ}

/-- A fixed multiple of the square threshold already suffices for the near plateau. -/
theorem broad_frequency_small (hL : Tendsto L atTop atTop) (_hH : 0 < H)
    (hSmall : ∀ᶠ n in atTop, normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
      H * (W.stage (L n^5) : ℝ)^(-(23/32):ℝ)) :
    Tendsto (fun n => normAmp (weightAmp (fun k => ‖k‖) (x n))^2 *
      Real.sqrt (1+(W.stage (L n^5):ℝ))) atTop (𝓝 0) := by
  let q (n : ℕ) := (W.stage (L n^5) : ℝ)^(-(23/32):ℝ)
  have hq (n : ℕ) : 0 ≤ q n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := broad_square_stage_small (W := W) (b := fun n => Real.sqrt (q n)) hL
    (.of_forall fun n => (Real.sq_sqrt (hq n)).trans_le (le_mul_of_one_le_left (hq n) one_le_two))
  simp only [Real.sq_sqrt (hq _)] at h
  have hLimit := h.const_mul H
  rw [mul_zero] at hLimit
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hLimit
  filter_upwards [hSmall] with n hn
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)

/-- The radial part is imaginary and drops out. The small annular forcing
therefore controls the square without an infrared count cutoff. -/
theorem broad_frequency_arc (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A*L n) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-1:ℝ) 1,
      normAmp (weightAmp (fun k => ‖k‖) (f n s))^2 ≤
        4 * normAmp (weightAmp (fun k => ‖k‖) (x n))^2 := by
  filter_upwards [h.motion,hj,hL.eventually
    (broad_frequency_force C hw hδ ha hA (by norm_num : (0:ℝ) < 1/2))]
    with n hMove hTop hForce
  obtain ⟨hl,M,T,hRet,hMove⟩ := hMove
  let g (s : ℝ) := openingSpeed C w δ a (j n) M T hl (h.valid n s)
  let u (s : ℝ) := openingForce C w δ a (j n) M T hl (h.valid n s)
  have hg (s : ℝ) := opening_speed_support C w δ a (j n) M T hl (h.valid n s) (h.weighted n s)
  have hu (s : ℝ) (hs : s ∈ Icc (-1:ℝ) 1) :=
    hForce hl hRet hTop (h.valid n s) (h.weighted n s)
      (broad_frequency_valid (h.valid n s) (h.weighted n s 1)).1 (hMove s hs).1
  have hGrow := broad_frequency_growth (zero_lt_one.trans_le hl) (g := g) (u := u)
    (h.valid n) (fun s => h.weighted n s 1) (fun s _ => (hg s).1)
    (fun s _ => (hg s).2.1 1) (fun s hs => (hu s hs).1)
    (fun s hs => (hMove s hs).2 1)
    (fun s _ => opening_speed_diagonal C w δ a (j n) M T hl (h.valid n s))
    (fun s hs => (hu s hs).2)
  intro s hs
  have hS := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hGrow s hs) 2
  rw [h.start, mul_pow] at hS
  norm_num at hS
  exact hS

theorem broad_frequency_propagate (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hSmall : ∀ᶠ n in atTop, normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
      H*(W.stage (L n^5) : ℝ)^(-(23/32):ℝ)) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (-1:ℝ) 1,
      normAmp (weightAmp (fun k => ‖k‖) (f n s))^2 ≤
        (4*H)*(W.stage (L n^5) : ℝ)^(-(23/32):ℝ) := by
  filter_upwards [broad_frequency_arc h hw hδ ha hL hA hj,hSmall] with n hF hn s hs
  rw [mul_assoc]
  exact (hF s hs).trans (mul_le_mul_of_nonneg_left hn (by norm_num))

theorem broad_frequency_flatArc (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hA : 0 < A) (hj : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hx : BroadEntry c L b x) (hH : 0 < H)
    (hSmall : ∀ᶠ n in atTop, normAmp (weightAmp (fun k => ‖k‖) (x n))^2 ≤
      H*(W.stage (L n^5) : ℝ)^(-(23/32):ℝ))
    {t : ℝ} (ht : |t| ≤ 1) :
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 t) →
      BroadFlat c W (L ∘ φ) (fun n => toEnergy c (f (φ n) (s n))) := by
  intro φ hφ s hs
  have hs' (n : ℕ) : s n ∈ Icc (-1:ℝ) 1 :=
    uIcc_subset_Icc (by norm_num : (0:ℝ) ∈ Icc (-1) 1) (abs_le.mp ht) (hs n)
  have hEntry : BroadEntry c (L ∘ φ) (b ∘ φ) (fun n => f (φ n) (s n)) :=
    ⟨h.input hx.input hφ hs',h.intervals hw hL hx.intervals hφ hs'⟩
  apply hEntry.frequencyFlat
  exact broad_frequency_small (hL.comp hφ) (H := 4*H) (by positivity)
    ((hφ.eventually (broad_frequency_propagate h hw hδ ha hL hA hj hSmall)).mono
      fun n hn => hn _ (hs' n))

end QG.Scalar.Dynamics.Radiation
