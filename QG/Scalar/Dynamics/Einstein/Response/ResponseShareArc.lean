import QG.Scalar.Dynamics.Radiation.Shares.BroadShareArc
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareLinear
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareVelocity
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadShareRemainder
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareFirst
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate

/-! The second-order contribution of each rotating colour at a shrinking entrance. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open private middle_norm_of_ae from QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedPrice
open private weighted_amp_add normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a A : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {f : ℕ → ℝ → Amp} {u : Amp} {v : ℕ → Amp}

/-- Integrate the profiled velocity and freeze the weighted linear label, with
the same error for positive and negative dates. -/
private theorem response_share_jet_estimate (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hA : 0 < A) (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hx : ResponseShareJet c W δ a L b x u v) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (-1:ℝ) 1,
      normAmp (weightAmp (labelWeight m)
        (f n t - x n - (b n)^2 • (t • (broadShare W δ a (L n) (b n) •
          broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u)))) ≤ ε * (b n)^2 := by
  let G := broadShareCost W δ a L b
  have hConstant : MiddleInput (fun _ => 1) (fun _ => u) := by
    refine ⟨fun _ => hx.linear.1, fun _ => hx.linear.2, ?_⟩
    intro m
    exact ⟨normAmp (weightAmp (labelWeight m) u), Real.sqrt_nonneg _,
      .of_forall fun _ => by rw [mul_one]⟩
  have hu : MiddleInput (fun n => |b n|) (fun n => b n • u) := by
    simpa only [mul_one] using broad_input_smul hConstant b
  obtain ⟨B,hB,hIn⟩ := hx.entry.input.size m
  obtain ⟨P,hP,hSize⟩ := hu.size m
  obtain ⟨D,hD,hDrift⟩ := broad_share_first h hw hW hδ ha hs hA hTop hm hx.entry
  obtain ⟨E,hE,hFirst⟩ := hx.first.size 2
  have hRate : Tendsto (fun n => ((2*B+P)*(D+E))*((G n)^2 * |b n|)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (broad_share_rate (W := W) hδ ha hs).const_mul ((2*B+P)*(D+E))
  filter_upwards [broad_share_arc h hw hW hδ ha hs hA hTop hm hx.entry m (half_pos hε),
    hs.1.eventually (broad_share_remainder C hw hW m), h.growth m, hIn, hSize, hDrift,
    hFirst, hRate.eventually_le_const (half_pos hε)]
    with n ⟨hl,hMotion⟩ hRemainder hGrowth hIn hSize hDrift hFirst hRate
  let I := broadJetIndices w.d z (L n)
  let p := b n • u
  let k := broadShare W δ a (L n) (b n)
  let S := (broadShareStage W (L n))^(1/128:ℝ)
  let R := (2*B+P)*|b n|
  let e := (D+E)*(G n * (b n)^2)
  have hI (i : ℕ) (hi : i ∈ I) := ((broad_jet_indices w.d z hl i).mp hi).2
  have hG : 0 ≤ G n := zero_le_one.trans (broad_share_cost W δ a L b n)
  have hk : 0 ≤ k := (broad_share_unit W δ a (L n) (b n)).1
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hp : Amplitude p := hu.valid n
  have hSum (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      normAmp (weightAmp (labelWeight m) (f n t + p)) ≤ R := by
    rw [weighted_amp_add]
    apply (normAmp_add_bound (h.weighted n t m) (hu.weighted n m)).trans
    calc
      _ ≤ 2*(B*|b n|) + P*|b n| := add_le_add
        ((hGrowth t ht).trans (mul_le_mul_of_nonneg_left hIn (by norm_num))) hSize
      _ = R := by dsimp only [R]; ring
  have hDiff (t) (ht : t ∈ Icc (-1:ℝ) 1) :
      normAmp (weightAmp (labelWeight 2) (f n t - p)) ≤ e := by
    have hSplit : f n t - p = (f n t - f n 0) + (x n - p) := by rw [h.start n]; abel
    have hValid : Amplitude (weightAmp (labelWeight 2) (f n t - f n 0)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (h.weighted n t 2) (h.weighted n 0 2)
    rw [hSplit,weighted_amp_add]
    apply (normAmp_add_bound hValid (hx.first.weighted n 2)).trans
    dsimp only [e]
    rw [add_mul]
    exact add_le_add (hDrift t ht) hFirst
  have hFrozen := hRemainder hl I hI hR he
    (mul_nonneg (half_pos hε).le (sq_nonneg (b n))) hk
    (f n) (h.valid n) (h.weighted n) hp (hu.weighted n)
    (fun t ht => ⟨hSum t ht,hDiff t ht,hMotion t ht⟩)
  intro t ht
  have hLine := ((broad_middle_smul C w I hl hx.linear.1 (b n)).const_smul k).const_smul (t/L n)
  have hScale : (t/L n) • (k • ((b n)^2 • middleSpeed C w I hl hx.linear.1)) =
      (b n)^2 • (t • (k • broadJetVelocity C w I (L n) u)) := by
    rw [broad_jet_velocity_eq C w I hl hx.linear.1]
    simp only [smul_smul,div_eq_mul_inv]
    congr 1
    ring
  rw [hScale] at hLine
  have hEq := (show f n t - f n 0 =ᵐ[volume] f n t - x n by rw [h.start n]).sub hLine
  rw [← middle_norm_of_ae m hEq]
  apply (hFrozen t ht).trans
  have hPrice : k*S ≤ G n := le_add_of_nonneg_left zero_le_one
  calc
    _ ≤ ε/2*(b n)^2 + G n*R*e :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice hR) he)
    _ = ε/2*(b n)^2 + ((2*B+P)*(D+E)*((G n)^2 * |b n|))*(b n)^2 := by
      dsimp only [R,e]
      ring
    _ ≤ ε/2*(b n)^2 + ε/2*(b n)^2 :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hRate (sq_nonneg _))
    _ = _ := by rw [← add_mul,add_halves]

theorem ResponseShareJet.arc (hx : ResponseShareJet c W δ a L b x u v)
    (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hW : TrialOnsets W) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hA : 0 < A) (hTop : ∀ᶠ n in atTop, r (j n) ≤ A*L n)
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    {t : ℝ} (ht : |t| ≤ 1) :
    ResponseShareJet c W δ a L b (fun n => f n t) u
      (fun n => v n + t • (broadShare W δ a (L n) (b n) •
        broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u)) := by
  let q (n : ℕ) := broadShare W δ a (L n) (b n) •
    broadJetVelocity C w (broadJetIndices w.d z (L n)) (L n) u
  have hq : MiddleInput (broadShareCost W δ a L b) q :=
    response_share_velocity C hw hW δ a hs.1 z hx.linear
  have hStep : MiddleInput (broadShareCost W δ a L b) (fun n => t • q n) := by
    refine broad_input_mono (broad_input_smul hq (fun _ => t)) (.of_forall fun n => ?_)
    exact mul_le_of_le_one_left (zero_le_one.trans (broad_share_cost W δ a L b n)) ht
  have hScaled := broad_input_smul hStep (fun n => (b n)^2)
  refine hx.increment (hx.entry.arc hw hs.1 h ht) hStep ⟨fun n =>
    amplitude_sub (amplitude_sub (h.valid n t) (hx.entry.input.valid n)) (hScaled.valid n),?_,?_⟩
  · intro n m
    rw [weightAmp_sub,weightAmp_sub]
    exact amplitude_sub (amplitude_sub (h.weighted n t m) (hx.entry.input.weighted n m))
      (hScaled.weighted n m)
  · intro m ε hε
    exact (response_share_jet_estimate h hw hW hδ ha hs hA hTop hm hx m hε).mono fun _ hjet =>
      hjet t (abs_le.mp ht)

end QG.Scalar.Fields
