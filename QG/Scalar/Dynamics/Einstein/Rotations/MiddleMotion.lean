import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArc
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleFlow
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleWeightedMotion

/-! The shrinking order-two Picard ball controls the equation at
every order, uniformly on the entire signed interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

/-- One sequence of classical arcs works simultaneously at all the
fixed orders, including the infrared part of the amplitude. -/
theorem middle_motion (C : WickVertexCubeFamily N) {w : SplittingWindows N c}
    (hw : Scheduled W j₀ w) (I : ℕ → Finset ℕ) {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hb : ∀ n, 0 < b n)
    (hr : ∀ n, b n ≤ openingRadius W 1 (L n)) (hx : MiddleInput b x) :
    ∃ f, MiddleArc C w I L b x f := by
  classical
  obtain ⟨B,hB,hX⟩ := hx.size 2
  let D := 1+B
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    ((hL.eventually_ge_atTop 1).and ((hL.eventually (middle_flow C hw hD)).and hX))
  have chooseArc (n : ℕ) : ∃ (f : ℝ → Amp) (hf : ∀ t, Amplitude (f t)), f 0 = x n ∧
      (∀ t m, Amplitude (weightAmp (labelWeight m) (f t))) ∧
      (n₀ ≤ n → ∀ h : 1 ≤ L n, ∀ t ∈ Icc (-1:ℝ) 1,
        normAmp (weightAmp (labelWeight 2) (f t)) ≤ 2*D*b n ∧
        ∀ m, HasDerivAt (fun u => ampLp (weightAmp (labelWeight m) (L n • f u)))
          (ampLp (weightAmp (labelWeight m) (middleSpeed C w (I n) h (hf t)))) t) := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨hl,flow,small⟩ := hn₀ n hn
      have hN : normAmp (weightAmp (labelWeight 2) (x n)) ≤ D*b n :=
        small.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hb n).le)
      obtain ⟨f,hf,hStart,hW,path⟩ := flow (I n) hl (hb n) (hr n) (hx.valid n) (hx.weighted n) hN
      exact ⟨f,hf,hStart,hW,fun _ _ => path⟩
    exact ⟨fun _ => x n,fun _ => hx.valid n,rfl,fun _ => hx.weighted n,fun h => (hn h).elim⟩
  choose f hf start weighted path using chooseArc
  refine ⟨f,hx,start,hf,weighted,?_,?_⟩
  · filter_upwards [eventually_ge_atTop n₀] with n hn
    have hl := (hn₀ n hn).1
    exact ⟨hl,fun t ht => (path n hn hl t ht).2⟩
  intro m δ hδ
  obtain ⟨M,hM,hIn⟩ := hx.size m
  let ε := min (1/2) (δ/(2*(1+M)))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hSmall : 2*ε*M ≤ δ := calc
    _ ≤ 2 * (δ/(2*(1+M))) * (1+M) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
        (le_add_of_nonneg_left zero_le_one) hM (by positivity)
    _ = δ := by field_simp
  filter_upwards [eventually_ge_atTop n₀,hIn,
    hL.eventually (middle_speed_small C hw m (mul_pos two_pos hD) hε)] with n hn hMₙ speed
  have hl := (hn₀ n hn).1
  have move := middle_weighted_motion m (zero_lt_one.trans_le hl) hε.le (min_le_left ..) (f n)
    (fun t => weighted n t m) (fun t ht => by
      obtain ⟨hBound,hd⟩ := path n hn hl t ht
      exact ⟨_,(middle_support C w (I n) hl (hf n t)).2.1 m,hd m,
        speed (I n) hl (hr n) (hf n t) (weighted n t m) (weighted n t 2) hBound⟩)
  intro t ht
  have hStep := (move t ht).1
  rw [start n] at hStep
  exact hStep.trans ((mul_le_mul_of_nonneg_left hMₙ (by positivity : 0 ≤ 2*ε)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hSmall (hb n).le))

end QG.Scalar.Dynamics.Einstein
