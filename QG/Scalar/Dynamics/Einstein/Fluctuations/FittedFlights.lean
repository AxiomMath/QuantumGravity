import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedHistory
import QG.Scalar.Fields.Peierls.WaitRankCutoff
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! From local signed comparisons to every field reading in a good family. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel Boson Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private WaitRankCutoff.common_length from QG.Scalar.Fields.Peierls.WaitRankCutoff

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

/-- Single-step accuracy and moving-frame bounds. The path and its
classical centres are chosen before the probe. Each step compares its
own entry with the kicked preceding fitted endpoint. -/
def FittedFlights (w : Field x) (e : Canonical.Background x) (U : Set History) : Prop :=
  ∃ σ < (1 / 2 : ℝ), ∀ η > (0 : ℝ), ∃ (b : ℕ) (V K M : ℝ), 0 ≤ V ∧ 0 ≤ K ∧
    ∀ᶠ L in atTop, ∀ d ∈ U,
      ∃ (u : ℕ → x.H.E) (p : ℕ → ℝ → x.H.E), u 0 = x.o ∧
        SignedSteps w L d u p (K / L ^ max (markedPrefixDegree d.length 2) b) ∧
        ∀ i < d.length, ∀ t ∈ uIcc 0 (waitTime d i),
          ∃ (v z : x.H.E) (y : Amp) (q : ℂ),
            let T := x.J.trans (w.W (L • dilate L (toAmp c y)))
            p i t = q • T v ∧ ‖q‖ = 1 ∧ Amplitude (toAmp c y) ∧
            Graph (x.F.energy.power 1) v z ∧ ‖z‖ ≤ M * L^σ ∧
            x.F.energy.graphBound 2 (x.J.symm (p i t)) (V * L ^ b) ∧
            Amplitude y ∧ normAmp (y - Canonical.segment e d i t) ≤ η

/-- The infrared term in the zeroth probe weight controls the functional
on the entire reached family, including its zero-frequency tail. -/
theorem probePairing (e : Canonical.Background x) {U : Set History}
    (hU : Canonical.GoodFamily e U) {f : Amp} (hf : Probe c f) :
    ∃ C ≥ (0 : ℝ), ∀ d ∈ U, ∀ i < d.length, ∀ t ∈ uIcc 0 (waitTime d i),
      let z := Canonical.segment e d i t
      |ell c f z| ≤ C ∧ ∀ y, Amplitude y →
        |ell c f y - ell c f z| ≤ 2 * normAmp (toAmp c f) * normAmp (y - z) := by
  have hA : Amplitude (toAmp c f) := by
    have he : toAmp c f = probeWeight c 0 f - f := by
      funext k
      simp only [probeWeight, toAmp, weightedAmp, Pi.sub_apply, pow_zero, one_mul,
        add_smul, one_smul, add_sub_cancel_left]
    exact he.symm ▸ amplitude_sub (hf.2 0) hf.1
  have hb := zero_le_one.trans e.positive.2.2.2.1
  have hs := e.positive.2.1.le
  have hn : 0 ≤ normAmp (toAmp c f) := Real.sqrt_nonneg _
  refine ⟨2 * (e.bound * e.small * normAmp (toAmp c f)), by positivity, ?_⟩
  intro d hd i hi t ht z
  obtain ⟨hsm, hz⟩ := WaitRankCutoff.reachedStates_bound hU
    (y := z) ⟨d, hd, i, hi, t, ht, rfl⟩
  obtain ⟨hAz, hNz⟩ := amplitude_norm_of_X (hsm 2)
  have hZ := hNz.trans ((lower_X (by decide : 2 ≤ 6) (hsm 6)).2.trans hz)
  constructor
  · rw [ell, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      ((pair_bound hAz hA).trans (mul_le_mul_of_nonneg_right hZ hn))) (by norm_num)
  · intro y hy
    rw [ell, ell, ← mul_sub, ← Complex.sub_im, ← pair_sub_left hy hAz hA,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc, mul_comm (normAmp (toAmp c f))]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      (pair_bound (amplitude_sub hy hAz) hA)) (by norm_num)

/-- Local flight comparisons imply a uniform RMS estimate at every
marked date. The total loss in the opening error is at most the common
history length. -/
theorem FittedFlights.rms (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    (orders : QG.Scalar.Integration.RegisteredCutOrders x) (hJ : x.J S.vac = S.vac)
    {U : Set History} (hU : Canonical.GoodFamily e U)
    (fit : FittedFlights w e U) {f : Amp} (hf : Probe c f) :
    ∀ ε > (0 : ℝ), ∀ᶠ L in atTop, ∀ d ∈ U, MarkedFieldRms w e L ε d f := by
  obtain ⟨n, hn⟩ := WaitRankCutoff.common_length hU
  obtain ⟨σ, hσ, hfit⟩ := fit
  apply marked_field_rms_of_physical_fitted_waits w e A S B hx hF orders hJ hf hU
    (fun d hd => (hn d hd).le) hσ
  intro η hη
  let N := 2 * normAmp (toAmp c f)
  have hN : 0 ≤ N := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  let τ := η / (N + 1)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτη : N * τ < η := by
    have h := (div_mul_cancel₀ η (show N + 1 ≠ 0 by positivity))
    change τ * (N + 1) = η at h
    nlinarith
  obtain ⟨b, V, K, M, hV, hK, hfit⟩ := hfit τ hτ
  obtain ⟨C, hC, hpair⟩ := probePairing e hU hf
  let K' := (n : ℝ) * K
  have hK' : 0 ≤ K' := by unfold K'; positivity
  have hsmall : Tendsto (fun L : ℝ => ((C + η) * K') / L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨b, V, K', M, hV, hK', ?_⟩
  filter_upwards [hfit, eventually_ge_atTop (1 : ℝ), hsmall.eventually_lt_const hη]
    with L hfit hL hprice d hd i hi t ht
  obtain ⟨u, p, ho, hpath, hend⟩ := hfit d hd
  obtain ⟨p', k, R, hres, hδ⟩ := signedHistoryDefect hpath hi ht
  rw [ho, hn d hd] at hδ
  obtain ⟨v, z, y, q, hp, hq, hy, hz, hM, hgraph, hAy, hclose⟩ := hend i hi t ht
  rw [hF] at hz hgraph
  have hi' : i + 1 ≤ n := (hn d hd) ▸ hi
  let j := max (markedPrefixDegree n 2) b
  have hrate : ‖run w L (atDate d i 0) x.o - p i 0‖ + |t| * R ≤ K' / L ^ j := by
    refine hδ.trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') hK) (by positivity)
  obtain ⟨hell, hdiff⟩ := hpair d hd i hi t ht
  have hscalar := (hdiff y hAy).trans_lt
    ((mul_le_mul_of_nonneg_left hclose hN).trans_lt hτη)
  refine ⟨p i, p', k, v, z, y, q, R, hres, hp, hq, hy, hz, hM, hgraph, hrate, ?_, hscalar⟩
  have hyC : |ell c f y| ≤ C + η := by
    have hh := abs_sub_abs_le_abs_sub (ell c f y) (ell c f (Canonical.segment e d i t))
    linarith only [hh, hell, hscalar]
  have hj : 1 ≤ j := by
    unfold j
    refine le_max_of_le_left ?_
    cases n with
    | zero => omega
    | succ n => simp only [markedPrefixDegree]; omega
  refine (mul_le_mul_of_nonneg_left hrate (abs_nonneg _)).trans_lt ?_
  rw [← mul_div_assoc]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hyC hK')
    (by positivity : 0 ≤ L ^ j)).trans_lt ?_
  exact (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hL)
    (le_self_pow₀ hL (by omega : j ≠ 0))).trans_lt hprice

end QG.Scalar.Dynamics.Einstein
