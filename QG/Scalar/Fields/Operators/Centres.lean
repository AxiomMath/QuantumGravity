import QG.Scalar.Fields.Operators.Contraction
import QG.Scalar.Fields.Operators.Frequency
import QG.Scalar.Fields.Operators.TwistMean
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Operators.Restart
import QG.Canonical.BlackHoles.Centres

/-! Weak centres for the actual cut-displaced vacuum. The bound is fixed
before the realization, threshold, histories or scale are chosen. -/

noncomputable section
open Filter
open scoped InnerProductSpace
namespace QG.Scalar.Fields
open ScalarModel Boson

variable {c : Constants} {H : Hilbert} (a : Shear c)

private def represent {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm F

private theorem represent_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E →L[ℝ] ℝ) (v : E) : ⟪represent F, v⟫_ℝ = F v :=
  InnerProductSpace.toDual_symm_apply

def correction (u : Amp) : realFrameSpace :=
  represent ((3 / c.hbar) • a.A (shift u) (shift u))

private theorem correction_inner (u : Amp) (v : realFrameSpace) :
    ⟪correction a u, v⟫_ℝ = (3 / c.hbar) * a.A (shift u) (shift u) v :=
  represent_inner (E := ↥realFrameSpace) ((3 / c.hbar) • a.A (shift u) (shift u)) v

def centre (u : Amp) : Amp := u + configuration (correction a u)

theorem centre_valid {u : Amp} (hu : Amplitude u) : Amplitude (centre a u) :=
  amplitude_add hu (config_valid _)

set_option maxHeartbeats 500000 in
theorem centre_pair {u f : Amp} (hu : Amplitude u) (hf : Amplitude f) :
    2 * (pairAmp (centre a u) f).im =
      2 * (pairAmp u f).im + (3 / c.hbar) * a.A (shift u) (shift u) (shift f) := by
  rw [centre, pair_add_left hu (config_valid _) hf, Complex.add_im, mul_add,
    ← shift_inner _ hf, correction_inner]

theorem centre_mean (S : Sectors H) (b : WhiteBasis) {u f : Amp}
    (hu : Amplitude u) (hf : Amplitude f) {A : Spectrum H}
    (hA : Stone A (fun t => S.displacement (t • f))) :
    a.W S b u S.vac ∈ A.operator.domain ∧
      rawMean A (a.W S b u S.vac) = 2 * (pairAmp (centre a u) f).im := by
  rw [centre_pair a hu hf]
  exact cut_displaced_mean a S b hf hu hA

/-- One physical frequency bound on a ball, including the shear. -/
theorem weakBound (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {y : Amp}, X 6 y → Amplitude (toAmp c y) →
      xNorm 6 y ≤ r → ∀ {L : ℝ}, 0 < L →
        let z := centre a (L • dilate L (toAmp c y))
        Amplitude (weightedAmp z (ScalarModel.BH.frequency c)) ∧
        normAmp (weightedAmp z (ScalarModel.BH.frequency c)) ^ 2 ≤ B := by
  obtain ⟨D, hD, hd⟩ := shear_frequency_bound a
  have hc := c.quantum
  have hl : 0 ≤ c.length := Real.sqrt_nonneg _
  let v := c.length / Real.sqrt c.hbar
  let b := 3 / c.hbar * (D * r ^ 2)
  refine ⟨(v * r + c.length * b) ^ 2, sq_nonneg _, ?_⟩
  intro y hy hin hs L hL z
  let u := L • dilate L (toAmp c y)
  have hb : 0 ≤ b := by unfold b; positivity
  have ht (n : ℕ) (w : realFrameSpace) :
      |⟪correction a u, clipFrame n w⟫_ℝ| ≤ b * ‖w‖ := by
    rw [correction_inner, abs_mul,
      abs_of_pos (by positivity : 0 < 3 / c.hbar)]
    have hs' := pow_le_pow_left₀ (show 0 ≤ xNorm 6 y from Real.sqrt_nonneg _) hs 2
    dsimp only [b]
    rw [mul_assoc (3 / c.hbar)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (hd hy hin hL n w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs' hD) (norm_nonneg _))
  obtain ⟨ha, hv⟩ := scaled_frequency c hy hL
  obtain ⟨hw, hc'⟩ := frequency_of_dual c (correction a u) hb ht
  have he : weightedAmp z (ScalarModel.BH.frequency c) =
      weightedAmp u (ScalarModel.BH.frequency c) +
        weightedAmp (configuration (correction a u)) (ScalarModel.BH.frequency c) := by
    funext k
    exact smul_add _ _ _
  rw [he]
  have hsum := amplitude_add ha hw
  refine ⟨hsum, pow_le_pow_left₀ (show 0 ≤ normAmp _ from Real.sqrt_nonneg _) ?_ 2⟩
  rw [← ampLp_norm hsum, ampLp_add ha hw]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [ampLp_norm ha]
    exact hv.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  · rwa [ampLp_norm hw]

variable {C : Chart c} (e : Canonical.Evolution C)

/-- Both faces of each signed wait are covered at every positive scale.
The same threshold works for every installation with the indicated chart. -/
theorem marked_centres :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {D : Set History}, Canonical.GoodFamily e D →
      ∀ {d k : History}, d ∈ D → Mark d k → ∀ {L : ℝ}, 0 < L →
        let u := L • dilate L (toAmp c (Canonical.follow e k))
        Amplitude u ∧ Amplitude (weightedAmp (centre a u) (ScalarModel.BH.frequency c)) ∧
          normAmp (weightedAmp (centre a u) (ScalarModel.BH.frequency c)) ^ 2 ≤ B := by
  obtain ⟨B, hB, h⟩ := weakBound a (e.bound * e.small)
  refine ⟨B, hB, ?_⟩
  intro D hD d k hd hk L hL
  obtain ⟨hy, hs⟩ := mark_bound e hD hd hk
  have hin := mark_toAmp e hD hd hk
  exact ⟨line_valid (dilate_valid hL hin) L, h (hy 6) hin hs hL⟩

/-- The squared margin is available before the field identification is chosen. -/
theorem threshold_bound (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ J : ℝ, 2 * B + 2 < J →
      ∀ (x : Realized c) (S : Sectors x.H) (b : WhiteBasis),
        x.θ.boundary = a.boundary S b → x.J S.vac = S.vac →
        ∀ (w : Field x) (e : Canonical.Background x), e.bound * e.small ≤ r →
          Canonical.BH.protectedCentres w e J := by
  obtain ⟨B, hB, hb⟩ := weakBound a r
  refine ⟨B, hB, ?_⟩
  intro J hJ x S b hx hv w e he
  have ho : x.o = S.vac := by
    have h := x.Q.vacuum
    change x.o = x.θ.boundary.fock.o at h
    rw [hx] at h
    exact h
  refine ⟨(J - 2) / 2 - B, by linarith, ?_⟩
  intro D hD
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  intro d hd k hk u v
  obtain ⟨hy, hs⟩ := mark_bound e hD hd hk
  have hin := mark_toAmp e hD hd hk
  have hu : Amplitude u := line_valid (dilate_valid hL hin) L
  have hcut : v = a.W S b u S.vac := by
    change x.J.symm (w.W u x.o) = _
    rw [ho, ← hv, field_action x a S b hx w hu, x.J.symm_apply_apply, hv]
  obtain ⟨hw, hn⟩ := hb (hy 6) hin (hs.trans he) hL
  refine ⟨centre a u, centre_valid a hu, ?_, hw, ?_⟩
  · intro f hf
    rw [hcut]
    exact centre_mean a S b hu hf.1 (field_ordinary x a S b hx w hf.1)
  · rwa [sub_sub_cancel]

/-- A bound for the barrier calculation depending only on the constants and the common X₆
radius. -/
def centreBound (c : Constants) (r : ℝ) : ℝ :=
  (threshold_bound (lateShear c) r).choose

theorem centreBound_nonneg (c : Constants) (r : ℝ) : 0 ≤ centreBound c r :=
  (threshold_bound (lateShear c) r).choose_spec.1

theorem centreBound_spec {r J : ℝ} (hJ : 2 * centreBound c r + 2 < J)
    (x : Realized c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = (lateShear c).boundary S b) (hv : x.J S.vac = S.vac)
    (w : Field x) (e : Canonical.Background x) (he : e.bound * e.small ≤ r) :
    Canonical.BH.protectedCentres w e J :=
  (threshold_bound (lateShear c) r).choose_spec.2 J hJ x S b hx hv w e he

end QG.Scalar.Fields
