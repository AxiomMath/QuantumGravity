import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleTransport
import QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct

/-! Propagate the paired scaled column through every fitted prefix of the signed history. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein
open private cutImpulse from QG.Scalar.Dynamics.Einstein.Fluctuations.SignedProduct
open private responseKickAmplitude_smul from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}

private theorem response_clock_take_succ (w : Field x) (W : ℝ → Unitary x.H x.H)
    (L b : ℝ) (d : History) {i : ℕ} (hi : i < d.length) (v : x.H.E) :
    let h := scaled b d
    responseClockFrame w W L b (d.take (i + 1)) v =
      W (L * waitTime h i) (w.W (L • dilate L (amplitude c.hbar (h[i]?.getD (0, 0)).1))
        (responseClockFrame w W L b (d.take i) v)) := by
  dsimp only
  rw [List.take_succ_eq_append_getElem hi, responseClockFrame_append]
  simp only [waitTime, scaled, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]
  rw [show L • dilate L (amplitude c.hbar (b • d[i].1)) = b • (L • dilate L (amplitude c.hbar d[i].1))
    from responseKickAmplitude_smul c L b d[i].1]

/-- The common entry and the paired waits transport both scaled graphs through every
fitted prefix. Each physical kick contributes the same unit-modulus phase to both clocks. -/
theorem response_scale_prefix (w : Field x) (W : ℝ → Unitary x.H x.H)
    (s : ResponseScale) (b : ℕ → ℝ) (d : History) (Y : ℕ → History → Amp)
    (hx : x.θ.boundary = A.boundary S B)
    (hEntry :
      let U := fun n => (x.F.scaling (s.L n)).trans (cutEntry x (s.L n)).symm
      ScaleTransport x.F.energy s U U)
    (hZero : ∀ n, Y n [] = 0)
    (hy : ∀ i ≤ d.length, ∀ᶠ n in atTop, Amplitude (toAmp c (Y n (d.take i))))
    (hStep : ∀ i < d.length,
      ScaleTransport x.F.energy s
        (fun n =>
          let h := scaled (b n) d
          responseCutStep w x.wait (s.L n) (waitTime h i)
            (Y n (d.take i) + energyData c (h[i]?.getD (0, 0)).1) (Y n (d.take (i + 1))))
        (fun n =>
          let h := scaled (b n) d
          responseCutStep w W (s.L n) (waitTime h i)
            (Y n (d.take i) + energyData c (h[i]?.getD (0, 0)).1) (Y n (d.take (i + 1))))) :
    ∀ i ≤ d.length,
      ScaleTransport x.F.energy s
        (fun n => responseCutPrefix w x.wait (s.L n) (b n) (d.take i) (Y n (d.take i)))
        (fun n => responseCutPrefix w W (s.L n) (b n) (d.take i) (Y n (d.take i))) := by
  let P (σ : ℝ → Unitary x.H x.H) (i n : ℕ) :=
    responseCutPrefix w σ (s.L n) (b n) (d.take i) (Y n (d.take i))
  change ∀ i ≤ d.length, ScaleTransport x.F.energy s (P x.wait i) (P W i)
  intro i hi
  induction i with
  | zero =>
    have h0 (σ : ℝ → Unitary x.H x.H) (n : ℕ) :
        (x.F.scaling (s.L n)).trans (cutEntry x (s.L n)).symm = P σ 0 n := by
      simp only [P, List.take_zero, hZero, responseCutPrefix, responseClockFrame, scaled,
        List.map_nil, List.foldl_nil, cutFrame_zero w A S B hx]
      rfl
    exact hEntry.congr (.of_forall (h0 x.wait)) (.of_forall (h0 W))
  | succ i ih =>
    have hi' : i < d.length := hi
    let h (n : ℕ) := scaled (b n) d
    let z (n : ℕ) := ((h n)[i]?.getD (0, 0)).1
    let K (n : ℕ) := cutImpulse w (s.L n) (Y n (d.take i)) (z n)
    let D (σ : ℝ → Unitary x.H x.H) (n : ℕ) :=
      responseCutStep w σ (s.L n) (waitTime (h n) i)
        (Y n (d.take i) + energyData c (z n)) (Y n (d.take (i + 1)))
    have hK : ScaleTransport x.F.energy s K K := by
      apply ScaleTransport.phase
      filter_upwards [s.large.eventually_gt_atTop (0 : ℝ), hy i hi'.le] with n hL hY
      obtain ⟨ω, hω, hKick⟩ := cutFrame_kick w A S B hx hL hY (z n)
      refine ⟨ω, hω, fun v => ?_⟩
      simp only [K, cutImpulse, LinearIsometryEquiv.trans_apply, hKick, map_smul,
        LinearIsometryEquiv.symm_apply_apply]
    have hNext (σ : ℝ → Unitary x.H x.H) (n : ℕ) :
        ((P σ i n).trans (K n)).trans (D σ n) = P σ (i + 1) n := by
      ext v
      simp only [P, K, D, responseCutPrefix, cutImpulse, responseCutStep,
        LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
        response_clock_take_succ w σ (s.L n) (b n) d hi', z, h]
    have hD : ScaleTransport x.F.energy s (D x.wait) (D W) := hStep i hi'
    exact (((ih hi'.le).trans hK).trans hD).congr
      (.of_forall (hNext x.wait)) (.of_forall (hNext W))

end QG.Scalar.Fields
