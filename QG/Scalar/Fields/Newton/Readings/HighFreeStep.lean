import QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadSequence
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadAdditiveStone
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock
import QG.Scalar.Dynamics.Radiation.Counting.SharpBroadAction
import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels

/-! The centered free temporal graph in the displaced laboratory frame. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral Boson.Removal
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private tiny_scaled_graph from QG.Scalar.Dynamics.Einstein.Rotations.TinyRadial
open private softLabel_unscaled softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
open private softConcentration_labels from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentration
open private softConcentration_half_energy from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftConcentrationLinear
open private halfOrder from QG.Scalar.Fields.Probes.Moments.ResponseSquareHalfEnergy
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem high_free_step_graph {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop,
      let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
      let d := L n * xNorm 0 (y n) ^ 2
      ∃ w : completedHilbert.E,
        ScalarModel.Graph (base c).F.energy.operator (U (v n)) (d • U (v n) + U w) ∧
        (base c).F.energy.graphBound m w (K * D n * (R n)^(m+1)) := by
  let S := completedSectors
  let E := (S.fock c.hbar).energy
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  obtain ⟨C, hC, hHalf⟩ := softConcentration_half_energy (c := c) S m
  obtain ⟨M, hM, hWeight⟩ := hy.bounded
  let B := 2 * Real.sqrt c.hbar * (2^(m+2) * M (m+2))
  have hB : 0 ≤ B := by positivity [hM (m+2)]
  refine ⟨4 + 4 * C * B, by positivity, ?_⟩
  filter_upwards [hL.eventually_ge_atTop 1, hy.smooth, hWeight, h.1, h.2 m, h.2 (m+1)]
    with n hl₁ hSmooth hWeight hRange hOrder hTop
  intro U d
  let l := L n
  let f := toAmp c (y n)
  let ω (k : Space3) := c.hbar * ‖k‖
  let g := Complex.I • weightAmp ω f
  let V := S.displacement (l • f)
  let a := (pairAmp f (weightAmp ω f)).re
  let F (t : ℝ) : ℂ := (t / l - l * a : ℝ)
  have hF : Measurable F := by unfold F; fun_prop
  have hω : Measurable ω := by unfold ω; fun_prop
  let A := (sharpAdditiveObservable ω hω).spectral S
  have hl : 0 < l := zero_lt_one.trans_le hl₁
  have hD : 0 ≤ D n := (norm_nonneg _).trans hRange.2.2
  have hR : 0 ≤ R n := zero_le_one.trans hRange.1
  have hUnit : ∀ k, |ω k| ≤ 1 * (c.hbar * ‖k‖) := fun k => by
    rw [one_mul, abs_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg _))]
  have hf : Amplitude f := hSmooth.2
  obtain ⟨hW, hWN⟩ := softLabel_unscaled c hSmooth.1 (m+2)
  obtain ⟨hfω, _, hLabel, hLabelN⟩ := softConcentration_labels c m hf hW
  have hfω₁ : Amplitude (weightAmp ω (weightAmp (labelWeight 1) f)) :=
    (broad_additive_weight hω zero_le_one hUnit hf (show 1+1 ≤ 2 by decide)
      (broad_positive_valid c hSmooth.1 hf 2)).1
  have hLabelBound : normAmp (weightAmp (linearRemovalWeight m) g) ≤ B :=
    hLabelN.trans (mul_le_mul_of_nonneg_left
      (hWN.trans (mul_le_mul_of_nonneg_left (hWeight (m+2)) (by positivity))) (by positivity))
  have hg : Amplitude g := amplitude_smul _ hfω
  obtain ⟨X, hX⟩ := ordinaryStone_exists S hg
  have hExp : (m:ℝ) + halfOrder ≤ ((m+1:ℕ):ℝ) := by
    rw [halfOrder, Nat.cast_succ]
    linarith
  have hTop' : E.graphBound (m+1:ℕ) (v n) (2 * D n * (R n)^(m+1)) := hTop
  obtain ⟨u, hu, huN⟩ := softBall_intermediate E hE hRange.1 (B := 2*D n) (N := m+1)
    (hRange.2.2.trans (by linarith only [hD])) hTop' (by rw [halfOrder]; positivity) hExp
  have huBound : ‖u‖ ≤ 4 * D n * (R n)^(m+1) := calc
    _ ≤ 2 * (2 * D n) * (R n)^((m:ℝ) + halfOrder) := huN
    _ ≤ 2 * (2 * D n) * (R n)^(((m+1:ℕ):ℝ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hRange.1 hExp) (by positivity)
    _ = _ := by rw [Real.rpow_natCast]; ring
  obtain ⟨q, hq, qt, hqt, hqtN⟩ := hHalf m (Nat.cast_nonneg m) le_rfl hg hLabel hX hu
  obtain ⟨p₁, hp₁, hp₁N⟩ := hTop'
  have hOrder' : E.graphBound m (v n) (2 * D n * (R n)^m) := hOrder
  obtain ⟨p₀, hp₀, hp₀N⟩ := hOrder'
  have hNext : ScalarModel.Graph (E.power (1+(m:ℝ))) (v n) p₁ := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (m:ℝ)] using hp₁
  obtain ⟨s, hs, hsM⟩ := (powerAdd hE 1 (Nat.cast_nonneg m) (v n) p₁).mp hNext
  let e : completedHilbert.E := s - v n
  have he : ScalarModel.Graph E.operator (v n) e :=
    (powerOne E _ _).mp (by dsimp only [e]; rwa [sub_add_cancel])
  have heM : ScalarModel.Graph (E.power m) e (p₁-p₀) := graphSub hsM hp₀
  have hRawBound : ‖p₁-p₀‖ ≤ 4 * D n * (R n)^(m+1) := calc
    _ ≤ 2 * D n * (R n)^(m+1) + 2 * D n * (R n)^m :=
      (norm_sub_le _ _).trans (add_le_add hp₁N hp₀N)
    _ ≤ 2 * D n * (R n)^(m+1) + 2 * D n * (R n)^(m+1) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRange.1 (Nat.le_succ m)) (by positivity))
    _ = _ := by ring
  have hDiag (f₀ : ℝ → ℂ) (hf₀ : Measurable f₀) (a₀ b₀ : completedHilbert.E) :
      ScalarModel.Graph (A.mult f₀) a₀ b₀ ↔ ScalarModel.Graph (E.mult f₀) a₀ b₀ := by
    change ScalarModel.Graph (((sharpAdditiveObservable ω hω).spectral S).mult f₀) a₀ b₀ ↔ _
    rw [(sharpAdditiveObservable ω hω).spectral_graph S hf₀ a₀ b₀, S.energy_graph hf₀ a₀ b₀]
    simp only [freeTotal_time, sharpAdditiveObservable, ω]
  have heA : ScalarModel.Graph (Spectrum.operator A) (v n) e := (hDiag freq freqMeas _ _).mpr he
  let w : completedHilbert.E := l⁻¹ • e + q
  have hSet : ScalarModel.Graph (E.mult F) (V (v n)) (V w) :=
    (hDiag F hF _ _).mp
      (broad_additive_action S c hl hω hf hfω hfω hfω₁ hX hs heA hq)
  have hCentre : l * a = d := by
    have hOne := softLabel_size c hSmooth.1 (L := 1) (by norm_num)
    dsimp only at hOne
    rw [one_smul, one_pow, one_mul] at hOne
    have ha : a = normAmp (y n) ^ 2 := add_left_cancel hOne
    change l * a = l * xNorm 0 (y n) ^ 2
    rw [ha, xNorm_zero_eq_normAmp]
  let J (t : ℝ) : ℂ := (t - d : ℝ)
  have hSymbol : (fun t => F (l*t)) = J := by
    funext t
    dsimp only [F, J]
    rw [mul_comm l t, mul_div_cancel_right₀ _ hl.ne', hCentre]
  have hCentered : ScalarModel.Graph (E.mult J) (U (v n)) (U w) := by
    have hScaled := (tiny_scaled_graph (x := base c) S rfl hl hF (V (v n)) (V w)).mpr hSet
    rw [hSymbol] at hScaled
    exact hScaled
  have hFreq : J + (fun _ => (d : ℂ)) = freq := by
    funext t
    change ((t-d:ℝ):ℂ) + (d:ℂ) = (t:ℂ)
    rw [← Complex.ofReal_add, sub_add_cancel]
  have hFull : ScalarModel.Graph E.operator (U (v n)) (d • U (v n) + U w) := by
    have hSum := graphAdd (show Measurable J by unfold J; fun_prop) measurable_const hCentered
      (graphConst E (U (v n)) (d : ℂ))
    rw [hFreq, Complex.coe_smul, add_comm] at hSum
    exact hSum
  have heScaled : ScalarModel.Graph (E.power m) (l⁻¹ • e) (l⁻¹ • (p₁-p₀)) := by
    let scale : ℝ := l⁻¹
    have hScaledMem := (E.power m).graph.smul_mem (scale : ℂ) (graphMem.mp heM)
    simpa only [Complex.coe_smul] using (graphMem.mpr hScaledMem :
      ScalarModel.Graph (E.power m) ((scale : ℂ) • e) ((scale : ℂ) • (p₁-p₀)))
  refine ⟨w, hFull, l⁻¹ • (p₁-p₀) + qt,
    graphMem.mpr ((E.power m).graph.add_mem (graphMem.mp heScaled) (graphMem.mp hqt)), ?_⟩
  have hScaledBound : ‖l⁻¹ • (p₁-p₀)‖ ≤ 4 * D n * (R n)^(m+1) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hl.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl₁)).trans hRawBound
  have hLinearBound : ‖qt‖ ≤ (C*B) * (4 * D n * (R n)^(m+1)) :=
    hqtN.trans (mul_le_mul (mul_le_mul_of_nonneg_left hLabelBound hC.le)
      huBound (norm_nonneg _) (mul_nonneg hC.le hB))
  exact (norm_add_le _ _).trans
    ((add_le_add hScaledBound hLinearBound).trans_eq (by ring))

/-- The free-energy graph at the moving laboratory center has a single
remainder column with the original incident radius and size enlarged by
the stated power of the scale. -/
theorem high_free_step {c : Constants} {L R D : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {y : ℕ → Amp}
    (hL : Tendsto L atTop atTop) (hy : QG.Scalar.Dynamics.Einstein.OrbitLabels c L y)
    (h : BroadInputs (base c) L R D v) :
    ∃ w : ℕ → completedHilbert.E,
      BroadInputs (base c) L R (fun n => L n ^ (45/100 : ℝ) * D n) w ∧
      ∀ᶠ n in atTop,
        let U : Unitary completedHilbert completedHilbert :=
        pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
        let d := L n * xNorm 0 (y n) ^ 2
        ScalarModel.Graph (base c).F.energy.operator (U (v n)) (d • U (v n) + U (w n)) := by
  classical
  let U (n : ℕ) := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n))
  let d (n : ℕ) := L n * xNorm 0 (y n) ^ 2
  let P (n : ℕ) (q : completedHilbert.E) :=
    ScalarModel.Graph (base c).F.energy.operator (U n (v n)) (d n • U n (v n) + U n q)
  let w (n : ℕ) : completedHilbert.E := if hq : ∃ q, P n q then hq.choose else 0
  have hChoose (n : ℕ) {q : completedHilbert.E} (hq : P n q) : P n (w n) := by
    have hExists : ∃ z, P n z := ⟨q, hq⟩
    simpa only [w, dite_eq_left hExists] using hExists.choose_spec
  obtain ⟨_, _, hGraph⟩ := high_free_step_graph hL hy h 0
  have hApplied : ∀ᶠ n in atTop, P n (w n) := hGraph.mono fun n hn =>
    let ⟨_, hq, _⟩ := hn
    hChoose n hq
  -- The energy graph determines the same remainder at every order.
  have hBound (m : ℕ) : ∀ᶠ n in atTop, (base c).F.energy.graphBound m (w n)
      (L n ^ (45/100 : ℝ) * D n * (R n)^m) := by
    obtain ⟨K, hK, hGraph⟩ := high_free_step_graph hL hy h m
    have hPay := hL.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 4/100))
      |>.eventually_ge_atTop K)
    filter_upwards [hGraph, h.1, hPay, hL.eventually_gt_atTop 0] with n hGraph hRange hPay hl
    obtain ⟨q, hq, z, hz, hzN⟩ := hGraph
    have hSame : w n = q := (U n).injective (add_left_cancel (graphUnique (hChoose n hq) hq))
    have hD := (norm_nonneg _).trans hRange.2.2
    have hR := zero_le_one.trans hRange.1
    have hKR : K * R n ≤ L n ^ (45/100 : ℝ) := calc
      _ ≤ L n ^ (4/100 : ℝ) * L n ^ (41/100 : ℝ) :=
        mul_le_mul hPay hRange.2.1 hR (Real.rpow_nonneg hl.le _)
      _ = _ := by rw [← Real.rpow_add hl]; norm_num
    refine ⟨z, hSame.symm ▸ hz, hzN.trans ?_⟩
    calc
      _ = (K * R n) * D n * (R n)^m := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKR hD) (pow_nonneg hR _)
  refine ⟨w, ⟨?_, ?_⟩, hApplied⟩
  · filter_upwards [h.1, hBound 0] with n hRange hZero
    obtain ⟨z, hz, hzN⟩ := hZero
    have hEq : w n = z :=
      (powerZero (base c).F.energy (w n) z).mp (by simpa only [Nat.cast_zero] using hz)
    rw [← hEq, pow_zero, mul_one] at hzN
    exact ⟨hRange.1, hRange.2.1, hzN⟩
  · intro m
    filter_upwards [hBound m] with n hBound
    obtain ⟨z, hz, hzN⟩ := hBound
    have hNonneg : 0 ≤ L n ^ (45/100 : ℝ) * D n * (R n)^m :=
      (norm_nonneg _).trans hzN
    refine ⟨z, hz, hzN.trans ?_⟩
    linarith only [hNonneg]

end QG.Scalar.Fields
