import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCharacteristic
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutDisplacement
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

/-! The signed transport comparison on the actual returned displacement column. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Witness Boson QG.Scalar.Dynamics.Einstein
open _root_.QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)
open private coherent_displacement_change from QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCharacteristic
open private proveProbe_annular from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

theorem flight_displacement_window {H : Hilbert} (S : Sectors H) (v : H.E)
    {a b : ℕ → Amp} (ha : ∀ n, Amplitude (a n)) (hb : ∀ n, Amplitude (b n))
    {C : ℝ} (hB : ∀ n, normAmp (b n) ≤ C)
    (h : Tendsto (fun n => normAmp (a n - b n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖S.displacement (a n) v - S.displacement (b n) v‖) atTop (𝓝 0) := by
  simpa only [S.displacement_zero] using coherent_displacement_change S v
    (u := fun _ => 0) (Cu := 0) ha hb (fun _ => zero_amplitude) hB (fun _ => normAmp_zero.le) h

/-- On bounded reference labels the displacement estimate at a fixed vector has a uniform
radius. A sequence of violating pairs would contradict the moving displacement limit. -/
private theorem flight_displacement_radius {H : Hilbert} (S : Sectors H) (v : H.E) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ a b : Amp, Amplitude a → Amplitude b → normAmp b ≤ C →
      normAmp (a - b) < δ → ‖S.displacement a v - S.displacement b v‖ < ε := by
  by_contra h
  have violation (δ : ℝ) (hδ : 0 < δ) : ∃ a b : Amp, Amplitude a ∧ Amplitude b ∧
      normAmp b ≤ C ∧ normAmp (a - b) < δ ∧ ε ≤ ‖S.displacement a v - S.displacement b v‖ := by
    by_contra hδ'
    apply h
    refine ⟨δ, hδ, fun a b ha hb hB hNear => lt_of_not_ge fun hFar => ?_⟩
    exact hδ' ⟨a, b, ha, hb, hB, hNear, hFar⟩
  let radius (n : ℕ) := ((n : ℝ) + 1)⁻¹
  choose a b hab using fun n => violation (radius n) (by dsimp [radius]; positivity)
  have hRadius : Tendsto radius atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hNear : Tendsto (fun n => normAmp (a n - b n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => (hab n).2.2.2.1.le) hRadius
  have hMove := flight_displacement_window S v (fun n => (hab n).1) (fun n => (hab n).2.1)
    (fun n => (hab n).2.2.1) hNear
  obtain ⟨n, hn⟩ := (hMove.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hab n).2.2.2.2) hn

theorem flight_returned_column {c : Constants} {x : Realized c} (S : Sectors x.H)
    {L : ℕ → ℝ} {U V : ℕ → Unitary x.H x.H}
    (hUV : JointTransport (S.jointEnergy c.hbar 1) L U V)
    {R T : ℕ → Tangent}
    (hImp : ∀ n f, Amplitude f → ∀ v, S.displacement f (V n v) =
      V n (S.displacement ((R n).inverse f) v))
    {K : ℝ} (hK : 1 ≤ K)
    (hBound : ∀ n f, Amplitude f → normAmp ((T n).inverse f) ≤ K * normAmp f)
    (hInv : ∀ (f : ℕ → Amp) (g : Amp), (∀ n, Amplitude (f n)) → Amplitude g →
        Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0) →
        Tendsto (fun n => normAmp ((R n).inverse (f n) - (T n).inverse (f n))) atTop (𝓝 0))
    {f : ℕ → Amp} {g : Amp} (hf : ∀ n, Amplitude (f n)) (hg : Amplitude g)
    (ht : Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0)) (v : x.H.E)
    (hv : JointColumn (S.jointEnergy c.hbar 1) L (fun _ => v)) :
    Tendsto (fun n => ‖U n (S.displacement ((T n).inverse (f n)) v) -
      V n (S.displacement ((T n).inverse (f n)) v)‖) atTop (𝓝 0) := by
  let pull (n : ℕ) (a : Amp) := S.displacement ((T n).inverse a) v
  let error (n : ℕ) (z : x.H.E) := ‖U n z - V n z‖
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hValid (n : ℕ) {a : Amp} (ha : Amplitude a) : Amplitude ((T n).inverse a) :=
    mapValid (T n).continuous.2 ha
  have hSub (n : ℕ) {a b : Amp} (ha : Amplitude a) (hb : Amplitude b) :
      normAmp ((T n).inverse a - (T n).inverse b) ≤ K * normAmp (a - b) := by
    rw [← normCongr (mapSub (T n).continuous.2 ha hb)]
    exact hBound n _ (amplitude_sub ha hb)
  have hCompare (n : ℕ) (u w : x.H.E) : error n u ≤ error n w + 2*‖u - w‖ := by
    have hi := dist_triangle4 (U n u) (U n w) (V n w) (V n u)
    rw [(U n).isometry.dist_eq, (V n).isometry.dist_eq, dist_comm w u] at hi
    simp only [dist_eq_norm] at hi
    dsimp [error]
    linarith only [hi]
  have hTransfer {u w : ℕ → x.H.E} (hW : Tendsto (fun n => error n (w n)) atTop (𝓝 0))
      (hNear : Tendsto (fun n => ‖u n - w n‖) atTop (𝓝 0)) :
      Tendsto (fun n => error n (u n)) atTop (𝓝 0) := by
    have hUpper := hW.add (hNear.const_mul 2)
    rw [mul_zero, add_zero] at hUpper
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hCompare n (u n) (w n)) hUpper
  have hAnnular (a : Amp) (ha : Annular a) : Tendsto (fun n => error n (pull n a)) atTop (𝓝 0) := by
    let fitted (n : ℕ) := S.displacement ((R n).inverse a) v
    have hDisplaced : JointColumn (S.jointEnergy c.hbar 1) L (fun n => S.displacement a (V n v)) := by
      simpa only [one_smul] using JointColumn.probe_displacement S (proveProbe_annular c ha)
        (hUV.leading _ hv) (s := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    have hFitted : JointColumn (S.jointEnergy c.hbar 1) L fitted := by
      have hPullback (n : ℕ) : (V n).symm (S.displacement a (V n v)) = fitted n := by
        rw [hImp n a ha.1 v, LinearIsometryEquiv.symm_apply_apply]
      simpa only [hPullback] using hUV.reverse _ hDisplaced
    have hInverse := hInv (fun _ => a) a (fun _ => ha.1) ha.1
      (by simp only [sub_self, normAmp_zero]; exact tendsto_const_nhds)
    have hMove := flight_displacement_window S v (fun n => mapValid (R n).continuous.2 ha.1)
      (fun n => hValid n ha.1) (fun n => hBound n a ha.1) hInverse
    apply hTransfer (hUV.close _ hFitted)
    exact hMove.congr fun n => norm_sub_rev (fitted n) (pull n a)
  have hFixed : Tendsto (fun n => error n (pull n g)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ hε => .of_forall fun _ => hε.trans_le (norm_nonneg _), ?_⟩
    intro ε hε
    obtain ⟨δ, hδ, hWindow⟩ := flight_displacement_radius S v (K * normAmp g)
      (show 0 < ε/4 by positivity)
    obtain ⟨a, ha, hNear⟩ := annular_approx_amp hg (div_pos hδ hK₀)
    have hNear' : normAmp (a - g) < δ / K := by
      rwa [← ampLp_norm (amplitude_sub ha.1 hg), ampLp_sub ha.1 hg, norm_sub_rev,
        ← ampLp_sub hg ha.1, ampLp_norm (amplitude_sub hg ha.1)]
    filter_upwards [(hAnnular a ha).eventually (gt_mem_nhds (half_pos hε))] with n hn
    have hLabel : normAmp ((T n).inverse a - (T n).inverse g) < δ :=
      (hSub n ha.1 hg).trans_lt ((mul_lt_mul_of_pos_left hNear' hK₀).trans_eq
        (by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hK₀.ne']))
    have hMove : ‖pull n g - pull n a‖ < ε/4 := by
      rw [norm_sub_rev]
      exact hWindow _ _ (hValid n ha.1) (hValid n hg) (hBound n g hg) hLabel
    exact (hCompare n (pull n g) (pull n a)).trans_lt (by linarith only [hn, hMove])
  have hLabel : Tendsto (fun n => normAmp ((T n).inverse (f n) - (T n).inverse g)) atTop (𝓝 0) := by
    have hUpper := ht.const_mul K
    rw [mul_zero] at hUpper
    exact squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => hSub n (hf n) hg) hUpper
  exact hTransfer hFixed (flight_displacement_window S v
    (fun n => hValid n (hf n)) (fun n => hValid n hg) (fun n => hBound n g hg) hLabel)

end QG.Scalar.Fields
