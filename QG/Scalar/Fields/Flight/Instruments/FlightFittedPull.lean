import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedMarks
import QG.Scalar.Fields.Operators.MarkedAmplitudeLimit
import QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

/-! The signed one-segment implementation and its inverse limit on moving amplitudes. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields
open ScalarModel Witness Boson QG.Scalar.Dynamics.Einstein QG.Approximation
open _root_.QG.Scalar.Geometry (xNorm_eq_of_ae)
open _root_.QG.Scalar.Geometry.DifferenceProof (mapValid mapSub normCongr)
open private proveProbe_annular from QG.Scalar.Fields.Reconstruction.CausalPhysicalWord

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
    {S : Sectors x.H} {A : Shear c} {B : WhiteBasis} {T : History → Tangent}
    {factors : Factors x} {U : Set History}

theorem flight_fitted_pull (hx : x.θ.boundary = A.boundary S B)
    (hF : x.F = S.fock c.hbar) (orders : QG.Scalar.Integration.RegisteredCutOrders x)
    (hAssigned : Assigned x factors)
    {J₀ : ℝ} (hProtect : Canonical.BH.protectedCentres w e J₀) (hLow : NewtonLowSquare factors S J₀)
    (hT : Canonical.Linearizes e T) (hU : Canonical.GoodFamily e U)
    {L : ℕ → ℝ} {d k : ℕ → History}
    (hL : Tendsto L atTop atTop) (hp : ∀ n, 0 < L n) (hd : ∀ n, d n ∈ U)
    (hm : ∀ n, Mark (d n) (k n)) (hlen : ∀ n, (k n).length = 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hb : ∀ n f, Amplitude f → normAmp ((T (k n)).inverse f) ≤ K * normAmp f)
    (h : FittedTrack w e T factors S 1 L k (TerminalFrame w e factors S L k)) :
    ∃ (y : ℕ → Amp) (V : ℕ → Unitary x.H x.H) (R : ℕ → Tangent),
      FittedCentre c L y ∧
      Tendsto (fun n => xNorm 6 (y n - Canonical.follow e (k n))) atTop (𝓝 0) ∧
      JointTransport (S.jointEnergy c.hbar 1) L (fun n => cutRun w (L n) (k n) (y n)) V ∧
      (∀ n f, Amplitude f → ∀ v, S.displacement f (V n v) =
        V n (S.displacement ((R n).inverse f) v)) ∧
      ∀ (f : ℕ → Amp) (g : Amp), (∀ n, Amplitude (f n)) → Amplitude g →
        Tendsto (fun n => normAmp (f n - g)) atTop (𝓝 0) →
        Tendsto (fun n => normAmp ((R n).inverse (f n) - (T (k n)).inverse (f n))) atTop (𝓝 0) := by
  obtain ⟨y, R, hZero, hy, hInv, _, hStep⟩ := h
  have hs : SignedSegments w S L k 1 y R := by
    intro i hi
    obtain ⟨V, hV, hDisp⟩ := hStep i hi
    choose r hr he using fun n => marked_restart e (regular_of_goodFamily e hU (hd n)) (hm n) i
    obtain ⟨hy₀, hyStart⟩ := hy i hi.le
    obtain ⟨hy₁, hyEnd⟩ := hy (i+1) hi
    have ha := hy₀.kick hU hL hd hm i
    have hStart : Tendsto (fun n => xNorm 6 (y i n +
        energyData c ((k n)[i]?.getD (0,0)).1 - Canonical.follow e (r n))) atTop (𝓝 0) := by
      apply hyStart.congr
      intro n
      rw [xNorm_eq_of_ae 6 (Filter.EventuallyEq.rfl.sub (he n)), Canonical.restart,
        add_sub_add_right_eq_sub]
    have hInstalled := hV.install hAssigned hx hF hProtect hLow hU hL hp hd hr
      (fun n => marked_take (hm n) (i+1)) ha hy₁ hStart hyEnd
    exact ⟨V, wait_transport hL hp (cutWait_powers w hx hF orders hL ha.moments hy₁.moments)
      (cutWait_powers w hx hF orders hL hy₁.moments ha.moments) hInstalled, hDisp⟩
  have hLen (n : ℕ) : (k n).length ≤ 1 := (hlen n).le
  obtain ⟨hy₁, hClose⟩ := hy 1 le_rfl
  obtain ⟨V, hTransport, hDisp⟩ := hs.product hx hp hZero (fun i hi => (hy i hi).1.valid) 1 le_rfl
  simp only [fun n => List.take_of_length_le (hLen n)] at hClose hTransport
  refine ⟨y 1, V, R 0, hy₁, hClose, hTransport, ?_, ?_⟩
  · intro n f hf v
    simpa only [one_smul, signedPull] using hDisp n f hf 1 v
  have hPull (a : Amp) (ha : Probe c a) :
      Tendsto (fun n => normAmp ((R 0 n).inverse a - (T (k n)).inverse a)) atTop (𝓝 0) := by
    simpa only [signedPull] using signedPull_tendsto e T hT k 1 hLen R a ha.1 (by
      intro i hi
      obtain ⟨M, hM, hBound, hConv⟩ := hInv i hi
      exact ⟨M, hM, hBound, hConv a ha⟩)
  obtain ⟨M, hM, hBound, _⟩ := hInv 0 Nat.zero_lt_one
  have hMK : 0 < M + K := by linarith
  have hdist {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
      dist (ampLp u) (ampLp v) = normAmp (u - v) := by
    rw [dist_eq_norm, ← ampLp_sub hu hv, ampLp_norm (amplitude_sub hu hv)]
  intro f g hf hg hLim
  refine tendsto_order.2 ⟨fun _ ha => .of_forall fun _ => ha.trans_le (Real.sqrt_nonneg _), ?_⟩
  intro ε hε
  let δ := ε / (4 * (M + K))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨a, ha, hga⟩ := annular_approx_amp hg hδ
  filter_upwards [hBound, hLim.eventually (gt_mem_nhds hδ),
    (hPull a (proveProbe_annular c ha)).eventually (gt_mem_nhds (half_pos hε))]
    with n hRn hfg haSmall
  let P := (R 0 n).inverse
  let Q := (T (k n)).inverse
  have hP := (R 0 n).continuous.2
  have hQ := (T (k n)).continuous.2
  have hfa : normAmp (f n - a) < 2*δ := by
    rw [← hdist (hf n) ha.1]
    apply (dist_triangle (ampLp (f n)) (ampLp g) (ampLp a)).trans_lt
    rw [hdist (hf n) hg, hdist hg ha.1]
    linarith only [hfg, hga]
  have hRP : normAmp (P (f n) - P a) ≤ M * normAmp (f n - a) := by
    rw [← normCongr (mapSub hP (hf n) ha.1)]
    exact hRn _ (amplitude_sub (hf n) ha.1)
  have hTQ : normAmp (Q (f n) - Q a) ≤ K * normAmp (f n - a) := by
    rw [← normCongr (mapSub hQ (hf n) ha.1)]
    exact hb n _ (amplitude_sub (hf n) ha.1)
  have hNear : (M + K) * normAmp (f n - a) < ε/2 := by
    calc
      _ < (M + K) * (2*δ) := mul_lt_mul_of_pos_left hfa hMK
      _ = ε/2 := by dsimp [δ]; field_simp [hMK.ne']; ring
  calc
    normAmp (P (f n) - Q (f n)) ≤
        normAmp (P (f n) - P a) + normAmp (P a - Q a) + normAmp (Q (f n) - Q a) := by
      rw [← hdist (mapValid hP (hf n)) (mapValid hQ (hf n)),
        ← hdist (mapValid hP (hf n)) (mapValid hP ha.1),
        ← hdist (mapValid hP ha.1) (mapValid hQ ha.1),
        ← hdist (mapValid hQ (hf n)) (mapValid hQ ha.1),
        dist_comm (ampLp (Q (f n))) (ampLp (Q a))]
      exact dist_triangle4 _ _ _ _
    _ < ε := by linarith only [hRP, hTQ, hNear, haSmall]

end QG.Scalar.Fields
