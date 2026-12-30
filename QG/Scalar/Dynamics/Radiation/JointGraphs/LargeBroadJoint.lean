import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListBroadImpulse
import QG.Scalar.Fields.Newton.Cubic.NewtonInitialFrame
import QG.Scalar.Dynamics.Einstein.Fluctuations.JointColumns
import QG.Scalar.Dynamics.Einstein.Rotations.TinyFree

/-! Joint energy and occupation control for the broad moving letters. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral QG.Scalar.Dynamics.Einstein
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private cis_neg_mul from QG.Scalar.Dynamics.Radiation.Counting.ClosingListNorm
open private joint_power_wave from QG.Boson.JointFlight

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {L b : ℕ → ℝ}

private theorem broadJoint_phase {H : Hilbert} {E : Spectrum H} {m D : ℝ} {v : H.E}
    (θ : ℝ) (hv : E.graphBound m v D) : E.graphBound m (cis θ • v) D := by
  obtain ⟨y, hy, hD⟩ := hv
  refine ⟨cis θ • y, graphMem.mpr ((E.power m).graph.smul_mem _ (graphMem.mp hy)), ?_⟩
  rwa [norm_smul, show ‖cis θ‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]

private theorem broadImpulse_scale (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (z : Label) {l : ℝ} (hl : 0 < l) (t : ℝ) (v : x.H.E) :
    (responseLargeKickQuadratic A hl (amplitude c.hbar (t • z))).action S B (-1 / c.hbar) v =
      (responseLargeKickQuadratic A hl (amplitude c.hbar z)).action S B ((-1 / c.hbar) * t) v := by
  let f := amplitude c.hbar z
  let u := dilate l (l • f)
  have hu : Amplitude u := dilate_valid hl (line_valid (amplitude_valid c.quantum z) l)
  have hDilate : dilate l (l • amplitude c.hbar (t • z)) = (t : ℂ) • u := by
    rw [amplitude_smul_label]
    change dilate l ((l : ℂ) • ((t : ℂ) • f)) = (t : ℂ) • dilate l ((l : ℂ) • f)
    rw [smul_comm (l : ℂ) (t : ℂ), dilate_smul_amp]
  simp only [responseLargeKickQuadratic, hDilate, ← WickForm.action_pullback_dilation S B hl]
  exact congrArg ((S.scaling l).symm : x.H.E → x.H.E)
    (A.wick_quadratic_smul S B hu t (-1 / c.hbar) (S.scaling l v))

set_option maxHeartbeats 1500000 in
/-- Both orientations of the exact broad impulse preserve all joint column orders. -/
theorem broadImpulse_joint (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (z : Label) (hf : Annular (amplitude c.hbar z))
    (hsmall : SmallSignal L b) {a g : ℕ → Amp}
    (hPos : ∀ᶠ n in atTop, Amplitude (a n))
    (hg : ∀ᶠ n in atTop, g n = idealImpulseExit A (L n) (a n)
      (dilate (L n) ((L n * b n) • amplitude c.hbar z))) :
    let U := fun n => A.W S B (dilate (L n) ((L n * b n) • amplitude c.hbar z))
    let V := fun n => ((pulseLabFrame x S (L n) (a n)).trans (U n)).trans
      (pulseLabFrame x S (L n) (g n)).symm
    let E := S.jointEnergy c.hbar 1
    (∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n))) ∧
      (∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n))) := by
  intro U V E
  let τ := -1 / c.hbar
  let D := (fun t : ℝ => t • z) '' Icc (-1 : ℝ) 1
  have hD : IsCompact D := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hb : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hsmall.2).abs
  have hPreserve (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ v y : x.H.E, Graph (E.power m) v y →
        E.graphBound m (V n v) (L n ^ ε * ‖y‖) ∧
          E.graphBound m ((V n).symm v) (L n ^ ε * ‖y‖) := by
    filter_upwards [hsmall.1.eventually_ge_atTop 1, hPos, hg, hb.eventually_le_const zero_lt_one,
      hsmall.1.eventually (newton_initial_residual_graph A S B D hD m ε hε)] with n hn hAn hgn hbn hNewton
    intro v y hy
    have hl := zero_lt_one.trans_le hn
    let P := responseLargeKickQuadratic A hl (amplitude c.hbar z)
    let θ := idealImpulseAngle A (L n) (a n) (dilate (L n) ((L n * b n) • amplitude c.hbar z))
    have hAction (u : x.H.E) : cis θ • V n u = P.action S B (τ * b n) u := by
      dsimp only [V, U]
      rw [hgn]
      exact broadImpulse_action A S B hF hl hf.1 hAn (b n) u
    have hSigned (t : ℝ) (ht : |t| ≤ 1) :
        E.graphBound m (P.action S B (τ * t) v) (L n ^ ε * ‖y‖) := by
      have htD : t • z ∈ D := ⟨t, abs_le.mp ht, rfl⟩
      have hQ := hNewton hl (t • z) htD v y hy
      dsimp only at hQ
      rw [broadImpulse_scale A S B z hl t v] at hQ
      exact hQ
    have hForward := hSigned (b n) hbn
    rw [← hAction v] at hForward
    refine ⟨?_, ?_⟩
    · simpa only [smul_smul, cis_neg_mul, one_smul] using broadJoint_phase (-θ) hForward
    · have hBack := hSigned (-b n) (by simpa only [abs_neg] using hbn)
      have hInv : cis θ • P.action S B (τ * (-b n)) v = (V n).symm v := by
        have h := hAction ((V n).symm v)
        rw [LinearIsometryEquiv.apply_symm_apply] at h
        have ht := congrArg (fun x => P.action S B (τ * (-b n)) x) h
        rw [map_smul, P.group, mul_neg, neg_add_cancel, P.action_zero] at ht
        simpa only [mul_neg] using ht
      simpa only [hInv] using broadJoint_phase θ hBack
  have hBoth (v : ℕ → x.H.E) (hv : JointColumn E L v) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop,
        E.graphBound m (V n (v n)) (C * L n ^ ε) ∧
          E.graphBound m ((V n).symm (v n)) (C * L n ^ ε) := by
    obtain ⟨C, hC, hPrice⟩ := hv m (ε / 2) (half_pos hε)
    refine ⟨C, hC, ?_⟩
    filter_upwards [hsmall.1.eventually_ge_atTop 1, hPrice, hPreserve m (ε / 2) (half_pos hε)]
      with n hn hP hCarry
    obtain ⟨y, hy, hY⟩ := hP
    have hCost : L n ^ (ε / 2) * ‖y‖ ≤ C * L n ^ ε := by
      calc
        _ ≤ L n ^ (ε / 2) * (C * L n ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_left hY (by positivity [zero_le_one.trans hn])
        _ = C * L n ^ ε := by
          rw [mul_left_comm, ← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]
    obtain ⟨⟨u, hu, huN⟩, ⟨w, hw, hwN⟩⟩ := hCarry _ _ hy
    exact ⟨⟨u, hu, huN.trans hCost⟩, ⟨w, hw, hwN.trans hCost⟩⟩
  constructor
  · intro v hv m ε hε
    obtain ⟨C, hC, h⟩ := hBoth v hv m ε hε
    exact ⟨C, hC, h.mono fun _ hn => hn.1⟩
  · intro v hv m ε hε
    obtain ⟨C, hC, h⟩ := hBoth v hv m ε hε
    exact ⟨C, hC, h.mono fun _ hn => hn.2⟩

/-- The exact time-translation phase preserves the joint graph in both directions. -/
theorem broadWait_joint (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (L : ℕ → ℝ) (T : ℝ) :
    let E := S.jointEnergy c.hbar 1
    let V := fun _ : ℕ => translations x.F.charge c.hbar (-T, 0)
    (∀ v, JointColumn E L v → JointColumn E L (fun n => V n (v n))) ∧
      (∀ v, JointColumn E L v → JointColumn E L (fun n => (V n).symm (v n))) := by
  intro E V
  have hGraph (a : Four) (m : ℕ) {v y : x.H.E} (hy : Graph (E.power m) v y) :
      Graph (E.power m) (translations x.F.charge c.hbar a v) (translations x.F.charge c.hbar a y) := by
    rw [hF, translations_spectral, translations_spectral]
    apply (joint_power_wave S c.hbar 1 m _ _).mpr
    intro n
    filter_upwards [(joint_power_wave S c.hbar 1 m v y).mp hy n,
      S.charge_bounded (charBB c.hbar a) n v,
      S.charge_bounded (charBB c.hbar a) n y] with k hk hv' hy'
    rw [hy', hv', hk, smul_smul, smul_smul, mul_comm]
  have hCarry (a : Four) (v : ℕ → x.H.E) (hv : JointColumn E L v) :
      JointColumn E L (fun n => translations x.F.charge c.hbar a (v n)) := by
    intro m ε hε
    obtain ⟨C, hC, hPrice⟩ := hv m ε hε
    refine ⟨C, hC, hPrice.mono fun n hn => ?_⟩
    obtain ⟨y, hy, hY⟩ := hn
    exact ⟨_, hGraph a m hy, by simpa only [LinearIsometryEquiv.norm_map] using hY⟩
  refine ⟨hCarry (-T, 0), ?_⟩
  intro v hv
  have hInv (n : ℕ) :
      (V n).symm (v n) = translations x.F.charge c.hbar (-((-T, 0) : Four)) (v n) := by
    apply (V n).injective
    dsimp only [V]
    rw [LinearIsometryEquiv.apply_symm_apply, translations_add, add_neg_cancel, translations_zero]
  simpa only [hInv] using hCarry (-((-T, 0) : Four)) v hv

/-- A joint column has subpower bounds on the original free-energy graph. -/
theorem jointColumn_energy (v : ℕ → x.H.E) (S : Sectors x.H)
    (hL : Tendsto L atTop atTop) (hv : JointColumn (S.jointEnergy c.hbar 1) L v) :
    ∀ m : ℕ, ∀ ξ > (0 : ℝ), ∀ᶠ n in atTop,
      (S.fock c.hbar).energy.graphBound m (v n) (L n ^ ξ) := by
  intro m ξ hξ
  obtain ⟨C, _, hPrice⟩ := hv m (ξ / 2) (half_pos hξ)
  have hGrow : ∀ᶠ n in atTop, C ≤ L n ^ (ξ / 2) :=
    ((tendsto_rpow_atTop (half_pos hξ)).comp hL).eventually_ge_atTop C
  filter_upwards [hL.eventually_ge_atTop 1, hPrice, hGrow] with n hn hP hG
  obtain ⟨y, hy, hyN⟩ := hP
  obtain ⟨u, hu, huN⟩ := free_of_joint_graph S c.quantum m hy
  refine ⟨u, hu, huN.trans (hyN.trans ?_)⟩
  calc
    _ ≤ L n ^ (ξ / 2) * L n ^ (ξ / 2) :=
      mul_le_mul_of_nonneg_right hG (by positivity [zero_le_one.trans hn])
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]

end QG.Scalar.Dynamics.Radiation
