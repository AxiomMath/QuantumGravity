import QG.Scalar.Laboratory.Newton.Shear.NewtonInstantDrift
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedBall
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentForm
import QG.Scalar.Laboratory.Newton.Shear.NewtonTangentTail
import QG.Scalar.Laboratory.Newton.Localizers.NewtonWeight

/-! Transport through a displacement with a pointwise quadratic error estimate. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral Fields
open private ordinaryStone_exists from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Propagate on one energy or joint band through a signed displacement path.
The instantaneous quadratic form uses the selected weight. The initial
and velocity cutoffs each cost at most 1/L. -/
theorem newton_weight_drift (weight : NewtonWeight) {H : Hilbert}
    (c : Constants) (S : Sectors H)
    (T : Unitary H H) (E : Spectrum H) {L rate p A M D : ℝ} (t : ℝ)
    (hL : 0 < L) (hRate : 0 < rate) (hp : 16 ≤ p)
    (hA : 0 < A) (hAL : A ≤ L) (hM : 0 ≤ M)
    (f : ℝ → Amp) (hf : ∀ s, Amplitude (f s))
    (hfw : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s))) (x : H.E) {v : H.E}
    (hInitial : (weight.spectrum c S).graphBound p v A)
    (hTest : ∀ s ∈ uIcc 0 t, ∃ g : Amp,
      Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
      HasDerivAt (fun r => ampLp (f r)) (ampLp g) s ∧
      HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (f r)))
        (ampLp (weightAmp (labelWeight 1) g)) s ∧
      let F := weight.spectrum c S
      ∀ u y, F.P (Iic (L^(1/8:ℝ))) u = u → Graph (F.power p) u y →
        ‖y‖ ≤ A * Real.exp (|t| * M + 1) →
        ∀ G : Spectrum H, Stone G (fun b => S.displacement (b • g)) →
        ∀ z, Graph G.operator u z →
        ∃ (d : ℝ) (K a : H.E), F.graphBound 16 K L ∧
          (∀ b, Graph (F.power (p+p)) u b → |(⟪b,K⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2) ∧
          Graph E.operator (T (S.displacement (f s) u)) (T (S.displacement (f s) a)) ∧
          ‖rate • (a - (rate*d) • u) + c.hbar • z - K‖ ≤ D) :
    let F := weight.spectrum c S
    ∃ w, F.P (Iic (L^(1/8:ℝ))) w = w ∧ F.graphBound p w (A * Real.exp (|t| * M + 1)) ∧
      ‖E.bounded (forward c.hbar (rate*t)) x - T (S.displacement (f t) w)‖ ≤
        ‖x - T (S.displacement (f 0) v)‖ + L⁻¹ + |t| * (c.hbar⁻¹ * (D + L⁻¹)) := by
  intro F
  let r := L^(1/8:ℝ)
  let P := F.P (Iic r)
  let U (s : ℝ) := ((S.displacement (f s)).trans T).trans (newtonBackward E (rate/c.hbar) s)
  have hF : F.nonnegative := weight.nonnegative c S
  have hp₀ : 0 ≤ p := by linarith
  have hU (s : ℝ) (hs : s ∈ uIcc 0 t) (u : H.E) :
      ContinuousAt (fun b => U b u) s := by
    obtain ⟨g,_,_,hd,_⟩ := hTest s hs
    exact unitary_tendsto_apply (U := newtonBackward E (rate/c.hbar))
      (V := newtonBackward E (rate/c.hbar) s) (v := T (S.displacement (f s) u))
      (fun z => (newton_backward_continuous E (rate/c.hbar) z).tendsto s)
      ((T.continuous.tendsto _).comp (S.displacement_tendsto hf (hf s) hd.continuousAt.tendsto u))
  obtain ⟨hPv,hPvN,hLoss⟩ := newton_tangent_tail hF hp hL hAL hInitial
  have hStep (s : ℝ) (hs : s ∈ uIcc 0 t) (u y : H.E) (hu : P u = u)
      (hy : Graph (F.power p) u y) (hyN : ‖y‖ ≤ A * Real.exp (|t| * M + 1)) :
      ∃ w e b, P w = w ∧ Graph (F.power p) w e ∧ |(⟪y,e⟫_ℂ).re| ≤ M * ‖y‖^2 ∧
        HasDerivAt (fun q => U q u) b s ∧ ‖b + U s w‖ ≤ c.hbar⁻¹ * (D + L⁻¹) := by
    obtain ⟨g,hg,hgw,hdf,hdw,localTest⟩ := hTest s hs
    obtain ⟨G,hG⟩ := ordinaryStone_exists S hg
    obtain ⟨_,_,stone⟩ := marked_ordinary_stone_graph_price S c.quantum
    have hOne := powerMono hF (by linarith : 1 ≤ p) hy
    obtain ⟨_,hy₁,_⟩ := weight.free (c := c) (S := S) zero_le_one hOne
    obtain ⟨z,hz,_⟩ := stone hg hgw hG hy₁
    obtain ⟨d,K,a,hK,hForm,ha,hError⟩ := localTest u y hu hy hyN G hG z hz
    let χ := -(rate^2*d/c.hbar) - (pairAmp (f s) g).im
    obtain ⟨hw,e,he,hGrowth⟩ := newton_tangent_form c hF hp₀
      (show 0 ≤ r from Real.rpow_nonneg hL.le _) hu hy hForm χ
    obtain ⟨b,hb,hbN⟩ := newton_instant_drift c S T E hRate (d := d) (K := P K)
      hf hfw hg hgw hdf hdw hy₁ hG hz ha
    refine ⟨_,e,b,hw,he,hGrowth,hb,hbN.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr c.quantum.le)
    exact (norm_sub_le_norm_sub_add_norm_sub _ K _).trans
      (add_le_add hError (newton_tangent_tail hF le_rfl hL le_rfl hK).2.2)
  obtain ⟨w,hw,hwN,hEnd⟩ := newton_signed_ball hF hp₀ hA hM t U hU x hPv hPvN hStep
  have hZero (u : H.E) : U 0 u = T (S.displacement (f 0) u) := by
    change E.bounded (wave (rate/c.hbar * 0)) (T (S.displacement (f 0) u)) = _
    rw [mul_zero,waveZero,boundedOne]
  have hForward : E.bounded (forward c.hbar (rate*t)) x =
      (newtonBackward E (rate/c.hbar) t).symm x := by
    change _ = E.bounded (star (wave (rate/c.hbar * t))) x
    rw [forwardWave, ← waveNeg, show -(rate*t) / c.hbar = -(rate/c.hbar * t) by ring]
  refine ⟨w,hw,hwN,?_⟩
  rw [hForward, ← (newtonBackward E (rate/c.hbar) t).norm_map, map_sub,
    LinearIsometryEquiv.apply_symm_apply]
  apply hEnd.trans
  refine add_le_add (le_trans (norm_sub_le_norm_sub_add_norm_sub _ (U 0 v) _) ?_) le_rfl
  rw [← map_sub, LinearIsometryEquiv.norm_map, hZero]
  exact add_le_add le_rfl hLoss

/-- Specialize the signed displacement estimate to the free energy band. -/
theorem newton_drift_ball {H : Hilbert} (c : Constants) (S : Sectors H)
    (T : Unitary H H) (E : Spectrum H) {L rate p A M D : ℝ} (t : ℝ)
    (hL : 0 < L) (hRate : 0 < rate) (hp : 16 ≤ p)
    (hA : 0 < A) (hAL : A ≤ L) (hM : 0 ≤ M)
    (f : ℝ → Amp) (hf : ∀ s, Amplitude (f s))
    (hfw : ∀ s, Amplitude (weightAmp (labelWeight 1) (f s))) (x : H.E) {v : H.E}
    (hInitial : (S.fock c.hbar).energy.graphBound p v A)
    (hTest : ∀ s ∈ uIcc 0 t, ∃ g : Amp,
      Amplitude g ∧ Amplitude (weightAmp (labelWeight 1) g) ∧
      HasDerivAt (fun r => ampLp (f r)) (ampLp g) s ∧
      HasDerivAt (fun r => ampLp (weightAmp (labelWeight 1) (f r)))
        (ampLp (weightAmp (labelWeight 1) g)) s ∧
      let F := (S.fock c.hbar).energy
      ∀ u y, F.P (Iic (L^(1/8:ℝ))) u = u → Graph (F.power p) u y →
        ‖y‖ ≤ A * Real.exp (|t| * M + 1) →
        ∀ G : Spectrum H, Stone G (fun b => S.displacement (b • g)) →
        ∀ z, Graph G.operator u z →
        ∃ (d : ℝ) (K a : H.E), F.graphBound 16 K L ∧
          (∀ b, Graph (F.power (p+p)) u b → |(⟪b,K⟫_ℂ).im| ≤ c.hbar * M * ‖y‖^2) ∧
          Graph E.operator (T (S.displacement (f s) u)) (T (S.displacement (f s) a)) ∧
          ‖rate • (a - (rate*d) • u) + c.hbar • z - K‖ ≤ D) :
    let F := (S.fock c.hbar).energy
    ∃ w, F.P (Iic (L^(1/8:ℝ))) w = w ∧ F.graphBound p w (A * Real.exp (|t| * M + 1)) ∧
      ‖E.bounded (forward c.hbar (rate*t)) x - T (S.displacement (f t) w)‖ ≤
        ‖x - T (S.displacement (f 0) v)‖ + L⁻¹ + |t| * (c.hbar⁻¹ * (D + L⁻¹)) :=
  newton_weight_drift .energy c S T E t hL hRate hp hA hAL hM f hf hfw x hInitial hTest

end QG.Scalar.Laboratory
