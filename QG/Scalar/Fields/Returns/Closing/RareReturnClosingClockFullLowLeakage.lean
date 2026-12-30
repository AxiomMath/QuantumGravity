import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockFullHigh
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockColourGraphs

/-! The strict output leakage of the low incident part of the full kick. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Spectral
open private response_uniform_cuts_graph from QG.Scalar.Fields.Probes.Moments.ResponseWeightedClockComparison
open private strength_cut_norm_le from
  QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalStrengthIntegral
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private incident_cap_of_wave from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalRate

variable {H : Hilbert}

private theorem closing_absolute_strength_readback (E : Spectrum H) (J : Op H) (p : ℝ)
    {u : ℝ → H.E} {vac opening : H.E} (hUnit : ∀ b, ‖u b‖ = 1)
    (hVac : J vac = 0) {K : ℝ} (hK : 0 ≤ K)
    (hRem : ∀ b : ℝ, E.graphBound p (J (u b - vac - (b : ℂ) • opening)) (K*|b|)) :
    ∀ b : ℝ, E.graphBound p (J (u b)) (2*K*|b|) := by
  have hOpen : E.graphBound p (J opening) K := by
    apply response_uniform_cuts_graph E (powerMeas p) _ hK
    intro n
    let A := (E.bounded (cut (powerSymbol p) n)).comp J
    change ‖A opening‖ ≤ K
    apply le_of_forall_pos_le_add
    intro ε hε
    let β := (‖A‖+1)/ε
    have hβ : 0 < β := by dsimp only [β]; positivity
    obtain ⟨z,hz,hzN⟩ := hRem β
    have hCut := (strength_cut_norm_le (k := n) hz).trans hzN
    change ‖A (u β - vac - (β : ℂ) • opening)‖ ≤ K*|β| at hCut
    have hA : ‖A (u β)‖ ≤ ‖A‖ := by
      simpa only [hUnit β,mul_one] using A.le_opNorm (u β)
    have hAVac : A vac = 0 := by simp only [A,ContinuousLinearMap.comp_apply,hVac,map_zero]
    have hDiff : (β : ℂ) • A opening = A (u β) - A (u β - vac - (β : ℂ) • opening) := by
      simp only [map_sub,map_smul,hAVac,sub_zero,sub_sub_cancel]
    have hScaled : β*‖A opening‖ ≤ ‖A‖+K*β := by
      have h := (norm_sub_le (A (u β)) (A (u β - vac - (β : ℂ) • opening))).trans
        (add_le_add hA hCut)
      rwa [← hDiff,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hβ] at h
    have hLarge : ‖A‖ ≤ ε*β := by
      dsimp only [β]
      rw [mul_div_cancel₀ _ hε.ne']
      linarith
    exact le_of_mul_le_mul_left (hScaled.trans (by linarith only [hLarge])) hβ
  intro b
  obtain ⟨z,hz,hzN⟩ := hRem b
  obtain ⟨y,hy,hyN⟩ := hOpen
  have hyb := graphMem.mpr ((E.power p).graph.smul_mem (b : ℂ) (graphMem.mp hy))
  have hSum := graphMem.mpr ((E.power p).graph.add_mem (graphMem.mp hz) (graphMem.mp hyb))
  refine ⟨z+(b : ℂ) • y,?_,?_⟩
  · simpa only [map_sub,map_smul,hVac,sub_zero,sub_add_cancel] using hSum
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (add_le_add hzN (mul_le_mul_of_nonneg_left hyN (abs_nonneg _))).trans_eq (by ring)

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1000000 in
/-- Rapid strict output leakage for the low incident portion of the full kick.
The incident cap is fixed before graph and decay orders. -/
theorem rareReturn_closing_full_low_leakage {n : ℕ}
    (C : WickVertexCubeFamily n) (ramp : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (windows : SplittingWindows n c) (hd : 25 ≤ windows.d)
    (hcap : ∀ n, windows.cap n ≤ 2*⌊((2 : ℝ)^(windows.d+n))^2*(windows.J n)^(-1/8 : ℝ)⌋₊)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (Z P O : Unitary x.H x.H) (hZ : windows.Rotation C ramp ρ S Z)
    (hO : GraphControl x.F.energy O)
    (shear : Shear c) {δ M N b₀ dMax : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hb₀ : 0 < b₀) (hMax : 0 < dMax)
    (hPrefix : ∀ v, boundedEnergy x dMax v → P v = v)
    (hOuter : ∀ v, boundedEnergy x b₀ v → O v = v) :
    ∃ d > (0 : ℝ), d < b₀ ∧ d ≤ dMax ∧ ∀ {p : ℝ}, 0 ≤ p → ∀ j : ℕ,
      ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧ (∀ L, 0 ≤ G L) ∧ ∀ᶠ L in atTop,
        ∀ (B : WhiteBasis) {f : Amp}, Amplitude f →
        (∀ a, ¬(δ ≤ ‖a‖ ∧ ‖a‖ ≤ M) → f a = 0) → normAmp f ≤ N →
        let g := L • dilate L f
        ∀ {opening : x.H.E},
          HasDerivAt (fun b : ℝ => shear.W S B ((b : ℂ) • g) S.vac) opening 0 →
          ∀ b s : ℝ,
            let E := x.F.energy
            let u := shear.W S B ((b : ℂ) • g) S.vac
            E.graphBound p (E.P (Ioi b₀) (O (Z (P (E.P (Iic d) (x.F.free s u))))))
              (G L/L^j*|b|) := by
  let E := x.F.energy
  have hP (v : x.H.E) : (S.fock c.hbar).energy.P (Iic dMax) v = v → P v = v := by
    rw [← hF]
    exact hPrefix v
  obtain ⟨d,hd₀,hdb,hdMax,hLeak⟩ := rareReturn_closing_colour_scaled_prefix_leakage
    C ramp hρ hρ₀ hρ₁ windows hd hcap S Z P hZ shear hδ hM hN hb₀ hMax hP
  refine ⟨d,hd₀,hdb,hdMax,fun {p} hp j => ?_⟩
  obtain ⟨k,K,hK,hMap⟩ := rareReturn_closing_radial_projected_input O hO
    (measurableSet_Ioi (a := b₀)) hp
  obtain ⟨G,hG,hG₀,hLeak⟩ := hLeak (m := k) (Nat.cast_nonneg _) j
  refine ⟨fun L => 2*K*G L,radialSubpower_mul (radialSubpower_const _) hG,
    fun L => by positivity [hG₀ L],?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),hLeak] with L hL hLeak
  intro B f hf hBand hfN g opening hOpen b s _
  let J := (E.P (Ioi b₀)).comp ((unitaryOp (P.trans Z)).comp
    ((E.P (Iic d)).comp (E.bounded (forward c.hbar s))))
  have hJ (u : x.H.E) : J u = E.P (Ioi b₀) (Z (P (E.P (Iic d) (x.F.free s u)))) := rfl
  have hVacCap {a : ℝ} (ha : 0 < a) : E.P (Iic a) S.vac = S.vac := by
    apply incident_cap_of_wave
    intro n
    rw [hF]
    by_cases hn : n = 0
    · subst n
      apply Eventually.of_forall
      intro k hk
      rw [freeTotal_time,Finset.sum_of_isEmpty] at hk
      exact (ha.not_gt hk).elim
    · exact (vacuum_positive (S.fock c.hbar) hn).mono (fun _ h _ => h)
  have ho : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum,hF]; rfl
  have hFreeVac : x.F.free s S.vac = S.vac := by
    rw [← translations_time x.F,← ho,show x.o = x.F.o from x.Q.vacuum]
    exact vacuum_character x.F (-s,0)
  have hVac : J S.vac = 0 := by
    rw [hJ,hFreeVac,hVacCap hd₀,hPrefix S.vac (hVacCap (hd₀.trans_le hdMax)),
      rareReturn_closing_colour_fixes_vacuum C ramp windows S Z hZ]
    have h := response_projection_complement (x := x) (Iic b₀) measurableSet_Iic S.vac
    rw [compl_Iic,show x.F.energy.P (Iic b₀) S.vac = S.vac from hVacCap hb₀] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  let u (β : ℝ) := shear.W S B ((β : ℂ) • g) S.vac
  have hUnit (β : ℝ) : ‖u β‖ = 1 :=
    ((shear.W S B ((β : ℂ) • g)).norm_map _).trans S.vac_norm
  have hRem (β : ℝ) : E.graphBound k (J (u β - S.vac - (β : ℂ) • opening)) (G L/L^j*|β|) := by
    rw [hJ]
    have h := hLeak B hf hBand hfN hOpen β (s/L) 1
    have hs : L*(s/L)*1 = s := by field_simp
    simpa only [← hF,hs] using h
  obtain ⟨z,hz,hzN⟩ := closing_absolute_strength_readback E J k hUnit hVac
    (div_nonneg (hG₀ L) (by positivity)) hRem b
  rw [hJ] at hz
  have hCap (v : x.H.E) (hv : boundedEnergy x b₀ v) : boundedEnergy x b₀ (O v) := by
    rwa [hOuter v hv]
  change E.graphBound p (E.P (Ioi b₀) (O (Z (P (E.P (Iic d) (x.F.free s (u b))))))) _
  rw [rareReturn_closing_radial_high_input_eq O hCap]
  obtain ⟨y,hy,hyN⟩ := hMap hz
  exact ⟨y,hy,hyN.trans ((mul_le_mul_of_nonneg_left hzN hK.le).trans_eq (by ring))⟩

end QG.Scalar.Fields
