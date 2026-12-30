import QG.Scalar.Fields.Returns.Closing.RareReturnClosingClockOpening
import QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitNumberInput
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalMoment
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitPostKick

/-! The installed signed source on the original closing-clock remainder. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering
open private opening_band_edge_eventually from QG.Scalar.Fields.Returns.Closing.RareReturnClosingOpeningWait
open private closing_nonlinear_lab_inputs closing_nonlinear_vac_graph from QG.Scalar.Fields.Returns.Closing.RareReturnClosingNonlinearQuadratic
open private shift_support from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost
open private closing_pair_subpower_mul from QG.Scalar.Fields.Returns.Closing.RareReturnClosingPairDisplacement
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate

variable {c : Constants} {x : Realized c}

set_option maxHeartbeats 1300000 in
/-- Transport the installed-generator residual along the original signed
wait and actual last kick. The local graph is tested after inverse
closing displacement. A fixed-order registered carry gives the output
half-energy bound without a separate post-kick map-defect premise.
The centre keeps the signed opening contribution of the exact clock
identity and carries the trial primitive with the canonical phase. -/
theorem rareReturn_closing_clock_price_of_installed_source {f : Factors x}
    (hAssigned : Assigned x f) (w : Field x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hF : x.F = S.fock c.hbar) (hx : x.θ.boundary = A.boundary S B)
    (z : Label) (hz : Annular (amplitude c.hbar z)) (hscalar : ScalarOnly (amplitude c.hbar z))
    (T : ℝ) (L b : ℕ → ℝ) (hsmall : SmallSignal L b)
    (hcount : Tendsto (countScale L b) atTop (𝓝 0))
    (hCarry : ∃ p C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ}, 1 ≤ l → ∀ {u y : x.H.E},
      let D := (x.F.scaling l).symm
      Graph (x.F.energy.power p) (D u) y →
        x.F.energy.graphBound (1/2) (D (x.energyMap (x.J u))) (C*‖y‖)) :
    ∃ (m : ℕ) (E : ℕ → ℝ), subpower atTop L E 0 ∧ ∀ᶠ n in atTop,
      let t := L n*T
      let g := L n • dilate (L n) (amplitude c.hbar z)
      let q := freeFlight t g
      let U := x.J.trans x.energyMap
      let D := (x.F.scaling (L n)).symm
      let V := U.trans D
      let W₁ (β : ℝ) := A.W S B ((β : ℂ) • g)
      let W₂ := A.W S B (-((b n : ℂ) • q))
      let opening := deriv (fun β : ℝ => W₁ β S.vac) 0
      let r := W₁ (b n) S.vac - S.vac - (b n : ℂ) • opening
      let Δ (u : x.H.E) := D (x.F.free t (U u) - U (x.F.free t u))
      let Q := unitaryOp ((V.symm.trans (S.displacement (-((b n : ℂ) • q)))).trans D)
      let carry (σ : ℝ) (u : x.H.E) := D (x.F.free (t-t*σ) (x.energyMap u))
      let phase := rareReturn_centeredFreePhase A S B z T (L n) (b n)
      let close (u : x.H.E) := phase⁻¹ • V (W₂ (V.symm u))
      let pair := D.symm (rareReturn_centeredFreeColumn A S B z T (L n))
      let Y := W₂ (x.F.free t (W₁ (b n) S.vac))
      let d := closingPulse c T z hz
      let exit := D (x.energyMap (exitRun w d (L n) (b n) x.o))
      ∃ r', Graph x.F.energy.operator r r' ∧ ∀ (trial : ℝ → x.H.E) (D₀ : ℝ), 0 ≤ D₀ →
        let source (σ : ℝ) := carry σ (trial σ)
        let centre := close (∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)) +
          (b n : ℂ) • (close (Δ opening) - Δ opening)
        Continuous source →
        (∀ σ ∈ Icc (0 : ℝ) 1, ∃ e,
          Graph x.D.energy.operator (x.J (x.F.free (t*σ) r))
            (x.J (x.F.free (t*σ) r') + trial σ + e) ∧
          x.F.energy.graphBound m (Q (carry σ e)) D₀) →
        x.F.energy.graphBound (1/2)
          (phase⁻¹ • exit - V (phase⁻¹ • Y) -
            (b n : ℂ) • (rareReturn_exitDerivative w d (L n) - V pair) - centre)
          (E n * (|t|/c.hbar*D₀)) := by
  obtain ⟨p, C, hC, hCarry⟩ := hCarry
  obtain ⟨m, hm⟩ := exists_nat_ge p
  obtain ⟨δ, M, hδ, hδM, hf⟩ := hz.2.2
  have hM := (hδ.trans hδM).le
  let N := 2*normAmp (amplitude c.hbar z)
  have hN : 0 ≤ N := by dsimp only [N, normAmp]; positivity
  obtain ⟨G, hG, hPostKick⟩ := rareReturn_closing_reached_postKick_graph A S m hδ hM hN
  let F := normAmp (amplitude c.hbar z)
  have hF₀ : 0 ≤ F := Real.sqrt_nonneg _
  obtain ⟨_, _, hFirstKick⟩ := rareReturn_closing_incident_kick_power A S hF 1 hδ hM hF₀
  have hSubG : subpower atTop L (fun n => G (L n)) 0 :=
    fun ε hε => hsmall.1.eventually (hG ε hε)
  have hSubC : subpower atTop L (fun _ => C) 0 :=
    fun ε hε => hsmall.1.eventually ((radialSubpower_const C) ε hε)
  refine ⟨m, fun n => C*G (L n), closing_pair_subpower_mul hsmall.1 hSubC hSubG, ?_⟩
  filter_upwards [hsmall.1.eventually (eventually_ge_atTop (1 : ℝ)),
    hsmall.1.eventually hPostKick, hcount.eventually (ge_mem_nhds zero_lt_one),
    hsmall.1.eventually hFirstKick,
    hsmall.1.eventually (opening_band_edge_eventually (c := c) hδ hM (by norm_num : (0 : ℝ) < 64))]
    with n hL hPostKickₙ hs hFirstKickₙ hEdge
  intro t g q U D V W₁ W₂ opening r Δ Q carry phase close pair Y d exit
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨hg, hq, hgs, hqs, _, hNq⟩ := closing_nonlinear_lab_inputs hz.1 hf T hL₀
  obtain ⟨hOpening, _, hIdentity⟩ :=
    rareReturn_closing_clock_compensated_identity hAssigned w A S B hx z hz hscalar T hL₀
  obtain ⟨y₁, hy₁, _⟩ := hFirstKickₙ B hz.1 (fun k hk => hf k hk) (le_refl F) (b n) hs
  have hVac : Graph (x.F.energy.power 1) S.vac S.vac := by
    rw [hF]
    exact closing_nonlinear_vac_graph S c.hbar 1
  have hCap := rareReturn_closing_opening_energy_cap hAssigned w A S B hx
    hδ hM hL₀ hg hgs hOpening hEdge
  have hOpeningEnergy := coarseFreeEnergy_graph x (by norm_num : (0 : ℝ) < 2) opening
  norm_num only at hOpeningEnergy
  rw [hCap] at hOpeningEnergy
  let r' := y₁ - W₁ (b n) S.vac - (b n : ℂ) • coarseFreeEnergy x 2 opening
  have hFirst : Graph x.F.energy.operator (W₁ (b n) S.vac) (y₁ - W₁ (b n) S.vac) :=
    (powerOne _ _ _).mp (by simpa only [Nat.cast_one, sub_add_cancel] using hy₁)
  have hVac₀ : Graph x.F.energy.operator S.vac 0 :=
    (powerOne _ _ _).mp (by simpa only [zero_add] using hVac)
  have hLinear := graphMem.mpr (x.F.energy.operator.graph.smul_mem (b n : ℂ)
    (graphMem.mp hOpeningEnergy))
  have hr : Graph x.F.energy.operator r r' := by
    simpa only [r, r', sub_zero] using graphSub (graphSub hFirst hVac₀) hLinear
  refine ⟨r', hr, ?_⟩
  intro trial D₀ hD₀ source centre hSource hLocal
  let prim : x.H.E := ∫ σ in (0 : ℝ)..1, (-t/c.hbar) • (Complex.I • source σ)
  let e := Δ r - prim
  obtain ⟨y, hy, hyN⟩ := rareReturn_closing_wait_installed_graph x.F.energy (L n) t m
    hr Q hD₀ trial hSource hLocal
  change Graph (x.F.energy.power m) (Q e) y at hy
  have hy' : Graph ((S.fock c.hbar).energy.power m) (Q e) y := by
    rw [← hF]
    exact hy
  obtain ⟨a, ha, haN⟩ := hPostKickₙ B hq (shift_support hq hqs) hNq (b n) hs hy'
  let u := W₂ (V.symm e)
  have hKick : S.displacement ((b n : ℂ) • q) (S.scaling (L n) (Q e)) = V.symm e := by
    have hu : S.scaling (L n) (Q e) = S.displacement (-((b n : ℂ) • q)) (V.symm e) := by
      change S.scaling (L n) (D (S.displacement (-((b n : ℂ) • q)) (V.symm e))) = _
      dsimp only [D]
      rw [hF]
      exact (S.scaling (L n)).apply_symm_apply _
    rw [hu, S.displacement_inv (amplitude_smul _ hq)]
  rw [hKick] at ha
  have haPhys : Graph (x.F.energy.power m) (D u) a := by
    dsimp only [D]
    rw [hF]
    exact ha
  obtain ⟨a', ha', ha'N⟩ := powerMono (freeOrbit x.F c.quantum).positive hm haPhys
  obtain ⟨y', hy', hy'N⟩ := hCarry hL (u := u) ha'
  have hG₀ : 0 ≤ G (L n) := by
    have hVac : Graph ((S.fock c.hbar).energy.power m) S.vac S.vac :=
      closing_nonlinear_vac_graph S c.hbar m
    obtain ⟨v, _, hv⟩ := hPostKickₙ B hq (shift_support hq hqs) hNq (b n) hs hVac
    rw [S.vac_norm, mul_one] at hv
    exact (norm_nonneg v).trans hv
  have hRewrite :
      phase⁻¹ • exit - V (phase⁻¹ • Y) -
        (b n : ℂ) • (rareReturn_exitDerivative w d (L n) - V pair) - centre = close e := by
    rw [hIdentity (b n) prim centre]
    change (centre - centre) + close e = close e
    rw [sub_self, zero_add]
  rw [hRewrite]
  refine ⟨phase⁻¹ • y', ?_, ?_⟩
  · exact graphMem.mpr ((x.F.energy.power (1/2)).graph.smul_mem _ (graphMem.mp hy'))
  · rw [norm_smul, norm_inv, rareReturn_centeredFreePhase_norm A S B z T (L n) (b n),
      inv_one, one_mul, mul_assoc]
    exact hy'N.trans (mul_le_mul_of_nonneg_left
      (ha'N.trans (haN.trans (mul_le_mul_of_nonneg_left hyN hG₀))) hC)

end QG.Scalar.Fields
