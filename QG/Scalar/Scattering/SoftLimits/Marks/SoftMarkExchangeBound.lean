import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkExchange
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Fields Canonical.HardShift

private theorem softMarkExchange_nonzero (A : SoftMarkExchange) (c : Constants) (D : RareGapCut)
    (B : ℝ) (j : ℕ) (a t s d : ℝ) (u : Sector 2) (χ : Shell 1 × Shell 2 → ℝ)
    (x : Shell 1 × Shell 2) (p : Space3) (z : Sample)
    (hn : A.sample c D B j a t s d u χ x p z ≠ 0) :
    let v := A.source c a x p z
    let k := A.row c a x p
    χ x ≠ 0 ∧ A.split.scaled c D j a (v 0,v 1) ≠ 0 ∧
      (massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ activeSample k z) ∧
      cartesian c u (fastTreeIncident v ∘ A.pair) A.input ≠ 0 := by
  have hAmp := (mul_ne_zero_iff.mp (show
    cis (A.phase c a t s d x p z) * A.amplitude c D B j a u χ x p z ≠ 0 from hn)).2
  rw [SoftMarkExchange.amplitude] at hAmp
  obtain ⟨hProduct, hCart⟩ := mul_ne_zero_iff.mp hAmp
  obtain ⟨hArrows, hRate⟩ := mul_ne_zero_iff.mp hProduct
  obtain ⟨hWeighted, _⟩ := mul_ne_zero_iff.mp hArrows
  obtain ⟨hWeight, hSplit⟩ := mul_ne_zero_iff.mp hWeighted
  let k := A.row c a x p
  have hg : massShell k ∧ hardShiftMask c B (arguments k) ≠ 0 ∧ energy k ≤ c.mass ∧
      activeSample k z ∧ future (shifted c k A.emitter z.1) := by
    by_contra h
    apply hRate
    change softMarkRate c B a k A.emitter A.output A.spin z = 0
    simp only [softMarkRate, softMarkEntryFactor, ite_eq_right h, mul_zero]
  exact ⟨fun h => hWeight (by rw [h, Complex.ofReal_zero]), hSplit,
    ⟨hg.1, hg.2.1, hg.2.2.2.1⟩, hCart⟩

private theorem softMarkExchange_incident_dist {v w : Shell 3} {ε : ℝ}
    (hε : 0 ≤ ε) (h : dist v w ≤ ε) :
    dist (fastTreeIncident v) (fastTreeIncident w) ≤ 2*ε := by
  have hLeg := (dist_pi_le_iff hε).mp h
  apply (dist_pi_le_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hε)).mpr
  intro i
  fin_cases i
  · change dist (v 0 + v 1) (w 0 + w 1) ≤ 2*ε
    rw [dist_eq_norm, add_sub_add_comm]
    exact (norm_add_le _ _).trans (by
      simpa only [two_mul, ← dist_eq_norm] using add_le_add (hLeg 0) (hLeg 1))
  · exact (hLeg 2).trans (by linarith only [hε])

set_option maxHeartbeats 600000 in
/-- Divide the shift estimate by the hard scale and pass it to the incident pair. -/
theorem softMark_displacement (c : Constants) {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    {P Q : Set (Shell 2)} (hard : Hard P Q) (D : RareGapCut)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ (A : SoftMarkExchange) j t s d (u : Sector 2)
      (χ : Shell 1 × Shell 2 → ℝ) x p z,
      A.sample c D B j a t s d u χ x p z ≠ 0 →
      fastTreeIncident (A.source c a x p z) ∈ softMarkPairCut c P →
      dist (A.source c a x p z) (A.post x.2 p ∘ A.order) ≤ ε ∧
      dist (fastTreeIncident (A.source c a x p z))
        (fastTreeIncident (A.post x.2 p ∘ A.order)) ≤ 2*ε := by
  filter_upwards [self_mem_nhdsWithin, softMark_shift_location (c := c) hB hb hard D hstage hε]
    with a ha hLoc
  intro A j t s d u χ x p z hn hcut
  have ha₀ : 0 < a := ha
  obtain ⟨_, hSplit, hg, _⟩ := softMarkExchange_nonzero A c D B j a t s d u χ x p z hn
  let k := A.row c a x p
  let w := A.post x.2 p
  let v : Shell 3 := Fin.snoc (c.hbar⁻¹ • incoming c k A.emitter z.1 z.2) (a • w 2)
  let w' : Shell 3 := Fin.snoc (c.hbar⁻¹ • firstTwo k) (a • w 2)
  have hV : v ∘ A.order = a • A.source c a x p z := by
    funext l
    change (Fin.snoc (c.hbar⁻¹ • incoming c k A.emitter z.1 z.2) (a • w 2) : Shell 3)
        (A.order l) =
      a • (Fin.snoc (c.hbar⁻¹ • (a⁻¹ • incoming c k A.emitter z.1 z.2)) (w 2) : Shell 3)
        (A.order l)
    generalize A.order l = i
    cases i using Fin.lastCases with
    | last => rfl
    | cast i =>
      simp only [Fin.snoc_castSucc, Pi.smul_apply]
      rw [smul_comm a c.hbar⁻¹, smul_smul a a⁻¹, mul_inv_cancel₀ ha₀.ne', one_smul]
  have hRow : firstTwo k = a • (c.hbar • firstTwo w) := by
    change firstTwo (softShiftShell a (c.hbar • firstTwo w) _) = _
    rw [softShiftShell_apply]
    funext l
    fin_cases l <;> rfl
  have hRow' : c.hbar⁻¹ • firstTwo k = a • firstTwo w := by
    rw [hRow, smul_comm c.hbar⁻¹ a, smul_smul c.hbar⁻¹ c.hbar,
      inv_mul_cancel₀ c.quantum.ne', one_smul]
  have hW : w' = a • w := by
    simp only [w', hRow']
    funext l
    fin_cases l <;> rfl
  have hIncScale (y : Shell 3) : fastTreeIncident (a • y) = a • fastTreeIncident y := by
    funext l
    fin_cases l
    · exact (smul_add a (y 0) (y 1)).symm
    · rfl
  have hCutScaled : a⁻¹ • fastTreeIncident (v ∘ A.order) ∈ softMarkPairCut c P := by
    rw [hV, hIncScale, smul_smul, inv_mul_cancel₀ ha₀.ne', one_smul]
    exact hcut
  have hValue : A.split.value c D j 1 ((v ∘ A.order) 0,(v ∘ A.order) 1) ≠ 0 := by
    intro hz
    apply hSplit
    have hPair : a • ((A.source c a x p z) 0,(A.source c a x p z) 1) =
        ((v ∘ A.order) 0,(v ∘ A.order) 1) := by rw [hV]; rfl
    rw [SoftMarkArrow.scaled, hPair, hz, mul_zero]
  have hNear : dist v w' ≤ ε*a :=
    (hLoc j A.split A.order k (a • w 2) A.emitter z hg.1 hg.2.1 hg.2.2 hValue hCutScaled).2
  have hPos : 0 ≤ ε*a := mul_nonneg hε.le ha₀.le
  have hOrder : dist (v ∘ A.order) (w' ∘ A.order) ≤ ε*a :=
    (dist_pi_le_iff hPos).mpr fun l => (dist_pi_le_iff hPos).mp hNear (A.order l)
  have hComm : (a • w) ∘ A.order = a • (w ∘ A.order) := rfl
  rw [hV, hW, hComm, dist_smul₀, Real.norm_of_nonneg ha₀.le, mul_comm ε a] at hOrder
  have hDist : dist (A.source c a x p z) (w ∘ A.order) ≤ ε :=
    (mul_le_mul_iff_right₀ ha₀).mp hOrder
  exact ⟨hDist, softMarkExchange_incident_dist hε.le hDist⟩

set_option maxHeartbeats 1000000 in
/-- The phase has unit modulus, and the cutoff controls the two vertex rates and
the active row throughout the support of the crossed exchange. -/
theorem SoftMarkExchange.bounds (A : SoftMarkExchange) (c : Constants) (D : RareGapCut) {B : ℝ}
    (hB : 0 < B) (hb : B ≤ c.mass/2) {P Q : Set (Shell 2)} (hard : Hard P Q)
    {F : Set (Sector 2)} (hf : SmoothPackets c F P) {r R : ℝ} (G : SoftMarkCutoff c P Q r R)
    (hstage : ∀ n : ℕ, (3 : ℝ) ≤ D.stage ((2 : ℝ) ^ (D.first + n)) ∧
      (D.stage ((2 : ℝ) ^ (D.first + n)) : ℝ) ≤ 1 + Real.log (1 + (2 : ℝ) ^ (D.first + n)))
    (hc : SoftMarkCrossed A.slots A.order) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ j t s d u, u ∈ F →
      ∀ x p z, let f := A.sample c D B j a t s d u G.weight x p z
        ‖f‖ ≤ C ∧ (f ≠ 0 →
          ‖x‖ ≤ G.M ∧ ‖p‖ ≤ G.M ∧ ‖direction (A.row c a x p)‖ = 1 ∧
            activeSample (A.row c a x p) z) := by
  let ε := min (G.ε/2) (G.δ/2)
  have hε : 0 < ε := lt_min (half_pos G.margin) (half_pos G.lower)
  have hεδ : ε ≤ G.δ/2 := min_le_right _ _
  have hεG : 2*ε ≤ G.ε := by
    have h := min_le_left (G.ε/2) (G.δ/2)
    linarith only [h]
  obtain ⟨V, hV, hVertex⟩ :=
    SoftMarkArrow.port c D (half_pos G.lower) (mul_pos two_pos G.upper)
  obtain ⟨K, hK, hRate⟩ := softMarkRate_bound c hB hb
    (mul_pos c.quantum G.lower) (mul_pos c.quantum G.upper)
  obtain ⟨U, hU, hIncident⟩ := softMark_incident_bound hard hf
  refine ⟨V*V*K*U, ?_⟩
  have hReserve : 0 ≤ V*V*K*U := mul_nonneg (mul_nonneg (mul_nonneg hV hV) hK) hU
  have hIdentity : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hIdentity.eventually_le_const (zero_lt_one : (0:ℝ) < 1),
    softMark_displacement c hB hb hard D hstage hε] with a ha ha₁ hDisp
  intro j t s d u hu x p z
  dsimp only
  by_cases hn : A.sample c D B j a t s d u G.weight x p z = 0
  · rw [hn, norm_zero]
    exact ⟨hReserve, fun h => (h rfl).elim⟩
  have ha₀ : 0 < a := ha
  obtain ⟨hWeight, _, hg, hCart⟩ :=
    softMarkExchange_nonzero A c D B j a t s d u G.weight x p z hn
  let v := A.source c a x p z
  let w := A.post x.2 p
  let k := A.row c a x p
  have hInput := softMark_incident_mem hard.1 hf hu hCart
  have hMove := hDisp A j t s d u G.weight x p z hn hInput
  have hCrossed : fastTreeIncident (w ∘ A.order) = softMarkInput true x.2 p := (hc x.2 p).1
  have hNear : dist (fastTreeIncident v) (softMarkInput true x.2 p) ≤ G.ε := by
    rw [← hCrossed]
    exact hMove.2.trans hεG
  have hCross := G.cross hWeight hInput hNear
  have hBand := G.band hWeight
  have hδM : G.δ ≤ G.M := hBand.1.1.trans hBand.1.2
  have hεM : ε ≤ G.M := hεδ.trans ((half_le_self G.lower.le).trans hδM)
  have hPost (i : Fin 3) : ‖w i‖ ∈ Icc G.δ G.M := by
    change ‖fastTreeDaughters x.2 p (A.slots i)‖ ∈ _
    generalize A.slots i = l
    fin_cases l
    · exact hCross.1
    · exact hCross.2.1
    · exact hBand.2 1
  have hCoord := (dist_pi_le_iff hε.le).mp hMove.1
  have hSource (i : Fin 3) : ‖v i‖ ∈ Icc (G.δ/2) (2*G.M) := by
    have hLegDist : dist (v i) (w (A.order i)) ≤ ε := hCoord i
    rw [dist_eq_norm] at hLegDist
    have hDiff := abs_le.mp ((abs_norm_sub_norm_le (v i) (w (A.order i))).trans hLegDist)
    have hLeg := hPost (A.order i)
    exact ⟨by linarith only [hDiff.1, hLeg.1, hεδ],
      by linarith only [hDiff.2, hLeg.2, hεM]⟩
  have widen {b : ℝ} (hb : b ∈ Icc G.δ G.M) : b ∈ Icc (G.δ/2) (2*G.M) :=
    ⟨(half_le_self G.lower.le).trans hb.1, hb.2.trans (by linarith only [G.upper])⟩
  have hX : ‖A.split.scaled c D j a (v 0,v 1)‖ ≤ V :=
    hVertex A.split j ha₀ _ (hSource 0) (hSource 1) (widen (hCross.2.2 0))
  have hTurn : ‖(softMarkTurn A.turn x.2 p).1‖ ∈ Icc (G.δ/2) (2*G.M) ∧
      ‖(softMarkTurn A.turn x.2 p).2‖ ∈ Icc (G.δ/2) (2*G.M) := by
    cases h : A.turn
    · simpa only [softMarkTurn, h, Bool.false_eq_true, ite_false] using
        And.intro (widen hCross.1) (widen hCross.2.1)
    · simpa only [softMarkTurn, h, ite_true, sub_sub_cancel] using
        And.intro (widen hCross.2.1) (widen hCross.1)
  have hTurnSum : (softMarkTurn A.turn x.2 p).1 + (softMarkTurn A.turn x.2 p).2 = x.2 0 := by
    simp only [softMarkTurn, add_sub_cancel]
  have hY : ‖A.join.scaled c D j a (softMarkTurn A.turn x.2 p)‖ ≤ V :=
    hVertex A.join j ha₀ _ hTurn.1 hTurn.2 (by rw [hTurnSum]; exact widen (hBand.2 0))
  have physical {y : Space3} (hy : ‖y‖ ∈ Icc G.δ G.M) :
      ‖c.hbar • y‖ ∈ Icc (c.hbar*G.δ) (c.hbar*G.M) := by
    rw [norm_smul, Real.norm_of_nonneg c.quantum.le]
    exact ⟨mul_le_mul_of_nonneg_left hy.1 c.quantum.le, mul_le_mul_of_nonneg_left hy.2 c.quantum.le⟩
  have hPhysical (i : Fin 2) : ‖(c.hbar • firstTwo w) i‖ ∈ Icc (c.hbar*G.δ) (c.hbar*G.M) := by
    fin_cases i
    · exact physical (hPost 0)
    · exact physical (hPost 1)
  have hKbound : ‖softMarkRate c B a k A.emitter A.output A.spin z‖ ≤ K :=
    hRate a ⟨ha₀, ha₁⟩ (c.hbar • firstTwo w) hPhysical (c.hbar • x.1 0) (physical hBand.1)
      A.emitter A.output A.spin z
  have hUbound : ‖cartesian c u (fastTreeIncident v ∘ A.pair) A.input‖ ≤ U :=
    hIncident u hu _ _
  have hWeightBound : ‖(G.weight x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (G.bound x).1]
    exact (G.bound x).2
  have hPhase (b : ℝ) : ‖cis b‖ = 1 := by simp [cis, Complex.norm_exp]
  refine ⟨?_, fun _ => ⟨?_, hCross.1.2, ?_, hg.2.2⟩⟩
  · rw [SoftMarkExchange.sample, SoftMarkExchange.amplitude]
    simp only [norm_mul, hPhase, one_mul]
    have hFirst := mul_le_mul hWeightBound hX (norm_nonneg _) zero_le_one
    rw [one_mul] at hFirst
    have hSecond := mul_le_mul hFirst hY (norm_nonneg _) hV
    have hThird := mul_le_mul hSecond hKbound (norm_nonneg _) (mul_nonneg hV hV)
    exact mul_le_mul hThird hUbound (norm_nonneg _) (mul_nonneg (mul_nonneg hV hV) hK)
  · rw [Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg G.upper.le).mpr ?_,
      (pi_norm_le_iff_of_nonneg G.upper.le).mpr fun i => (hBand.2 i).2⟩
    intro i
    fin_cases i
    exact hBand.1.2
  · exact (hardShiftMask_geometry c hB hb k hg.1 hg.2.1).1.2.2.1

end QG.Scalar.Scattering
