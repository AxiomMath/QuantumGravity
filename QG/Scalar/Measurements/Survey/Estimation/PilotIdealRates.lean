import QG.Scalar.Measurements.Survey.Estimation.PilotIdealScale
import QG.Scalar.Measurements.Survey.Estimation.PilotIdealScaleReadout
import QG.Scalar.Measurements.Survey.Estimation.PilotConditionalMomentRates

/-! The three refinement rates under the ordinary ideal pilot law. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open QG.Scalar.Laboratory.PilotChordInverse (divisor leftArm rightArm)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private theorem pilot_ideal_pair_factor_le {N : ℕ} {L C : ℝ} {T : PilotPlan w P N L C}
    {S : History → Tangent} (Q : PilotFitSecants S T) (l : Fin 3) (p : ℕ)
    {s g : ℝ} (hs : 0 < s) (hg : 0 < g) (hLower : s * g ≤ Q.lower l) :
    pilotPairMomentFactor Q l p * g ^ p ≤
      2 * ((2 / s) ^ p * (2 : ℝ) ^ (p-1)) := by
  have hTwo : (2 / Q.lower l) * g ≤ 2 / s := by
    calc
      _ = (2 * g) / Q.lower l := by ring
      _ ≤ (2 * g) / (s * g) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hs hg) hLower
      _ = _ := by rw [mul_div_mul_right _ _ hg.ne']
  calc
    _ = 2 * (((2 / Q.lower l) * g) ^ p * (2 : ℝ) ^ (p-1)) := by
      rw [pilotPairMomentFactor, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity [Q.lower_pos l]) hTwo p)
        (by positivity)) (by norm_num)

/-- The ideal law on the original public records attains all three
parameter moment rates. The constants are fixed before the scale,
plan, member, sectors and prefix-dependent impulse are chosen. The mesh
and success parameter and the miss bound are supplied after the
rim and grazing noise constants are chosen. -/
theorem pilot_ideal_refinement_moments_miss (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hs : tsupport f ⊆ Set.Ioo 0 1) (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0)
    {m sR sG pR pG δ kR kG : ℝ}
    (hm : 0 ≤ m) (hsR : 0 < sR) (hsG : 0 < sG)
    (hpR : 0 < pR) (hpG : 0 < pG) (hδ : 0 < δ) (hkR : 0 ≤ kR) (hkG : 0 ≤ kG) :
    ∃ R G : ℕ → ℝ, (∀ p, 0 ≤ R p ∧ 0 ≤ G p) ∧
      ∀ {N : ℕ} {L C : ℝ}, 0 < N →
      ∀ {a z γ : ℝ}, 0 < a → 0 < z → γ ≤ 19/8 →
      z * pilotDecay N γ ≤ a * pilotDecay N (9/4) →
      ∀ (T : PilotPlan w P N L C) (S : History → Tangent) (β : P.box)
        (V : Sectors x.H), x.F = V.fock c.hbar →
      ∀ (d : Fin 6 → Record → Amp) (henabled : ∀ i r, T.authorized i r)
        (Q : PilotFitSecants S T) {ε : ℝ}, Calibrated S T ε →
      pilotDecay N 5 ≤ a * pilotDecay N (9/4) →
      (∀ l : Fin 3, 0 < l.val → 2 * (a * pilotDecay N (9/4)) ≤ 1/(C*T.K (leftArm l))) →
      (∀ l, (Q.upper l+1)/Q.lower l ≤ m) →
      sR ≤ Q.lower 0 → (∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ Q.lower l) →
      (∀ i (r : ↥(histories T i.val)), (T.arms i r.val).sample = f ∧ Amplitude (d i r.val)) →
      (∀ i, i = leftArm 0 ∨ i = rightArm 0 → ∀ r : ↥(histories T i.val),
        pR * pilotDecay N (-(35/12)) ≤ ((T.arms i r.val).P : ℝ) ∧
          δ * pilotDecay N (1/24) ≤ |divisor T r.val i| ∧
          normAmp (d i r.val) ≤ kR * pilotDecay N 2) →
      (∀ l : Fin 3, 0 < l.val → ∀ i, i = leftArm l ∨ i = rightArm l →
        ∀ r : ↥(histories T i.val),
        pG * pilotDecay N (-(7/4)) ≤ ((T.arms i r.val).P : ℝ) ∧
          (refinementSuccess T β a l r.val → normAmp (d i r.val) ≤ kG *
            (pilotDecay N (-(9/4)) * refinementError T (previousFit l) β r.val + pilotDecay N 2))) →
      let weight := pilotCyclicWeight (pilotIdealKernel T S β V d henabled)
      let B₀ := rimMomentConstant m 1 R
      let B₁ := grazingMomentConstant m 1 (2*P.radius) z G B₀
      let B₂ := grazingMomentConstant m 1 (2*P.radius) z G B₁
      ∀ p, 0 < p →
        recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
        recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
        recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p := by
  choose B hB hMoment using fun p => pilot_ideal_kernel_moment_all (w := w) (P := P) f hf hs hne p
  let rScale := (pR⁻¹ + kR * (Real.sqrt pR)⁻¹) / δ
  let gScale := pG⁻¹ + kG * (Real.sqrt pG)⁻¹
  let rStep (p : ℕ) := B p * rScale ^ p
  let gStep (p : ℕ) := B p * gScale ^ p
  let R (p : ℕ) := (2 * ((2/sR)^p * (2 : ℝ)^(p-1))) * rStep p
  let G (p : ℕ) := (2 * ((2/sG)^p * (2 : ℝ)^(p-1))) * (gStep p * (2 : ℝ)^(p-1))
  have hrStep (p : ℕ) : 0 ≤ rStep p := by dsimp only [rStep, rScale]; positivity [hB p]
  have hgStep (p : ℕ) : 0 ≤ gStep p := by dsimp only [gStep, gScale]; positivity [hB p]
  have hR (p : ℕ) : 0 ≤ R p := by dsimp only [R]; positivity [hrStep p]
  have hG (p : ℕ) : 0 ≤ G p := by dsimp only [G]; positivity [hgStep p]
  refine ⟨R, G, fun p => ⟨hR p, hG p⟩, ?_⟩
  intro N L C hN a z γ ha hz hγ hmiss T S β V hF d henabled Q ε cal hMeshRoom hRadius hMeshCap hLowerR hLowerG hSample
    hRim hGrazing
  let W := pilotIdealKernel T S β V d henabled
  let g := pilotDecay N (-(9/4))
  have hg : 0 < g := pilotDecay_pos hN _
  have hRimStep (p : ℕ) : PilotStepChordBound W S β 0 p (fun _ => True)
      (fun _ => rStep p * (pilotDecay N (23/8))^p) := by
    intro i hi r _
    obtain ⟨hn, hDiv, hd⟩ := hRim i hi r
    have hScale := pilot_ideal_rim_scale hN hpR hδ hkR hn hDiv hd
    refine (hMoment p T S β V hF d henabled i r (hSample i r).1 (hSample i r).2).trans ?_
    dsimp only [rStep]
    rw [mul_assoc (B p), ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (hB p)
    apply pow_le_pow_left₀ _ hScale
    exact div_nonneg (add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (abs_nonneg _)
  have hGrazingStep (l : Fin 3) (hl : 0 < l.val) (p : ℕ) :
      PilotStepChordBound W S β l p (refinementSuccess T β a l)
        (fun r => (gStep p * g^p) * (pilotDecay N 4 +
          pilotDecay N (7/8) * refinementError T (previousFit l) β r)^p) := by
    intro i hi r hr
    obtain ⟨hn, hd⟩ := hGrazing l hl i hi r
    have hi₂ : ¬ i.val < 2 := by
      rcases hi with rfl | rfl
      · change ¬ 2*l.val < 2
        omega
      · change ¬ 2*l.val+1 < 2
        omega
    have hDiv : |divisor T r.val i| = 1 := by simp [divisor, hi₂]
    have hScale := pilot_ideal_grazing_scale hN hpG hkG
      (refinementError_nonneg T (previousFit l) β r.val) hn (hd hr)
    refine (hMoment p T S β V hF d henabled i r (hSample i r).1 (hSample i r).2).trans ?_
    dsimp only [gStep]
    rw [hDiv, div_one, mul_assoc (B p * gScale^p), mul_assoc (B p), ← mul_pow, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ (hB p)
    apply pow_le_pow_left₀ _ hScale
    exact add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine pilot_refinement_moments_miss Q cal henabled hN β (pilotCyclicWeight W)
    (pilot_prefixWeight_nonneg W 6) ha hm zero_le_one (pilot_cyclic_normalized W).le
    hMeshRoom hRadius hMeshCap hz hγ hmiss R (fun _ => G) (fun p _ => hR p) (fun _ p _ => hG p) ?_ ?_
  · intro p _
    refine (pilot_conditional_rim_moment W Q β p (rStep p) (hRimStep p)).trans ?_
    have hPair := pilot_ideal_pair_factor_le Q 0 p hsR (g := 1) zero_lt_one
      (by simpa only [mul_one] using hLowerR)
    rw [one_pow, mul_one] at hPair
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPair (hrStep p))
      (pow_nonneg (pilotDecay_pos hN _).le _)
  · intro l hl p _
    let Bp := (gStep p * g^p) * (2 : ℝ)^(p-1)
    have hBp : 0 ≤ Bp := by dsimp only [Bp]; positivity [hgStep p]
    have hStep := pilot_grazing_step_split W β hN l p a (gStep p * g^p)
      (by positivity [hgStep p]) (hGrazingStep l hl p)
    refine (pilot_conditional_grazing_moment W Q β hN hl p a Bp hBp hStep).trans ?_
    rw [one_mul]
    have hPair := pilot_ideal_pair_factor_le Q l p hsG hg (hLowerG l hl)
    have hCoefficient : pilotPairMomentFactor Q l p * Bp ≤ G p := by
      calc
        _ = (pilotPairMomentFactor Q l p * g^p) * (gStep p * (2 : ℝ)^(p-1)) := by
          dsimp only [Bp]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPair (by positivity [hgStep p])
    have hPrevious : 0 ≤ recordMoment T.records (pilotCyclicWeight W)
        (refinementError T (previousFit l) β) p := by
      unfold recordMoment
      exact Finset.sum_nonneg fun r hr =>
        mul_nonneg (pilot_prefixWeight_nonneg W 6 r hr)
          (pow_nonneg (refinementError_nonneg T (previousFit l) β r) _)
    exact mul_le_mul_of_nonneg_right hCoefficient (add_nonneg
      (pow_nonneg (pilotDecay_pos hN 4).le _)
      (mul_nonneg (pow_nonneg (pilotDecay_pos hN (7/8)).le _) hPrevious))

/-- The ideal moment rates using the calibration threshold for the miss bound. -/
theorem pilot_ideal_refinement_moments (f : ℝ → ℝ) (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hs : tsupport f ⊆ Set.Ioo 0 1) (hne : ∃ t ∈ Set.Ioo (0 : ℝ) 1, f t ≠ 0)
    {a m sR sG pR pG δ kR kG : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (hsR : 0 < sR) (hsG : 0 < sG)
    (hpR : 0 < pR) (hpG : 0 < pG) (hδ : 0 < δ) (hkR : 0 ≤ kR) (hkG : 0 ≤ kG) :
    ∃ R G : ℕ → ℝ, (∀ p, 0 ≤ R p ∧ 0 ≤ G p) ∧
      ∀ {N : ℕ} {L C : ℝ}, 0 < N →
      ∀ (T : PilotPlan w P N L C) (S : History → Tangent) (β : P.box)
        (V : Sectors x.H), x.F = V.fock c.hbar →
      ∀ (d : Fin 6 → Record → Amp) (henabled : ∀ i r, T.authorized i r)
        (Q : PilotFitSecants S T) {ε : ℝ}, Calibrated S T ε →
      pilotDecay N 5 ≤ a * pilotDecay N (9/4) →
      (∀ l : Fin 3, 0 < l.val → 2 * (a * pilotDecay N (9/4)) ≤ 1/(C*T.K (leftArm l))) →
      (∀ l, (Q.upper l+1)/Q.lower l ≤ m) →
      sR ≤ Q.lower 0 → (∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ Q.lower l) →
      (∀ i (r : ↥(histories T i.val)), (T.arms i r.val).sample = f ∧ Amplitude (d i r.val)) →
      (∀ i, i = leftArm 0 ∨ i = rightArm 0 → ∀ r : ↥(histories T i.val),
        pR * pilotDecay N (-(35/12)) ≤ ((T.arms i r.val).P : ℝ) ∧
          δ * pilotDecay N (1/24) ≤ |divisor T r.val i| ∧
          normAmp (d i r.val) ≤ kR * pilotDecay N 2) →
      (∀ l : Fin 3, 0 < l.val → ∀ i, i = leftArm l ∨ i = rightArm l →
        ∀ r : ↥(histories T i.val),
        pG * pilotDecay N (-(7/4)) ≤ ((T.arms i r.val).P : ℝ) ∧
          (refinementSuccess T β a l r.val → normAmp (d i r.val) ≤ kG *
            (pilotDecay N (-(9/4)) * refinementError T (previousFit l) β r.val + pilotDecay N 2))) →
      let weight := pilotCyclicWeight (pilotIdealKernel T S β V d henabled)
      let B₀ := rimMomentConstant m 1 R
      let B₁ := grazingMomentConstant m 1 (2*P.radius) a G B₀
      let B₂ := grazingMomentConstant m 1 (2*P.radius) a G B₁
      ∀ p, 0 < p →
        recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
        recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
        recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p := by
  obtain ⟨R, G, hRG, h⟩ := pilot_ideal_refinement_moments_miss (w := w) (P := P) f hf hs hne
    hm hsR hsG hpR hpG hδ hkR hkG
  refine ⟨R, G, hRG, ?_⟩
  intro N L C hN
  exact h (N := N) (L := L) (C := C) (a := a) (z := a) (γ := 9/4) hN ha ha (by norm_num) le_rfl

/-- A unit miss amplitude at exponent `19/8` eventually fits any positive success amplitude. -/
theorem pilotDecay_miss_eventually {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, pilotDecay N (19/8) ≤ a * pilotDecay N (9/4) := by
  have hLimit : Tendsto (fun N : ℕ => pilotDecay N (1/8)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLimit.eventually_lt_const ha, eventually_gt_atTop (0 : ℕ)] with N hSmall hN
  calc
    pilotDecay N (19/8) = pilotDecay N (1/8) * pilotDecay N (9/4) := by
      rw [pilotDecay_mul hN]
      norm_num
    _ ≤ a * pilotDecay N (9/4) := mul_le_mul_of_nonneg_right hSmall.le (pilotDecay_pos hN _).le

end QG.Scalar.Measurements.Stations
