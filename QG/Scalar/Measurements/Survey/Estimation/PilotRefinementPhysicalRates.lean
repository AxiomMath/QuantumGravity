import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementMoments

/-! Normalize the supplied physical chord moments in the literal fit units. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.PilotChordInverse (leftArm)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {S : History → Tangent} {T : PilotPlan w P N L C}

private theorem pilotDecay_inv (hN : 0 < N) (α : ℝ) : 1 / pilotDecay N (-α) = pilotDecay N α := by
  have hZero : pilotDecay N 0 = 1 := by simp [pilotDecay]
  simpa only [hZero, zero_sub, neg_neg] using pilotDecay_div hN 0 (-α)

private theorem pilotDecay_sqrt (α : ℝ) : Real.sqrt (pilotDecay N α) = pilotDecay N (α/2) := by
  unfold pilotDecay
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

/-- The rounded rim count lower bound and the `z^48` impulse bound put
both contributions to the divided chord at rate `23/8` or faster. -/
theorem rim_readout_scale (hN : 0 < N) {A nlevels : ℝ} (hA : 0 < A)
    (hCount : A * pilotDecay N (-(35/12)) ≤ nlevels) :
    let z := pilotDecay N (1/24)
    1/(nlevels*z) + z^47/Real.sqrt nlevels ≤
      (1/A + 1/Real.sqrt A) * pilotDecay N (23/8) := by
  let z := pilotDecay N (1/24)
  have hz : 0 < z := pilotDecay_pos hN _
  have hGrow : 0 < pilotDecay N (-(35/12)) := pilotDecay_pos hN _
  have hA' : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have h₁ : 1/(nlevels*z) ≤ (1/A) * pilotDecay N (23/8) := by
    calc
      _ ≤ 1/((A*pilotDecay N (-(35/12)))*z) :=
        div_le_div_of_nonneg_left zero_le_one (mul_pos (mul_pos hA hGrow) hz)
          (mul_le_mul_of_nonneg_right hCount hz.le)
      _ = 1/(A*pilotDecay N (-(23/8))) := by
        rw [mul_assoc, show pilotDecay N (-(35/12))*z = pilotDecay N (-(23/8)) by
          rw [show z = pilotDecay N (1/24) from rfl, pilotDecay_mul hN]
          norm_num]
      _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv, ← one_div (pilotDecay N (-(23/8))), pilotDecay_inv hN]
  have h₂ : z^47/Real.sqrt nlevels ≤ (1/Real.sqrt A) * pilotDecay N (23/8) := by
    calc
      _ ≤ z^47 / Real.sqrt (A*pilotDecay N (-(35/12))) :=
        div_le_div_of_nonneg_left (pow_nonneg hz.le _) (Real.sqrt_pos.2 (mul_pos hA hGrow))
          (Real.sqrt_le_sqrt hCount)
      _ = (1/Real.sqrt A) * pilotDecay N (41/12) := by
        rw [Real.sqrt_mul hA.le, pilotDecay_sqrt]
        have hNumerator : z^47 = pilotDecay N (47/24) := by dsimp [z]; rw [pilotDecay_pow]; norm_num
        rw [hNumerator, show (-(35/12 : ℝ))/2 = -(35/24) by norm_num]
        rw [show pilotDecay N (41/12) = pilotDecay N (47/24) / pilotDecay N (-(35/24)) by
          rw [pilotDecay_div hN]; norm_num]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pilotDecay_antitone hN (by norm_num)) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Transfer the supplied divided rim chord moment to the fitter's
normalized noise at exponent `23/8`. -/
theorem rim_normalized_moment (Q : PilotFitSecants S T) (hN : 0 < N) (β : P.box)
    (weight : Record → ℝ) (hWeight : ∀ r ∈ T.records, 0 ≤ weight r)
    {s A B M nlevels : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 < B) (hM : 0 ≤ M)
    (hLower : s ≤ Q.lower 0) (hCount : B * pilotDecay N (-(35/12)) ≤ nlevels) (p : ℕ)
    (hRaw : let z := pilotDecay N (1/24)
      recordMoment T.records weight (refinementChord S T 0 β) p ≤
        A * (M * (1/(nlevels*z) + z^47/Real.sqrt nlevels)^p)) :
    recordMoment T.records weight (refinementNoise Q 0 β) p ≤
      ((2/s)^p * A * M * (1/B + 1/Real.sqrt B)^p) * (pilotDecay N (23/8))^p := by
  let z := pilotDecay N (1/24)
  let f := refinementChord S T 0 β
  have hCountPos : 0 < nlevels := (mul_pos hB (pilotDecay_pos hN _)).trans_le hCount
  have hRaw₀ : 0 ≤ 1/(nlevels*z) + z^47/Real.sqrt nlevels := by
    have hz : 0 < z := pilotDecay_pos hN _
    positivity
  have hFactor := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) hs hLower
  have hUnit r (_ : r ∈ T.records) (_ : True) : 0 ≤ refinementNoise Q 0 β r :=
    mul_nonneg (div_nonneg (by norm_num) (Q.lower_pos 0).le) (refinementChord_nonneg S T 0 β r)
  have hNoise r (_ : r ∈ T.records) (_ : True) : refinementNoise Q 0 β r ≤ (2/s)*f r :=
    mul_le_mul_of_nonneg_right hFactor (refinementChord_nonneg S T 0 β r)
  rw [← recordMomentOn_true]
  calc
    _ ≤ recordMomentOn T.records weight (fun _ => True) (fun r => (2/s)*f r) p :=
      recordMomentOn_le _ _ _ hWeight hUnit hNoise p
    _ = (2/s)^p * recordMoment T.records weight f p := by rw [recordMomentOn_scale, recordMomentOn_true]
    _ ≤ (2/s)^p * (A * (M * (1/(nlevels*z) + z^47/Real.sqrt nlevels)^p)) :=
      mul_le_mul_of_nonneg_left hRaw (by positivity)
    _ ≤ (2/s)^p * (A * (M * ((1/B + 1/Real.sqrt B) * pilotDecay N (23/8))^p)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hA
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRaw₀ (rim_readout_scale hN hB hCount) p) hM
    _ = _ := by rw [mul_pow]; ring

/-- Transfer the physical success-restricted grazing chord moment to the
actual normalized noise. The two factors in the raw estimate are
`N⁻⁷⁄⁴` and `N⁹⁄⁴ N⁻⁷⁄⁸` times the previous parameter error. -/
theorem grazing_normalized_moment (Q : PilotFitSecants S T) (hN : 0 < N) (l : Fin 3)
    (β : P.box) (weight : Record → ℝ) (good : Record → Prop) (previous : Record → ℝ)
    (hWeight : ∀ r ∈ T.records, 0 ≤ weight r) {s A M : ℝ} (hs : 0 < s)
    (hLower : s * pilotDecay N (-(9/4)) ≤ Q.lower l) (p : ℕ)
    (hRaw : recordMomentOn T.records weight good (refinementChord S T l β) p ≤ A *
      (M * (pilotDecay N (7/4))^p + (pilotDecay N (-(9/4)) * pilotDecay N (7/8))^p *
        recordMoment T.records weight previous p)) :
    recordMomentOn T.records weight good (refinementNoise Q l β) p ≤
      (((2/s)^p)*A) * (M * (pilotDecay N 4)^p + (pilotDecay N (7/8))^p *
        recordMoment T.records weight previous p) := by
  let d := (2/s) * pilotDecay N (9/4)
  have hd : 0 ≤ d := mul_nonneg (by positivity) (pilotDecay_pos hN _).le
  have hGrowth : 0 < pilotDecay N (-(9/4)) := pilotDecay_pos hN _
  have hFactor : 2 / Q.lower l ≤ d := by
    calc
      _ ≤ 2 / (s * pilotDecay N (-(9/4))) :=
        div_le_div_of_nonneg_left (by norm_num) (mul_pos hs hGrowth) hLower
      _ = _ := by
        dsimp only [d]
        rw [div_mul_eq_div_div, div_eq_mul_inv, ← one_div (pilotDecay N (-(9/4))), pilotDecay_inv hN]
  have hNoise : ∀ r ∈ T.records, good r → refinementNoise Q l β r ≤ d * refinementChord S T l β r :=
    fun r _ _ => mul_le_mul_of_nonneg_right hFactor (refinementChord_nonneg S T l β r)
  have hn : ∀ r ∈ T.records, good r → 0 ≤ refinementNoise Q l β r := fun r _ _ =>
    mul_nonneg (div_nonneg (by norm_num) (Q.lower_pos l).le) (refinementChord_nonneg S T l β r)
  have hRead : (pilotDecay N (9/4))^p * (pilotDecay N (7/4))^p = (pilotDecay N 4)^p := by
    rw [← mul_pow, pilotDecay_mul hN]
    norm_num
  have hImpulse : (pilotDecay N (9/4))^p * (pilotDecay N (-(9/4)) * pilotDecay N (7/8))^p =
      (pilotDecay N (7/8))^p := by
    rw [← mul_pow, ← mul_assoc, pilotDecay_mul hN]
    simp [pilotDecay]
  calc
    _ ≤ recordMomentOn T.records weight good (fun r => d * refinementChord S T l β r) p :=
      recordMomentOn_le _ _ _ hWeight hn hNoise p
    _ = d^p * recordMomentOn T.records weight good (refinementChord S T l β) p :=
      recordMomentOn_scale _ _ _ _ _ _
    _ ≤ d^p * (A * (M * (pilotDecay N (7/4))^p +
        (pilotDecay N (-(9/4)) * pilotDecay N (7/8))^p * recordMoment T.records weight previous p)) :=
      mul_le_mul_of_nonneg_left hRaw (pow_nonneg hd p)
    _ = (((2/s)^p)*A) * (M * ((pilotDecay N (9/4))^p * (pilotDecay N (7/4))^p) +
        ((pilotDecay N (9/4))^p * (pilotDecay N (-(9/4)) * pilotDecay N (7/8))^p) *
          recordMoment T.records weight previous p) := by
      dsimp only [d]
      rw [mul_pow]
      ring
    _ = _ := by rw [hRead, hImpulse]

/-- Separate the physical chord moment estimates from the fitted parameter
rates. The constants depend only on the supplied physical constants, the
mass bound, the radius prefactor and the prior diameter. -/
theorem pilot_refinement_of_physical_moments (Q : PilotFitSecants S T) {ε : ℝ} (cal : Calibrated S T ε)
    (hAuth : ∀ i r, T.authorized i r) (hN : 0 < N) (β : P.box) (weight : Record → ℝ)
    (hWeight : ∀ r ∈ T.records, 0 ≤ weight r) {a m M sR sG B nlevels : ℝ}
    (ha : 0 < a) (hm : 0 ≤ m) (hM : 0 ≤ M) (hsR : 0 < sR) (hsG : 0 < sG) (hB : 0 < B)
    (hMass : (∑ r ∈ T.records, weight r) ≤ M)
    (hMeshRoom : pilotDecay N 5 ≤ a * pilotDecay N (9/4))
    (hRadius : ∀ l : Fin 3, 0 < l.val → 2 * (a * pilotDecay N (9/4)) ≤ 1/(C*T.K (leftArm l)))
    (hMeshCap : ∀ l, (Q.upper l+1)/Q.lower l ≤ m)
    (hLowerR : sR ≤ Q.lower 0) (hLowerG : ∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ Q.lower l)
    (hCount : B * pilotDecay N (-(35/12)) ≤ nlevels) (AR : ℕ → ℝ) (AG : Fin 3 → ℕ → ℝ)
    (hAR : ∀ p, 0 < p → 0 ≤ AR p) (hAG : ∀ l p, 0 < p → 0 ≤ AG l p)
    (hRim : ∀ p, 0 < p → let z := pilotDecay N (1/24)
      recordMoment T.records weight (refinementChord S T 0 β) p ≤
        AR p * (M * (1/(nlevels*z) + z^47/Real.sqrt nlevels)^p))
    (hGrazing : ∀ l : Fin 3, 0 < l.val → ∀ p, 0 < p →
      recordMomentOn T.records weight (refinementSuccess T β a l) (refinementChord S T l β) p ≤ AG l p *
        (M * (pilotDecay N (7/4))^p + (pilotDecay N (-(9/4)) * pilotDecay N (7/8))^p *
          recordMoment T.records weight (refinementError T (previousFit l) β) p)) :
    let R p := (2/sR)^p * AR p * M * (1/B + 1/Real.sqrt B)^p
    let G (l : Fin 3) p := (2/sG)^p * AG l p
    let B₀ := rimMomentConstant m M R
    let B₁ := grazingMomentConstant m M (2*P.radius) a (G 1) B₀
    let B₂ := grazingMomentConstant m M (2*P.radius) a (G 2) B₁
    ∀ p, 0 < p →
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p := by
  let R p := (2/sR)^p * AR p * M * (1/B + 1/Real.sqrt B)^p
  let G (l : Fin 3) p := (2/sG)^p * AG l p
  refine pilot_refinement_moments Q cal hAuth hN β weight hWeight ha hm hM hMass
    hMeshRoom hRadius hMeshCap R G ?_ ?_ ?_ ?_
  · intro p hp
    dsimp only [R]
    positivity [hAR p hp]
  · intro l p hp
    dsimp only [G]
    positivity [hAG l p hp]
  · exact fun p hp => rim_normalized_moment Q hN β weight hWeight hsR (hAR p hp) hB hM
      hLowerR hCount p (hRim p hp)
  · exact fun l hl p hp => grazing_normalized_moment Q hN l β weight (refinementSuccess T β a l)
      (refinementError T (previousFit l) β) hWeight hsG (hLowerG l hl) p (hGrazing l hl p hp)

end QG.Scalar.Measurements.Stations
