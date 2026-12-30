import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates
import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementFits

/-! Iterating the three fitted moments on one finite record weight law. -/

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

def refinementNoise (Q : PilotFitSecants S T) (l : Fin 3) (β : P.box) (r : Record) : ℝ :=
  2 / Q.lower l * refinementChord S T l β r

def refinementMesh (Q : PilotFitSecants S T) (l : Fin 3) : ℝ :=
  (Q.upper l+1) / Q.lower l * pilotDecay N 5

def previousFit (l : Fin 3) : Fin 3 := ⟨l.val-1, by omega⟩

def refinementSuccess (T : PilotPlan w P N L C) (β : P.box) (a : ℝ) (l : Fin 3) (r : Record) : Prop :=
  refinementError T (previousFit l) β r ≤ a * pilotDecay N (9/4)

private theorem refinementNoise_nonneg (Q : PilotFitSecants S T) (l : Fin 3) (β : P.box) (r : Record) :
    0 ≤ refinementNoise Q l β r :=
  mul_nonneg (div_nonneg (by norm_num) (Q.lower_pos l).le) (refinementChord_nonneg S T l β r)

private theorem refinementMesh_nonneg (Q : PilotFitSecants S T) (hN : 0 < N) (l : Fin 3) :
    0 ≤ refinementMesh Q l :=
  mul_nonneg (div_nonneg (by linarith [Q.upper_nonneg l]) (Q.lower_pos l).le) (pilotDecay_pos hN _).le

private theorem normalized_error_bound (Q : PilotFitSecants S T) (l : Fin 3) (β : P.box) (r : Record)
    (h : Q.lower l * refinementError T l β r ≤
      2 * refinementChord S T l β r + (Q.upper l + 1) * (N:ℝ)^(-5:ℤ)) :
    refinementError T l β r ≤ refinementNoise Q l β r + refinementMesh Q l := by
  calc
    _ ≤ (2 * refinementChord S T l β r + (Q.upper l + 1) * (N:ℝ)^(-5:ℤ)) / Q.lower l :=
      (le_div_iff₀ (Q.lower_pos l)).mpr (by simpa only [mul_comm (Q.lower l)] using h)
    _ = _ := by
      unfold refinementNoise refinementMesh
      rw [pilotDecay_five N]
      ring

def rimMomentConstant (m M : ℝ) (R : ℕ → ℝ) (p : ℕ) : ℝ := 2^p * (R p + m^p*M)

def grazingMomentConstant (m M diam a : ℝ) (G B : ℕ → ℝ) (p : ℕ) : ℝ :=
  2^p * (G p * (M + B p) + m^p*M) + diam^p * (B (8*p) / a^(8*p))

private theorem grazingMomentConstant_nonneg {m M diam a : ℝ} {G B : ℕ → ℝ}
    (hm : 0 ≤ m) (hM : 0 ≤ M) (hd : 0 ≤ diam) (ha : 0 ≤ a)
    (hG : ∀ p, 0 < p → 0 ≤ G p) (hB : ∀ p, 0 < p → 0 ≤ B p) (p : ℕ) (hp : 0 < p) :
    0 ≤ grazingMomentConstant m M diam a G B p := by
  have h₈ : 0 < 8*p := by omega
  unfold grazingMomentConstant
  positivity [hG p hp, hB p hp, hB (8*p) h₈]

private theorem refinement_moment_next (Q : PilotFitSecants S T) {ε : ℝ} (cal : Calibrated S T ε)
    (hAuth : ∀ i r, T.authorized i r) (hN : 0 < N) (β : P.box) (weight : Record → ℝ)
    (hWeight : ∀ r ∈ T.records, 0 ≤ weight r) {a m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hMass : (∑ r ∈ T.records, weight r) ≤ M) {l : Fin 3} (hl : 0 < l.val)
    (hMeshRoom : pilotDecay N 5 ≤ a * pilotDecay N (9/4))
    (hRadius : 2 * (a * pilotDecay N (9/4)) ≤ 1/(C*T.K (leftArm l)))
    (hMeshCap : (Q.upper l+1)/Q.lower l ≤ m) {z γ : ℝ}
    (hz : 0 < z) (hmiss : z * pilotDecay N γ ≤ a * pilotDecay N (9/4)) {α rate : ℝ}
    (hRate₁ : rate ≤ 4) (hRate₂ : rate ≤ α + 7/8) (hRateMiss : rate ≤ 8*(α-γ))
    (G B : ℕ → ℝ) (hG : ∀ p, 0 < p → 0 ≤ G p) (hB : ∀ p, 0 < p → 0 ≤ B p)
    (hPrevious : ∀ p, 0 < p →
      recordMoment T.records weight (refinementError T (previousFit l) β) p ≤ B p * (pilotDecay N α)^p)
    (hGrazing : ∀ p, 0 < p → recordMomentOn T.records weight (refinementSuccess T β a l)
        (refinementNoise Q l β) p ≤ G p * (M * (pilotDecay N 4)^p +
          (pilotDecay N (7/8))^p * recordMoment T.records weight (refinementError T (previousFit l) β) p))
    (p : ℕ) (hp : 0 < p) :
    recordMoment T.records weight (refinementError T l β) p ≤
      grazingMomentConstant m M (2*P.radius) z G B p * (pilotDecay N rate)^p := by
  let good := refinementSuccess T β a l
  have h₈ : 0 < 8*p := by omega
  have hMiss : recordMass T.records weight (fun r => ¬good r) ≤
      (B (8*p)/z^(8*p)) * (pilotDecay N rate)^p := by
    apply recordMass_le_decay hWeight (fun r _ => refinementError_nonneg T _ β r) hN hz
      (hB _ h₈) (α := α) (γ := γ) (β := rate) p (8*p) _ _ (hPrevious _ h₈)
    · rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith [mul_le_mul_of_nonneg_right hRateMiss (Nat.cast_nonneg p)]
    · exact fun r _ hr => hmiss.trans (lt_of_not_ge hr).le
  have hGood := grazingGoodMoment_le_decay hN (hG p hp) (hB p hp) hM hRate₁ hRate₂ p
    (hPrevious p hp) (hGrazing p hp)
  refine recordMoment_le_decay hWeight (fun r _ => refinementError_nonneg T l β r)
    (fun r _ _ => refinementNoise_nonneg Q l β r) hN hm (by positivity [P.positive.1])
    (refinementMesh_nonneg Q hN l) (mul_le_mul_of_nonneg_right hMeshCap (pilotDecay_pos hN _).le)
    (hRate₁.trans (by norm_num)) hMass ?_ (fun r _ _ => refinementError_diameter T l β r) p hGood hMiss
  intro r hr hgood
  have hMesh' : (N:ℝ)^(-5:ℤ) ≤ a * pilotDecay N (9/4) := by
    simpa only [pilotDecay_five N] using hMeshRoom
  exact normalized_error_bound Q l β r
    (refinementError_le_chord_of_previous Q cal hAuth hl β r hr hMesh' hRadius hgood)

/-- The calibrated fits on the original record law attain exponents
`23/8`, `30/8` and `4`, for every fixed positive integer moment. The
constants use the specified input moment constants and the prior diameter. The miss
threshold has separate amplitude and exponent and lies below the
success threshold. -/
theorem pilot_refinement_moments_miss (Q : PilotFitSecants S T) {ε : ℝ} (cal : Calibrated S T ε)
    (hAuth : ∀ i r, T.authorized i r) (hN : 0 < N) (β : P.box) (weight : Record → ℝ)
    (hWeight : ∀ r ∈ T.records, 0 ≤ weight r) {a m M : ℝ} (_ha : 0 < a) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hMass : (∑ r ∈ T.records, weight r) ≤ M)
    (hMeshRoom : pilotDecay N 5 ≤ a * pilotDecay N (9/4))
    (hRadius : ∀ l : Fin 3, 0 < l.val → 2 * (a * pilotDecay N (9/4)) ≤ 1/(C*T.K (leftArm l)))
    (hMeshCap : ∀ l, (Q.upper l+1)/Q.lower l ≤ m)
    {z γ : ℝ} (hz : 0 < z) (hγ : γ ≤ 19/8)
    (hmiss : z * pilotDecay N γ ≤ a * pilotDecay N (9/4))
    (R : ℕ → ℝ) (G : Fin 3 → ℕ → ℝ)
    (hR : ∀ p, 0 < p → 0 ≤ R p) (hG : ∀ l p, 0 < p → 0 ≤ G l p)
    (hRim : ∀ p, 0 < p → recordMoment T.records weight (refinementNoise Q 0 β) p ≤
      R p * (pilotDecay N (23/8))^p)
    (hGrazing : ∀ l : Fin 3, 0 < l.val → ∀ p, 0 < p →
      recordMomentOn T.records weight (refinementSuccess T β a l) (refinementNoise Q l β) p ≤
        G l p * (M * (pilotDecay N 4)^p +
          (pilotDecay N (7/8))^p * recordMoment T.records weight (refinementError T (previousFit l) β) p)) :
    let B₀ := rimMomentConstant m M R
    let B₁ := grazingMomentConstant m M (2*P.radius) z (G 1) B₀
    let B₂ := grazingMomentConstant m M (2*P.radius) z (G 2) B₁
    ∀ p, 0 < p →
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p := by
  let B₀ := rimMomentConstant m M R
  let B₁ := grazingMomentConstant m M (2*P.radius) z (G 1) B₀
  have hB₀ p (hp : 0 < p) : 0 ≤ B₀ p := by
    dsimp only [B₀, rimMomentConstant]
    positivity [hR p hp]
  have hB₁ := grazingMomentConstant_nonneg (diam := 2*P.radius) hm hM
    (by positivity [P.positive.1]) hz.le (hG 1) hB₀
  have h₀ (p : ℕ) (hp : 0 < p) :
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p := by
    have hFit r hr : refinementError T 0 β r ≤ refinementNoise Q 0 β r + refinementMesh Q 0 :=
      normalized_error_bound Q 0 β r (refinementError_le_chord Q cal hAuth 0 β r hr (Or.inl rfl))
    have hBound := recordMoment_le_decay hWeight (fun r _ => refinementError_nonneg T 0 β r)
      (fun r _ (_ : True) => refinementNoise_nonneg Q 0 β r) hN hm (by positivity [P.positive.1])
      (refinementMesh_nonneg Q hN 0) (mul_le_mul_of_nonneg_right (hMeshCap 0) (pilotDecay_pos hN _).le)
      (β := 23/8) (B := 0) (by norm_num) hMass (fun r hr _ => hFit r hr)
      (fun r _ _ => refinementError_diameter T 0 β r) p
      ((recordMomentOn_true T.records weight (refinementNoise Q 0 β) p).le.trans (hRim p hp))
      (by simp [recordMass])
    simpa only [B₀, rimMomentConstant, mul_zero, add_zero] using hBound
  have h₁ := refinement_moment_next Q cal hAuth hN β weight hWeight hm hM hMass
    (l := 1) (by decide) hMeshRoom (hRadius 1 (by decide)) (hMeshCap 1) hz hmiss
    (α := 23/8) (rate := 30/8) (by norm_num) (by norm_num) (by linarith only [hγ])
    (G 1) B₀ (hG 1) hB₀ h₀ (hGrazing 1 (by decide))
  have h₂ := refinement_moment_next Q cal hAuth hN β weight hWeight hm hM hMass
    (l := 2) (by decide) hMeshRoom (hRadius 2 (by decide)) (hMeshCap 2) hz hmiss
    (α := 30/8) (rate := 4) (by norm_num) (by norm_num) (by linarith only [hγ])
    (G 2) B₁ (hG 2) hB₁ h₁ (hGrazing 2 (by decide))
  exact fun p hp => ⟨h₀ p hp, h₁ p hp, h₂ p hp⟩

/-- The fitted moment rates using the calibration threshold for the miss bound. -/
theorem pilot_refinement_moments (Q : PilotFitSecants S T) {ε : ℝ} (cal : Calibrated S T ε)
    (hAuth : ∀ i r, T.authorized i r) (hN : 0 < N) (β : P.box) (weight : Record → ℝ)
    (hWeight : ∀ r ∈ T.records, 0 ≤ weight r) {a m M : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hM : 0 ≤ M)
    (hMass : (∑ r ∈ T.records, weight r) ≤ M)
    (hMeshRoom : pilotDecay N 5 ≤ a * pilotDecay N (9/4))
    (hRadius : ∀ l : Fin 3, 0 < l.val → 2 * (a * pilotDecay N (9/4)) ≤ 1/(C*T.K (leftArm l)))
    (hMeshCap : ∀ l, (Q.upper l+1)/Q.lower l ≤ m)
    (R : ℕ → ℝ) (G : Fin 3 → ℕ → ℝ)
    (hR : ∀ p, 0 < p → 0 ≤ R p) (hG : ∀ l p, 0 < p → 0 ≤ G l p)
    (hRim : ∀ p, 0 < p → recordMoment T.records weight (refinementNoise Q 0 β) p ≤
      R p * (pilotDecay N (23/8))^p)
    (hGrazing : ∀ l : Fin 3, 0 < l.val → ∀ p, 0 < p →
      recordMomentOn T.records weight (refinementSuccess T β a l) (refinementNoise Q l β) p ≤
        G l p * (M * (pilotDecay N 4)^p +
          (pilotDecay N (7/8))^p * recordMoment T.records weight (refinementError T (previousFit l) β) p)) :
    let B₀ := rimMomentConstant m M R
    let B₁ := grazingMomentConstant m M (2*P.radius) a (G 1) B₀
    let B₂ := grazingMomentConstant m M (2*P.radius) a (G 2) B₁
    ∀ p, 0 < p →
      recordMoment T.records weight (refinementError T 0 β) p ≤ B₀ p * (pilotDecay N (23/8))^p ∧
      recordMoment T.records weight (refinementError T 1 β) p ≤ B₁ p * (pilotDecay N (30/8))^p ∧
      recordMoment T.records weight (refinementError T 2 β) p ≤ B₂ p * (pilotDecay N 4)^p :=
  pilot_refinement_moments_miss Q cal hAuth hN β weight hWeight ha hm hM hMass
    hMeshRoom hRadius hMeshCap (z := a) (γ := 9/4) ha (by norm_num) le_rfl R G hR hG hRim hGrazing

end QG.Scalar.Measurements.Stations
