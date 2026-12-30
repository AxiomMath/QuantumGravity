import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourSymbol

/-! Both orientations of the translated cubic colour symbol. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Scattering
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {H : Hilbert}

/-- Polarization of the two-particle exponential component in bra or ket order. -/
def idealColourPolar (S : Sectors H) (a X : Amp) : H.E :=
  datedGapPower S 2 (a + X) - datedGapPower S 2 a - datedGapPower S 2 X

/-- Both zero-spectator orientations of a physical shell prefix. -/
def idealColourSymbol (S : Sectors H) (R : Op H) (a b : Amp) : ℂ :=
  ⟪datedGapPower S 2 a, R (datedGapPower S 1 b)⟫_ℂ +
    ⟪datedGapPower S 1 a, R (datedGapPower S 2 b)⟫_ℂ

/-- The four terms with one undisplaced label. -/
def idealColourLinearSymbol (S : Sectors H) (R : Op H) (X a b : Amp) : ℂ :=
  ⟪idealColourPolar S a X, R (datedGapPower S 1 X)⟫_ℂ +
    ⟪datedGapPower S 2 X, R (datedGapPower S 1 b)⟫_ℂ +
    ⟪datedGapPower S 1 a, R (datedGapPower S 2 X)⟫_ℂ +
    ⟪datedGapPower S 1 X, R (idealColourPolar S b X)⟫_ℂ

/-- The four terms with two undisplaced labels. -/
def idealColourQuadraticSymbol (S : Sectors H) (R : Op H) (X a b : Amp) : ℂ :=
  ⟪datedGapPower S 2 a, R (datedGapPower S 1 X)⟫_ℂ +
    ⟪idealColourPolar S a X, R (datedGapPower S 1 b)⟫_ℂ +
    ⟪datedGapPower S 1 a, R (idealColourPolar S b X)⟫_ℂ +
    ⟪datedGapPower S 1 X, R (datedGapPower S 2 b)⟫_ℂ

private theorem idealColourPower_wave (S : Sectors H) (n : ℕ) {a : Amp} (ha : Amplitude a) :
    S.wave n (datedGapPower S n a) =ᵐ[volume] exponentialSector a n :=
  (orderedCount_wave_same S n _).trans (S.exponential ha n)

private theorem idealColourPower_other (S : Sectors H) {m n : ℕ} (hm : m ≠ n) (a : Amp) :
    S.wave m (datedGapPower S n a) =ᵐ[volume] 0 :=
  orderedCount_wave_other S hm _

private theorem idealColourPower_one_add (S : Sectors H) {a X : Amp}
    (ha : Amplitude a) (hX : Amplitude X) :
    datedGapPower S 1 (a + X) = datedGapPower S 1 a + datedGapPower S 1 X := by
  apply S.ext
  intro n
  by_cases hn : n = 1
  · subst n
    filter_upwards [idealColourPower_wave S 1 (amplitude_add ha hX),
      idealColourPower_wave S 1 ha, idealColourPower_wave S 1 hX,
      S.wave_add 1 (datedGapPower S 1 a) (datedGapPower S 1 X)] with k hSum hA hX' h
    rw [hSum, h, Pi.add_apply, hA, hX']
    funext i
    simp [exponentialSector]
  · filter_upwards [idealColourPower_other S hn (a + X), idealColourPower_other S hn a,
      idealColourPower_other S hn X, S.wave_add n (datedGapPower S 1 a) (datedGapPower S 1 X)]
      with k hAX hA hX h
    rw [hAX, h, Pi.add_apply, hA, hX]
    simp

private theorem idealColourPower_smul (S : Sectors H) (z : ℂ) (n : ℕ) {a : Amp}
    (ha : Amplitude a) :
    datedGapPower S n (z • a) = z ^ n • datedGapPower S n a := by
  apply S.ext
  intro m
  by_cases hm : m = n
  · subst m
    filter_upwards [idealColourPower_wave S n (amplitude_smul z ha),
      idealColourPower_wave S n ha, S.wave_smul n (z ^ n) (datedGapPower S n a)]
      with k hZ hA he
    rw [he, hZ, Pi.smul_apply, hA, exponential_scale, Pi.smul_apply]
  · filter_upwards [idealColourPower_other S hm (z • a), idealColourPower_other S hm a,
      S.wave_smul m (z ^ n) (datedGapPower S n a)] with k hz hA he
    rw [he, hz, Pi.smul_apply, hA]
    simp

private theorem idealColour_wave_sub (S : Sectors H) (n : ℕ) (v w : H.E) :
    S.wave n (v - w) =ᵐ[volume] fun k => S.wave n v k - S.wave n w k := by
  rw [sub_eq_add_neg v w, ← neg_one_smul ℂ w]
  filter_upwards [S.wave_add n v ((-1 : ℂ) • w), S.wave_smul n (-1 : ℂ) w] with k ha hm
  rw [ha, Pi.add_apply, hm, Pi.smul_apply, neg_one_smul, sub_eq_add_neg]

private theorem idealColourPolar_wave (S : Sectors H) (n : ℕ) (a X : Amp) :
    S.wave n (idealColourPolar S a X) =ᵐ[volume] fun k =>
      S.wave n (datedGapPower S 2 (a + X)) k - S.wave n (datedGapPower S 2 a) k -
        S.wave n (datedGapPower S 2 X) k := by
  let P := datedGapPower S 2
  filter_upwards [idealColour_wave_sub S n (P (a + X) - P a) (P X),
    idealColour_wave_sub S n (P (a + X)) (P a)] with k h₁ h₂
  change S.wave n (P (a + X) - P a - P X) k = _
  rw [h₁, h₂]

private theorem idealColourPolar_smul (S : Sectors H) (z : ℂ) {a X : Amp}
    (ha : Amplitude a) (hX : Amplitude X) :
    idealColourPolar S (z • a) X = z • idealColourPolar S a X := by
  apply S.ext
  intro n
  by_cases hn : n = 2
  · subst n
    filter_upwards [idealColourPolar_wave S 2 (z • a) X, idealColourPolar_wave S 2 a X,
      S.wave_smul 2 z (idealColourPolar S a X),
      idealColourPower_wave S 2 (amplitude_add (amplitude_smul z ha) hX),
      idealColourPower_wave S 2 (amplitude_smul z ha), idealColourPower_wave S 2 hX,
      idealColourPower_wave S 2 (amplitude_add ha hX), idealColourPower_wave S 2 ha]
      with p hL hR hZ hZaX hZa hXp hAX hA
    rw [hL, hZ, Pi.smul_apply, hR, hZaX, hZa, hXp, hAX, hA]
    funext i
    simp only [exponentialSector, Fin.prod_univ_two, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · filter_upwards [idealColourPolar_wave S n (z • a) X, idealColourPolar_wave S n a X,
      S.wave_smul n z (idealColourPolar S a X),
      idealColourPower_other S hn (z • a + X), idealColourPower_other S hn (z • a),
      idealColourPower_other S hn X, idealColourPower_other S hn (a + X), idealColourPower_other S hn a]
      with p hL hR hZ hZaX hZa hXp hAX hA
    rw [hL, hZ, Pi.smul_apply, hR, hZaX, hZa, hXp, hAX, hA]
    simp

/-- The cubic terms without any translated slots cancel exactly. -/
theorem idealColourSymbol_translate (S : Sectors H) (R : Op H) {X a b : Amp}
    (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) :
    idealColourSymbol S R (a + X) (b + X) - idealColourSymbol S R a b =
      idealColourSymbol S R X X + idealColourLinearSymbol S R X a b +
        idealColourQuadraticSymbol S R X a b := by
  have hp (f : Amp) : datedGapPower S 2 (f + X) =
      datedGapPower S 2 f + datedGapPower S 2 X + idealColourPolar S f X := by
    unfold idealColourPolar
    abel
  simp only [idealColourSymbol, idealColourLinearSymbol, idealColourQuadraticSymbol,
    idealColourPower_one_add S ha hX, idealColourPower_one_add S hb hX, hp a, hp b,
    map_add, inner_add_left, inner_add_right]
  abel

/-- Under common real scaling of the undisplaced labels the retained expressions
have exactly degree one and two, respectively. -/
theorem idealColourSymbol_degree (S : Sectors H) (R : Op H) {X a b : Amp}
    (hX : Amplitude X) (ha : Amplitude a) (hb : Amplitude b) (t : ℝ) :
    idealColourLinearSymbol S R X (t • a) (t • b) = (t : ℂ) * idealColourLinearSymbol S R X a b ∧
    idealColourQuadraticSymbol S R X (t • a) (t • b) =
      (t : ℂ)^2 * idealColourQuadraticSymbol S R X a b := by
  change idealColourLinearSymbol S R X ((t : ℂ) • a) ((t : ℂ) • b) = _ ∧
    idealColourQuadraticSymbol S R X ((t : ℂ) • a) ((t : ℂ) • b) = _
  constructor <;>
    simp only [idealColourLinearSymbol, idealColourQuadraticSymbol, idealColourPower_smul S _ _ ha,
      idealColourPower_smul S _ _ hb, idealColourPolar_smul S _ ha hX,
      idealColourPolar_smul S _ hb hX, pow_one, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, map_pow] <;> ring

end QG.Scalar.Dynamics.Radiation
