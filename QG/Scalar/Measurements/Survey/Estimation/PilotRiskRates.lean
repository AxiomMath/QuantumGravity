import QG.Scalar.Measurements.Survey.Estimation.PilotRiskMoments

/-! Polynomial rates for weighted pilot errors and miss probabilities. -/

noncomputable section

open scoped BigOperators Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

def pilotDecay (N : ℕ) (α : ℝ) : ℝ := (N : ℝ)^(-α)

theorem pilotDecay_pos {N : ℕ} (hN : 0 < N) (α : ℝ) : 0 < pilotDecay N α :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _

theorem pilotDecay_antitone {N : ℕ} (hN : 0 < N) {α β : ℝ} (h : α ≤ β) :
    pilotDecay N β ≤ pilotDecay N α :=
  Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hN) (neg_le_neg h)

theorem pilotDecay_mul {N : ℕ} (hN : 0 < N) (α β : ℝ) :
    pilotDecay N α * pilotDecay N β = pilotDecay N (α+β) := by
  unfold pilotDecay
  rw [← Real.rpow_add (Nat.cast_pos.mpr hN), neg_add]

theorem pilotDecay_div {N : ℕ} (hN : 0 < N) (α β : ℝ) :
    pilotDecay N α / pilotDecay N β = pilotDecay N (α-β) := by
  unfold pilotDecay
  rw [← Real.rpow_sub (Nat.cast_pos.mpr hN), neg_sub, sub_neg_eq_add]
  ring_nf

theorem pilotDecay_pow (N : ℕ) (α : ℝ) (p : ℕ) : (pilotDecay N α)^p = pilotDecay N (α*p) := by
  unfold pilotDecay
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), neg_mul]

theorem pilotDecay_nat (N k : ℕ) : pilotDecay N k = (N : ℝ)^(-(k : ℤ)) :=
  Real.rpow_neg_natCast _ _

theorem pilotDecay_five (N : ℕ) : pilotDecay N 5 = (N : ℝ)^(-5 : ℤ) :=
  pilotDecay_nat N 5

variable {ι : Type*}

/-- Turn a higher moment at rate `α` into a miss bound at threshold
`a * N⁻ᵞ`. The order `q` pays for the requested exponent `β * p`. -/
theorem recordMass_le_decay {s : Finset ι} {weight error : ι → ℝ} {event : ι → Prop}
    (hWeight : ∀ r ∈ s, 0 ≤ weight r) (hError : ∀ r ∈ s, 0 ≤ error r)
    {N : ℕ} (hN : 0 < N) {a B α γ β : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (p q : ℕ)
    (hExponent : β*p ≤ (α-γ)*q)
    (hEvent : ∀ r ∈ s, event r → a * pilotDecay N γ ≤ error r)
    (hMoment : recordMoment s weight error q ≤ B * (pilotDecay N α)^q) :
    recordMass s weight event ≤ (B/a^q) * (pilotDecay N β)^p := by
  have hd : 0 < pilotDecay N γ := pilotDecay_pos hN _
  calc
    _ ≤ recordMoment s weight error q / (a * pilotDecay N γ)^q :=
      recordMass_le_moment s weight error event hWeight hError (mul_pos ha hd) q hEvent
    _ ≤ (B * (pilotDecay N α)^q) / (a * pilotDecay N γ)^q :=
      div_le_div_of_nonneg_right hMoment (pow_nonneg (mul_pos ha hd).le _)
    _ = (B/a^q) * (pilotDecay N (α-γ))^q := by
      rw [← pilotDecay_div hN, div_pow, mul_pow]
      field_simp [ha.ne', hd.ne']
    _ ≤ _ := by
      rw [pilotDecay_pow, pilotDecay_pow]
      exact mul_le_mul_of_nonneg_left (pilotDecay_antitone hN hExponent) (div_nonneg hB (by positivity))

/-- Combine a noise moment, a uniform mesh term and a miss probability at
one target rate. The weight need only have a bounded total mass. -/
theorem recordMoment_le_decay {s : Finset ι} {weight error noise : ι → ℝ} {good : ι → Prop}
    (hWeight : ∀ r ∈ s, 0 ≤ weight r) (hError : ∀ r ∈ s, 0 ≤ error r)
    (hNoise : ∀ r ∈ s, good r → 0 ≤ noise r) {N : ℕ} (hN : 0 < N)
    {m M mesh d G B β : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hMesh₀ : 0 ≤ mesh)
    (hMesh : mesh ≤ m * pilotDecay N 5) (hβ : β ≤ 5) (hMass : (∑ r ∈ s, weight r) ≤ M)
    (hFit : ∀ r ∈ s, good r → error r ≤ noise r + mesh)
    (hDiam : ∀ r ∈ s, ¬good r → error r ≤ d) (p : ℕ)
    (hGoodMoment : recordMomentOn s weight good noise p ≤ G * (pilotDecay N β)^p)
    (hMissMass : recordMass s weight (fun r => ¬good r) ≤ B * (pilotDecay N β)^p) :
    recordMoment s weight error p ≤ (2^p * (G+m^p*M) + d^p*B) * (pilotDecay N β)^p := by
  have hMesh' : mesh ≤ m * pilotDecay N β :=
    hMesh.trans (mul_le_mul_of_nonneg_left (pilotDecay_antitone hN hβ) hm)
  have hMeshMoment : mesh^p * (∑ r ∈ s, weight r) ≤ (m^p*M) * (pilotDecay N β)^p := by
    calc
      _ ≤ (m*pilotDecay N β)^p * M :=
        mul_le_mul (pow_le_pow_left₀ hMesh₀ hMesh' p) hMass (Finset.sum_nonneg hWeight)
          (by positivity [pilotDecay_pos hN β])
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ 2^p * (recordMomentOn s weight good noise p + mesh^p * ∑ r ∈ s, weight r) +
        d^p * recordMass s weight (fun r => ¬good r) :=
      recordMoment_success_miss s weight error noise good hWeight hError hNoise hMesh₀ hFit hDiam p
    _ ≤ 2^p * (G * (pilotDecay N β)^p + (m^p*M) * (pilotDecay N β)^p) +
        d^p * (B * (pilotDecay N β)^p) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hGoodMoment hMeshMoment) (by positivity))
        (mul_le_mul_of_nonneg_left hMissMass (pow_nonneg hd p))
    _ = _ := by ring

/-- A successful normalized grazing noise consists of an `N⁻⁴` term and
the previous error multiplied by `N⁻⁷⁄⁸`. -/
theorem grazingGoodMoment_le_decay {s : Finset ι} {weight previous noise : ι → ℝ} {good : ι → Prop}
    {N : ℕ} (hN : 0 < N) {α β A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hβ₁ : β ≤ 4) (hβ₂ : β ≤ α + 7/8) (p : ℕ)
    (hPrevious : recordMoment s weight previous p ≤ B * (pilotDecay N α)^p)
    (hGood : recordMomentOn s weight good noise p ≤ A *
      (M * (pilotDecay N 4)^p + (pilotDecay N (7/8))^p * recordMoment s weight previous p)) :
    recordMomentOn s weight good noise p ≤ (A*(M+B)) * (pilotDecay N β)^p := by
  have h₁ := pow_le_pow_left₀ (pilotDecay_pos hN 4).le (pilotDecay_antitone hN hβ₁) p
  have h₂ := pow_le_pow_left₀ (pilotDecay_pos hN (α+7/8)).le (pilotDecay_antitone hN hβ₂) p
  have hResidual : (pilotDecay N (7/8))^p * recordMoment s weight previous p ≤ B * (pilotDecay N β)^p := by
    calc
      _ ≤ (pilotDecay N (7/8))^p * (B * (pilotDecay N α)^p) :=
        mul_le_mul_of_nonneg_left hPrevious (pow_nonneg (pilotDecay_pos hN _).le p)
      _ = B * (pilotDecay N (α+7/8))^p := by
        rw [← pilotDecay_mul hN, mul_pow]
        ring
      _ ≤ B * (pilotDecay N β)^p := mul_le_mul_of_nonneg_left h₂ hB
  calc
    _ ≤ A * (M * (pilotDecay N 4)^p +
        (pilotDecay N (7/8))^p * recordMoment s weight previous p) := hGood
    _ ≤ A * (M * (pilotDecay N β)^p + B * (pilotDecay N β)^p) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hM) hResidual) hA
    _ = _ := by ring

end QG.Scalar.Measurements.Stations
