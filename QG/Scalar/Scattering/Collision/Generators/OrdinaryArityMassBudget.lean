import QG.Scalar.Scattering.Collision.Generators.OrdinaryMassBudget

/-! Choose ceilings for arbitrary nonnegative arity envelope coefficients. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel

private def ordinaryArityFactor (a b : ℕ) : ℝ :=
  ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
    (Real.sqrt ((occupationRestMeasure a univ).toReal) *
      Real.sqrt ((occupationRestMeasure b univ).toReal))

/-- The share of the degree reserve allotted to one arity pair. -/
def ordinaryArityBudget (U : ℝ) (d : ℕ) : ℝ :=
  (Real.exp (-(d : ℝ)^3) / (d+1)) * U^((d : ℝ)-2-1/4)

theorem ordinaryArityBudget_nonneg {U : ℝ} (hU : 0 ≤ U) (d : ℕ) :
    0 ≤ ordinaryArityBudget U d := by
  unfold ordinaryArityBudget
  positivity

/-- An arity-independent ceiling sequence allots an equal reserve share to
    each arity. The supplied coefficients may bound several derivative orders. -/
theorem exists_ordinary_arity_mass_budget (K : ℕ → ℕ → ℝ) (hK : ∀ a b, 0 ≤ K a b)
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (a b : ℕ), let d := 2+a+(2+b)
      5 ≤ d → ∀ (c : Constants) (D : ℝ), 0 ≤ D →
      ∃ Z : ℝ, 0 ≤ Z ∧
        (∀ m : ℝ, 0 < m → m ≤ D → c.vertex * m < R d →
          normalizedOrdinaryEnvelope (K a b) c d m * m^(a+b) ≤ Z) ∧
        ((Fintype.card (Spins (2+a)) : ℝ) * Fintype.card (Spins (2+b))) *
          (Real.sqrt ((occupationRestMeasure a univ).toReal) *
            Real.sqrt ((occupationRestMeasure b univ).toReal) * Z * Real.sqrt (D^d)) ≤
        ordinaryArityBudget (c.vertex*D) d := by
  let coeff (a b : ℕ) : ℝ :=
    let d := 2+a+(2+b)
    max 1 (ordinaryArityFactor a b) * ((d : ℝ)+1) * (K a b * 2^d)
  let C (d : ℕ) : ℝ := ∑ a ∈ Finset.range (d+1), coeff a (d-4-a)
  let B (d : ℕ) := (d-2)*d+d
  have hcoeff (a b : ℕ) : 0 ≤ coeff a b := by
    unfold coeff
    have := hK a b
    positivity
  obtain ⟨R, hAnti, hPos, hCap, hR⟩ :=
    exists_ordinary_mass_ceilings C (fun d => min (cap d) 1) B
      (fun d => lt_min (hcap d) zero_lt_one)
  refine ⟨R, hAnti, hPos, fun d => (hCap d).trans (min_le_left _ _), ?_⟩
  intro a b d hd c D hD
  have hd₄ : 4 ≤ d := by omega
  have hab : a+b = d-4 := by dsimp [d]; omega
  have hcvertex := vertex_pos c
  let G := max 1 (ordinaryArityFactor a b)
  have hG₁ : 1 ≤ G := le_max_left _ _
  have hG : 0 < G := zero_lt_one.trans_le hG₁
  let θ : ℝ := (d : ℝ)/2-2-1/4
  have hθ : 0 ≤ θ := by
    have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [θ]
    linarith
  let J : ℝ := Real.exp (-(d : ℝ)^3) / (G * ((d : ℝ)+1))
  have hJ : 0 ≤ J := by unfold J; positivity
  let Z : ℝ := J * c.vertex^((d : ℝ)/2) * (c.vertex*D)^θ
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hmajor (m : ℝ) (hm : 0 < m) (hmD : m ≤ D) (hmR : c.vertex * m < R d) :
      normalizedOrdinaryEnvelope (K a b) c d m * m^(a+b) ≤ Z := by
    let z := c.vertex * m
    let ℓ := 1 + Real.log (1/z)
    have hz : 0 < z := mul_pos (vertex_pos c) hm
    have hzR : z < R d := hmR
    have hz₁ : z ≤ 1 := hzR.le.trans ((hCap d).trans (min_le_right _ _))
    have hℓ : 0 ≤ ℓ := by
      dsimp [ℓ]
      have := Real.log_nonneg ((le_div_iff₀ hz).mpr (by simpa using hz₁))
      linarith
    have hc : coeff a b ≤ C d := by
      have ha : a ∈ Finset.range (d+1) := Finset.mem_range.mpr (by dsimp [d]; omega)
      have he : d-4-a = b := by omega
      simpa only [he] using Finset.single_le_sum (f := fun a => coeff a (d-4-a))
        (fun k _ => hcoeff k _) ha
    have hr : coeff a b * z ^ (1/4 : ℝ) * ℓ ^ B d ≤ Real.exp (-(d : ℝ)^3) := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
        (Real.rpow_nonneg hz.le _)) (pow_nonneg hℓ _)).trans (hR d z hz hzR)
    have hj : (K a b * 2^d) * z^(1/4 : ℝ) * ℓ^B d ≤ J := by
      apply (le_div_iff₀ (by positivity : 0 < G * ((d : ℝ)+1))).mpr
      convert hr using 1
      dsimp only [coeff, G] at *
      ring
    rw [hab]
    refine (normalizedOrdinaryEnvelope_mass_budget (hK a b) hm c d hd₄ hz₁).trans ?_
    change (K a b * 2^d) * c.vertex^((d : ℝ)/2) * z^((d : ℝ)/2-2) * ℓ^B d ≤ Z
    have hpow : z^θ ≤ (c.vertex*D)^θ :=
      Real.rpow_le_rpow hz.le (mul_le_mul_of_nonneg_left hmD (vertex_pos c).le) hθ
    rw [show (d : ℝ)/2-2 = (1/4 : ℝ)+θ by dsimp [θ]; ring, Real.rpow_add hz]
    unfold Z
    calc
      _ = ((K a b * 2^d) * z^(1/4 : ℝ) * ℓ^B d) * c.vertex^((d : ℝ)/2) * z^θ := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hj (by positivity)) hpow
        (Real.rpow_nonneg hz.le _) (by positivity)
  refine ⟨Z, hZ, hmajor, ?_⟩
  have hs : Real.sqrt (D^d) = D^((d : ℝ)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hD]
    congr 1
    ring
  rw [hs]
  calc
    _ = ordinaryArityFactor a b * (Z * D^((d : ℝ)/2)) := by
      unfold ordinaryArityFactor
      ring
    _ ≤ G * (Z * D^((d : ℝ)/2)) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _ = _ := by
      unfold ordinaryArityBudget Z J
      have hsum : (d : ℝ)/2 + θ ≠ 0 := by
        have hd' : (5 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      rw [show (d : ℝ)-2-1/4 = (d : ℝ)/2+θ by dsimp [θ]; ring,
        Real.rpow_add' (mul_nonneg hcvertex.le hD) hsum,
        Real.mul_rpow (z := (d : ℝ)/2) hcvertex.le hD]
      field_simp

end QG.Scalar.Scattering
