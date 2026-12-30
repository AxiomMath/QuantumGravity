import QG.Scalar.Scattering.Trees.Recoil.RecoilClearing
import QG.Scalar.Scattering.Trees.Vertices.TreeExpansion

/-! Cleared external modes and normalization of the unit-energy recoil target. -/

noncomputable section
open scoped Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering.RecoilInputs
open ScalarModel RecoilClearing

/-- The two incoming slots are scalars, and the three outgoing slots carry the padded
spatial tensors. The common denominator multiplies all five slots. -/
def rho {R : Type*} [CommRing R] (r : R) (a : PairIndex 2 3) : Matrix Index Index R × R :=
  (Matrix.of (metricNumer r a), Sum.elim (fun _ => denominator r) (fun _ => 0) a)

theorem map_rho {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r : R) (a : PairIndex 2 3) :
    ((rho r a).1.map φ, φ (rho r a).2) = rho (φ r) a := by
  apply Prod.ext
  · apply Matrix.ext
    intro μ ν
    exact map_metricNumer φ r a μ ν
  · rcases a with i | l
    · exact map_denominator φ r
    · simp [rho]

/-- Embed a real tensor and scalar into a canonical complex mode. -/
def ofRealMode (u : Matrix Index Index ℝ × ℝ) : Mode :=
  (u.1.map Complex.ofReal, (u.2 : ℂ))

/-- Only the outgoing tensor modes carry a factor of `√2`. -/
def modeScale : PairIndex 2 3 → ℝ := Sum.elim (fun _ => 1) (fun _ => Real.sqrt 2)

def unnormalized (η : ℝ) (a : PairIndex 2 3) : Mode := modeScale a • fiveScreen η a

theorem rho_real {r : ℝ} (hr : 0 ≤ r) (a : PairIndex 2 3) :
    ofRealMode (rho r a) = denominator r • unnormalized (1 - r ^ 2) a := by
  apply Prod.ext
  · apply Matrix.ext
    intro μ ν
    change (↑(metricNumer r a μ ν) : ℂ) = _
    rw [metricNumer_real hr]
    rcases a with i | l
    · simp [unnormalized, modeScale, fiveScreen, scalarMode]
    · simp [unnormalized, modeScale, Matrix.smul_apply, Complex.real_smul,
        Complex.ofReal_mul, mul_assoc]
  · rcases a with i | l
    · simp [rho, ofRealMode, unnormalized, modeScale, fiveScreen, scalarMode, Complex.real_smul]
    · fin_cases l <;>
        simp [rho, ofRealMode, unnormalized, modeScale, fiveScreen, plusMode, spatialPolarization]

theorem tree_unnormalized (c : Constants) (d η : ℝ) :
    tree c (fiveShape d η) (unnormalized η) =
      Real.sqrt 2 ^ 3 • tree c (fiveShape d η) (fiveScreen η) := by
  obtain ⟨L, hL⟩ := tree_multilinear c (fiveShape d η)
  simp only [hL]
  change L (fun a => modeScale a • fiveScreen η a) = _
  rw [L.map_smul_univ, Fintype.prod_sum_type]
  simp [modeScale]

theorem tree_rho_real (c : Constants) {r : ℝ} (hr : 0 ≤ r) :
    tree c (fiveShape 1 (1 - r ^ 2)) (fun a => ofRealMode (rho r a)) =
      denominator r ^ 5 • tree c (fiveShape 1 (1 - r ^ 2)) (unnormalized (1 - r ^ 2)) := by
  obtain ⟨L, hL⟩ := tree_multilinear c (fiveShape 1 (1 - r ^ 2))
  simp only [hL, rho_real hr, L.map_smul_univ, Finset.prod_const, Finset.card_univ]
  rw [show Fintype.card (PairIndex 2 3) = 5 by simp [PairIndex]]

/-- Unit-vertex comparison value for the unnormalized incoming and outgoing modes. -/
def unnormalizedValue (r : ℝ) : ℝ :=
  (9 * (1 - r ^ 2) ^ 4 + 8 * r ^ 2 * (1 + (r ^ 2) ^ 2)) /
    (4 * (1 - r ^ 2) * (1 + r ^ 2) ^ 2)

theorem unnormalizedValue_eq (c : Constants) (hc : c.vertex = 1) (r : ℝ) :
    Real.sqrt 2 ^ 3 • (fiveCoefficient c 1 (1 - r ^ 2) : ℂ) = (unnormalizedValue r : ℂ) := by
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  have hs : Real.sqrt 2 ^ 3 * (1 / (2 * Real.sqrt 2)) = 1 := by
    have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hn]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [fiveCoefficient, hc, one_pow, mul_one, sub_sub_cancel, unnormalizedValue,
    ← mul_assoc, hs, one_mul]

theorem unit_value_iff (c : Constants) (hc : c.vertex = 1) (r : ℝ) :
    tree c (fiveShape 1 (1 - r ^ 2)) (unnormalized (1 - r ^ 2)) = (unnormalizedValue r : ℂ) ↔
      tree c (fiveShape 1 (1 - r ^ 2)) (fiveScreen (1 - r ^ 2)) =
        (fiveCoefficient c 1 (1 - r ^ 2) : ℂ) := by
  rw [tree_unnormalized, ← unnormalizedValue_eq c hc r]
  exact smul_right_inj (pow_ne_zero _ (Real.sqrt_pos.mpr (by norm_num)).ne')

end QG.Scalar.Scattering.RecoilInputs
