import QG.Scalar.Scattering.Trees.Vertices.JetTreeTable
import QG.Scalar.Scattering.Trees.Recoil.RecoilInputs
import QG.Scalar.Scattering.Trees.Vertices.FivePositive
import QG.Scalar.Scattering.Trees.Vertices.TreeCoupling
import QG.Scalar.Scattering.PhaseSpace.Fractions

/-! The cleared finite computation and the canonical recoil coefficient. -/

open scoped Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel RecoilClearing
open RecoilInputs (ofRealMode unnormalized unnormalizedValue)

def recoilSlots : List (PairIndex 2 3) := [.inl 0, .inl 1, .inr 0, .inr 1, .inr 2]

theorem recoilSlots_toFinset : recoilSlots.toFinset = Finset.univ := by
  ext (a | a) <;> fin_cases a <;> decide

variable {K L : Type} [CommRing K] [CommRing L]

/-- Finite action coefficient with the five recoil modes and both levels of
propagators cleared by a common polynomial. -/
def recoilClearedValue (r half quarter : K) : K :=
  jetClearedTreeOn recoilSlots (denominator r) 1 2 half (-1)
    (fun A i => ∑ a ∈ A, momentum r half a i)
    (internalInverseNumer r half quarter) (RecoilInputs.rho r)

def recoilClearedTarget (r quarter : K) : K :=
  denominator r ^ 14 * r ^ 2 * quarter *
    (9 * (1 - r ^ 2) ^ 4 + 8 * r ^ 2 * (1 + (r ^ 2) ^ 2))

theorem map_recoilClearedValue (F : K →+* L) (r half quarter : K) :
    F (recoilClearedValue r half quarter) = recoilClearedValue (F r) (F half) (F quarter) := by
  simp only [recoilClearedValue, jetClearedTreeOn_eq _ recoilSlots_toFinset, map_jetClearedTree,
    map_denominator, map_one, map_ofNat, map_neg, map_sum, map_momentum, map_internalInverseNumer]
  congr 1
  funext a
  exact RecoilInputs.map_rho F r a

theorem map_recoilClearedTarget (F : K →+* L) (r quarter : K) :
    F (recoilClearedTarget r quarter) = recoilClearedTarget (F r) (F quarter) := by
  simp only [recoilClearedTarget, map_denominator, map_add, map_sub, map_mul, map_pow,
    map_one, map_ofNat]

noncomputable section

theorem recoilClearedValue_real {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((recoilClearedValue r (1 / 2) (1 / 4) : ℝ) : ℂ) =
      denominator r ^ 15 •
        tree unitVertexConstants (fiveShape 1 (1 - r ^ 2)) (unnormalized (1 - r ^ 2)) := by
  let den := denominator r
  let k := fiveShape 1 (1 - r ^ 2)
  let u (a : PairIndex 2 3) : JetMode ℝ := den⁻¹ • RecoilInputs.rho r a
  have hn : den ≠ 0 := (denominator_pos hr).ne'
  have hu (a : PairIndex 2 3) : den • u a = RecoilInputs.rho r a := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hu' (a : PairIndex 2 3) :
      jetModeMap Complex.ofRealHom (u a) = unnormalized (1 - r ^ 2) a := by
    dsimp only [u]
    rw [map_jetMode_smul]
    change ((den⁻¹ : ℝ) : ℂ) • ofRealMode (RecoilInputs.rho r a) = _
    rw [RecoilInputs.rho_real hr.1.le]
    change den⁻¹ • den • unnormalized (1 - r ^ 2) a = _
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hd (A : Finset (PairIndex 2 3)) (i : Index) :
      (∑ a ∈ A, momentum r (1 / 2) a i) = minkowski (∑ a ∈ A, k a) (unit4 i) := by
    simp_rw [momentum_real hr]
    exact (minkowski_sum_left _ _ _).symm
  have hw (A : Finset (PairIndex 2 3)) (hA : A ∈ internal (PairIndex 2 3)) :
      internalInverseNumer r (1 / 2) (1 / 4) A = den * (squareMass k A)⁻¹ :=
    internalInverseNumer_real hr A hA
  have h := jetClearedTree_eq den (1 : ℝ) 2 (1 / 2) (-1)
    (fun A i => minkowski (∑ a ∈ A, k a) (unit4 i))
    (internalInverseNumer r (1 / 2) (1 / 4)) (fun A => (squareMass k A)⁻¹) u hw
  have hcard : Fintype.card (PairIndex 2 3) = 5 := by simp [PairIndex]
  simp only [hcard, hu] at h
  have ht := tree_eq_realJetTree unitVertexConstants k u
  simp only [unitVertexConstants_vertex, one_pow, div_one] at ht
  rw [show (2 : ℝ)⁻¹ = 1 / 2 from (one_div _).symm] at ht
  rw [show (fun a => jetModeMap Complex.ofRealHom (u a)) = _ from funext hu'] at ht
  rw [recoilClearedValue, jetClearedTreeOn_eq _ recoilSlots_toFinset,
    show (fun A i => ∑ a ∈ A, momentum r (1 / 2) a i) = _ from funext fun A => funext (hd A)]
  change (↑(jetClearedTree den 1 2 (1 / 2) (-1) _ _ _) : ℂ) = _
  rw [h, ← pow_mul, Complex.ofReal_mul, Complex.real_smul, ← ht]

theorem recoilClearedTarget_real {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    recoilClearedTarget r (1 / 4) = denominator r ^ 15 * unnormalizedValue r := by
  have h₁ : 1 - r ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)).ne'
  have h₂ : 1 + r ^ 2 ≠ 0 := (by positivity : 0 < 1 + r ^ 2).ne'
  unfold recoilClearedTarget unnormalizedValue
  rw [show (15 : ℕ) = 14 + 1 from rfl, pow_succ]
  rw [denominator]
  field_simp
  ring

theorem recoilUnit_of_cleared {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (h : recoilClearedValue r (1 / 2) (1 / 4) = recoilClearedTarget r (1 / 4)) :
    tree unitVertexConstants (fiveShape 1 (1 - r ^ 2)) (fiveScreen (1 - r ^ 2)) =
      fiveCoefficient unitVertexConstants 1 (1 - r ^ 2) := by
  apply (RecoilInputs.unit_value_iff _ unitVertexConstants_vertex r).mp
  apply (smul_right_inj (pow_ne_zero 15 (denominator_pos hr).ne')).mp
  rw [← recoilClearedValue_real hr, h, recoilClearedTarget_real hr, Complex.real_smul,
    Complex.ofReal_mul]

/-- A polynomial identity for the cleared evaluator yields the full recoil law
at the original physical coupling and any positive energy. -/
theorem recoil_of_cleared (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
    recoilClearedValue r (1 / 2) (1 / 4) = recoilClearedTarget r (1 / 4))
    (c : Constants) : Recoil c := by
  apply recoil_of_unit
  intro η hη
  obtain ⟨hr, hηr⟩ := recoil_parameter hη
  rw [hηr]
  have hu := recoilUnit_of_cleared hr (h _ hr)
  rw [tree_unit_vertex _ _ _ (by simp [PairIndex]), hu]
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  simp only [fiveCoefficient, unitVertexConstants_vertex, one_pow, one_mul,
    show Fintype.card (PairIndex 2 3) = 5 by simp [PairIndex]]
  ring

end

end QG.Scalar.Scattering
