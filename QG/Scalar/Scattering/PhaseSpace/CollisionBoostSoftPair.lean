import QG.Scalar.Scattering.PhaseSpace.CollisionBoostFrame
import QG.Scalar.Scattering.PhaseSpace.CollisionBoostSoftLeg

/-! The two nominal pairs of a reference mark have identical total
momentum. The additive gauge correction cancels exactly in their difference. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel Boson
open private nominal_pair_total from QG.Scalar.Scattering.SoftLimits.Packets.SoftBoostUniform
open private markFrame markFrame_nominal from QG.Scalar.Scattering.PhaseSpace.CollisionBoostFrame

private def softPull (L : Lorentz) (k : Space3) (a b : Axis) :
    (Axis → Axis → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ i, ∑ j, (↑(screenMap L k a i * screenMap L k b j) : ℂ) * f i j
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private def softPair (c : Constants) (P : Four) (n k : Space3) (a b : Axis) : ℂ :=
  ((softSum c P n (unitDirection k) a b / ‖k‖ : ℝ) : ℂ)

private def softLeg (p : Four) (k : Space3) (a b : Axis) : ℂ :=
  ((Tsoft p (unitDirection k) a b / ‖k‖ : ℝ) : ℂ)

private theorem softPair_eq (c : Constants) (P : Four) (n k : Space3) :
    let p (l : Fin 2) := boostTo P (nullVec (opposite (invariantMass P) n l))
    softPair c P n k = ((c.vertex/2 : ℝ) : ℂ) • (softLeg (p 0) k + softLeg (p 1) k) := by
  intro p
  funext i j
  simp only [softPair, softLeg, softSum, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, p, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_add]
  ring

private theorem softPair_boost (L : Lorentz) (c : Constants) {P : Four} (hP : P ∈ futureCone)
    {k : Space3} (hk : k ≠ 0) (a b : Axis) :
    ∃ z : ℂ, ∀ n : Space3, ‖n‖ = 1 →
      softPair c P n k a b =
        softPull L k a b (softPair c (L.L P) (markFrame L P hP n) (momentumMap L k)) + z := by
  obtain ⟨D,hD,hLeg⟩ := exists_softLeg_boost_correction L hk a b
  refine ⟨((c.vertex/2 : ℝ) : ℂ) * D P, fun n hn => ?_⟩
  let p (l : Fin 2) := boostTo P (nullVec (opposite (invariantMass P) n l))
  have hsum : D P = D (p 0) + D (p 1) := by
    rw [← hD, show p 0 + p 1 = P from nominal_pair_total P hP n hn]
  have he (l : Fin 2) : softLeg (p l) k a b =
      softPull L k a b (softLeg (L.L (p l)) (momentumMap L k)) + D (p l) := by
    apply hLeg
    exact ((pairBoost P hP).metric _ _).trans (minkowski_null_self _)
  simp only [softPair_eq, map_smul, map_add, markFrame_nominal L hP, hsum,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [he, he]
  ring

theorem softSum_difference_boost (L : Lorentz) (c : Constants) {P : Four} (hP : P ∈ futureCone)
    {k : Space3} (hk : k ≠ 0) (n n' : Space3) (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (a b : Axis) :
    let R := markFrame L P hP
    let k' := momentumMap L k
    let diff (Q : Four) (u v l : Space3) := softSum c Q u (unitDirection l) -
      softSum c Q v (unitDirection l)
    ((diff P n n' k a b / ‖k‖ : ℝ) : ℂ) =
      ∑ i, ∑ j, (↑(screenMap L k a i * screenMap L k b j) : ℂ) *
        ↑(diff (L.L P) (R n) (R n') k' i j / ‖k'‖) := by
  intro R k' diff
  obtain ⟨z,h⟩ := softPair_boost L c hP hk a b
  have he (Q : Four) (u v l : Space3) (i j : Axis) :
      ((diff Q u v l i j / ‖l‖ : ℝ) : ℂ) = softPair c Q u l i j - softPair c Q v l i j := by
    simp only [diff, Matrix.sub_apply, sub_div, Complex.ofReal_sub, softPair]
  simp_rw [he]
  rw [h n hn, h n' hn', add_sub_add_right_eq_sub, ← map_sub]
  rfl

end QG.Scalar.Scattering
