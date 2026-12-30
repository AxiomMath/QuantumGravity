import QG.Scalar.Scattering.Trees.Vertices.WardQuarticTree

/-! Symmetry of the exact Euler tensor at arbitrary coefficient order. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel

namespace WardFrame

variable {R : Type} [CommRing R] (D : WardFrame R)

private theorem ricci_sub_flip (Γ : Index → Tensor R) (ht : TorsionFree Γ) (i j : Index) :
    D.ricci Γ i j - D.ricci Γ j i =
      D.diff i (Γ j).trace - D.diff j (Γ i).trace := by
  have ht' (a b c : Index) : Γ a b c = Γ c b a := ht b a c
  have hlin (a : Index) : (D.diff a (Γ j a i) - D.diff j (Γ a a i)) -
      (D.diff a (Γ i a j) - D.diff i (Γ a a j)) =
      D.diff i (Γ j a a) - D.diff j (Γ i a a) := by
    rw [ht' j a i, ht' a a i, ht' a a j]
    abel
  have hquad (a : Index) :
      (∑ b, Γ a a b * Γ j b i) = ∑ b, Γ a a b * Γ i b j :=
    Finset.sum_congr rfl fun b _ => by rw [ht' j b i]
  have ht'prod : (∑ a, ∑ b, Γ a a b * Γ j b i) = ∑ a, ∑ b, Γ a a b * Γ i b j :=
    Finset.sum_congr rfl fun a _ => hquad a
  have htr : (∑ a, ∑ b, Γ j a b * Γ a b i) = ∑ a, ∑ b, Γ i a b * Γ a b j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      rw [ht' b a i, ht' a b j, mul_comm]
  simp only [ricci, curvature, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply,
    dMat_apply, Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, htr, ht'prod,
    Matrix.trace, Matrix.diag, map_sum]
  have hd := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ => hlin a
  simp only [Finset.sum_sub_distrib] at hd
  linear_combination hd

theorem ricci_symm_of_volume (half V : R) (hhalf : half + half = 1) (hV : IsUnit V)
    {g h : Tensor R} (gh : g * h = 1) (hg : h * g = 1) (hv : V * V = -g.det)
    {Γ : Index → Tensor R} (hc : D.Compatible g Γ) (ht : TorsionFree Γ) : (D.ricci Γ)ᵀ = D.ricci Γ := by
  have hvd (i : Index) : D.diff i V = (Γ i).trace * V :=
    D.diff_volume i half V hhalf hV g h gh hg hv hc
  have htr (i j : Index) : D.diff i (Γ j).trace - D.diff j (Γ i).trace = 0 := by
    have he := D.commute i j V
    rw [hvd j, hvd i, D.product, D.product, hvd i, hvd j] at he
    apply hV.mul_right_cancel
    linear_combination he
  apply Matrix.ext
  intro i j
  exact sub_eq_zero.mp ((D.ricci_sub_flip Γ ht j i).trans (htr j i))

theorem metricEuler_symm (α half V : R) (hhalf : half + half = 1) (hV : IsUnit V)
    {g h : Tensor R} (hs : gᵀ = g) (hs' : hᵀ = h) (gh : g * h = 1) (hg : h * g = 1)
    (hv : V * V = -g.det) (φ : R) :
    (D.metricEuler α half V g h φ)ᵀ = D.metricEuler α half V g h φ := by
  have hR := D.ricci_symm_of_volume half V hhalf hV gh hg hv
    (D.connection_compatible half hhalf hs gh) (D.connection_torsionFree half hs)
  have hT : (D.scalarGradient φ)ᵀ = D.scalarGradient φ := by
    apply Matrix.ext
    intro i j
    exact mul_comm _ _
  simp only [metricEuler, traceAdjust, Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_sub,
    Matrix.transpose_mul, hR, hT, hs, hs', mul_assoc]

end WardFrame

namespace WardJet

variable {ι : Type} [DecidableEq ι]

theorem volume_isUnit_of_inverse {g h : WardFrame.Tensor (WardJet ι)} {V : WardJet ι}
    (gh : g * h = 1) (hv : V * V = -g.det) : IsUnit V := by
  have hd : IsUnit g.det := isUnit_iff_exists_inv.mpr
    ⟨h.det, by rw [← Matrix.det_mul, gh, Matrix.det_one]⟩
  apply isUnit_of_mul_isUnit_left (y := V)
  rw [hv]
  exact hd.neg

theorem canonical_data_inverse_volume (vertex : ℂ) (u : Finset ι → Mode) (hu : u ∅ = 0) :
    let G := jetMetric vertex u
    let g := matrixOfCoefficients G
    let h := matrixOfCoefficients (inverseMetricJet G)
    let V : WardJet ι := volumeFactorJetWithHalf (2 : ℂ)⁻¹ (metricDeterminantJet G)
    h * g = 1 ∧ g * h = 1 ∧ V * V = -g.det := by
  intro G g h V
  have hG : G ∅ = metricEta := by simp [G, jetMetric, hu]
  have hh : h * g = 1 := matrixOfCoefficients_inverse_left G hG
  refine ⟨hh, mul_eq_one_comm.mp hh, ?_⟩
  have he := (atOrigin (ι := ι)).map_det g
  change g.det ∅ = (matrixAtSlot ∅ g).det at he
  rw [matrixAtSlot_ofCoefficients, hG] at he
  have hds : (fun A => g.det A) = metricDeterminantJet G := funext (matrixOfCoefficients_det G)
  have hsqr := volume_square g.det (he.trans det_eta)
  rw [hds] at hsqr
  exact hsqr

theorem half_add_half (ι : Type) [DecidableEq ι] :
    (constant ((2 : ℂ)⁻¹) : WardJet ι) + constant ((2 : ℂ)⁻¹) = 1 := by
  rw [← map_add, show (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 by norm_num, map_one]

set_option maxHeartbeats 800000 in
theorem jetEulerAt_metric_symm (c : Constants) (k : ι → Four) (u : Finset ι → Mode)
    (hu : u ∅ = 0) (hs : ∀ B i j, (u B).1 i j = (u B).1 j i) (A : Finset ι) (i j : Index) :
    (jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) u A).1 i j =
    (jetEulerAt (c.vertex : ℂ) (2 / (c.vertex : ℂ)^2) (2 : ℂ)⁻¹ 1
      (derivativeMultiplier k) u A).1 j i := by
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v^2
  let half : ℂ := (2 : ℂ)⁻¹
  let D := momentumFrame k
  let G := jetMetric v u
  let g := matrixOfCoefficients G
  let h := matrixOfCoefficients (inverseMetricJet G)
  let V : WardJet ι := volumeFactorJetWithHalf half (metricDeterminantJet G)
  let φ : WardJet ι := fun B => (u B).2
  obtain ⟨hg, gh, hV⟩ := canonical_data_inverse_volume v u hu
  have hsg : gᵀ = g := by
    apply Matrix.ext
    intro a b
    ext B
    change G B b a = G B a b
    have hG : (G B)ᵀ = G B := by
      simp only [G, jetMetric, Matrix.transpose_add, Matrix.transpose_smul,
        show (u B).1ᵀ = (u B).1 from Matrix.ext fun i j => hs B j i]
      split <;> simp
    exact congrArg (fun M : CTensor => M a b) hG
  have he := D.metricEuler_symm (constant α) (constant half) V (half_add_half ι)
    (volume_isUnit_of_inverse gh hV) hsg (inverse_is_symmetric hsg gh) gh hg hV φ
  have hr := congrArg Prod.fst (eval_canonical_euler k v α u A)
  change matrixAtSlot A (constant v • D.metricEuler (constant α) (constant half) V g h φ) = _ at hr
  rw [← hr]
  rw [matrixAtSlot_constant_smul]
  have hcomp : D.metricEuler (constant α) (constant half) V g h φ i j =
      D.metricEuler (constant α) (constant half) V g h φ j i :=
    (congrArg (fun M : WardFrame.Tensor (WardJet ι) => M i j) he).symm
  change v * D.metricEuler (constant α) (constant half) V g h φ i j A =
    v * D.metricEuler (constant α) (constant half) V g h φ j i A
  rw [hcomp]

end WardJet
end QG.Scalar.Scattering
