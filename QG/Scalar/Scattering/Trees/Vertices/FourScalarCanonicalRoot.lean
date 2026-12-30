import QG.Scalar.Scattering.Trees.Vertices.FourScalarRoot
import QG.Scalar.Scattering.Trees.Vertices.FourScalarPairField
import QG.Scalar.Scattering.Trees.Vertices.WardStationaryTree

/-! Root extraction for the actual recursive Einstein–scalar tree. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Scattering
open ScalarModel WardJet

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 1000000 in
theorem scalar_tree_root (c : Constants) (k : ι → Four) (l : ι)
    (hcard : Fintype.card ι = 4) (hzero : (∑ a, k a) = 0)
    (hnull : ∀ a, minkowski (k a) (k a) = 0)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0) :
    tree c k (fun _ => scalarMode) =
      (wardEuler c k (wardPartial c k (fun _ => scalarMode) 1) (Finset.univ.erase l)).2 := by
  let d := derivativeMultiplier k
  let v : ℂ := c.vertex
  let α : ℂ := 2 / v^2
  let t : ℂ := (2 : ℂ)⁻¹
  let u : ι → Mode := fun _ => scalarMode
  let U := wardPartial c k u 1
  let G := jetMetric v U
  let H := inverseMetricJet G
  let g := matrixOfCoefficients G
  let h := matrixOfCoefficients H
  let φ : WardJet ι := fun A => (U A).2
  let V : WardJet ι := volumeFactorJetWithHalf t (metricDeterminantJet G)
  let D := momentumFrame k
  have hv : v ≠ 0 := by
    change (c.vertex : ℂ) ≠ 0
    exact_mod_cast (vertex_pos c).ne'
  have hs (a : ι) (i j : Index) : (u a).1 i j = (u a).1 j i := by simp [u, scalarMode]
  have hfree (a : ι) : wardEuler c k (jetSeed u) {a} = 0 := by
    apply seedEuler_null c k u a (hnull a) (hs a) <;> simp [u, scalarMode, flatTrace]
  have hU₀ : U ∅ = 0 := wardPartial_momentum_zero c k u 1
  have hU₁ (a : ι) : U {a} = u a := wardPartial_atSingleton c k u 1 a
  have hUs (A : Finset ι) : (U A).1ᵀ = (U A).1 :=
    Matrix.ext fun i j => wardPartial_symm c k u hs 1 A j i
  have hsg : gᵀ = g := by
    apply Matrix.ext
    intro i j
    ext A
    change G A j i = G A i j
    have he : (G A)ᵀ = G A := by
      simp only [G, jetMetric, Matrix.transpose_add, Matrix.transpose_smul, hUs]
      split <;> simp
    exact congrArg (fun M : CTensor => M i j) he
  obtain ⟨hh, hg, hV⟩ := canonical_data_inverse_volume v U hU₀
  have hE (A : Finset ι) (hA : A.card ≤ 2) : wardEuler c k U A = 0 :=
    wardPartial_stationary c k u hs hfree 1 (by omega)
      (fun B hB hB' => hpair B (by omega)) A (by omega)
  have hEr (A : Finset ι) (hA : A.card ≤ 2) (i j : Index) :
      D.metricEuler (constant α) (constant t) V g h φ i j A = 0 := by
    have he := (eval_canonical_euler k v α U A).trans (hE A hA)
    have he' := congrArg (fun M : Mode => M.1 i j) he
    change (constant (ι := ι) v * D.metricEuler (constant α) (constant t) V g h φ i j) A = 0 at he'
    rw [constant_mul_apply] at he'
    exact (mul_eq_zero.mp he').resolve_left hv
  have hg₁ : matrixAtSlot {l} g = 0 := by
    rw [matrixAtSlot_ofCoefficients]
    simp [G, jetMetric, hU₁, u, scalarMode]
  have hφ (A : Finset ι) : (omitLabel l φ - φ) A = if A = {l} then -1 else 0 := by
    rw [WardJet.sub_apply, omitLabel_apply]
    change (if l ∈ A then 0 else (wardPartial c k (fun _ => scalarMode) 1 A).2) -
      (wardPartial c k (fun _ => scalarMode) 1 A).2 = _
    rw [scalar_wardPartial_scalar]
    by_cases hm : l ∈ A
    · rw [ite_eq_left hm]
      by_cases hc : A.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
        have ha := Finset.mem_singleton.mp hm
        subst a
        simp
      · have hne : A ≠ {l} := by intro he; apply hc; simp [he]
        simp [hc, hne]
    · have hne : A ≠ {l} := by intro he; apply hm; simp [he]
      simp [hm, hne]
  have htop (i : Index) : d Finset.univ i = 0 := by simp [d, derivativeMultiplier, hzero, minkowski]
  have hhalf : (constant t : WardJet ι) + constant t = 1 := by
    rw [← map_add, show t + t = 1 by norm_num [t], map_one]
  have hL := quartic_density_scalar_root k l α t hcard htop hhalf hsg hh hg hV hg₁ hφ hEr
  rw [tree_eq_jetTree, jetTree, hcard]
  change jetLagrangianAt v α t 1 d U Finset.univ = _
  rw [← eval_canonical_density k v α U Finset.univ]
  exact hL.trans (congrArg Prod.snd (eval_canonical_euler k v α U (Finset.univ.erase l)))

end QG.Scalar.Scattering
