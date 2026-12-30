import QG.Approximation.Regulators.Padding
import QG.Oscillator.PartialJets
import QG.Oscillator.Family

/-! The form norm at degree 2k, uniformly on the full Hermite core. Apply the real word estimate to each unit monomial before taking the coefficients. -/

noncomputable section
open Finset Filter MvPolynomial
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {H : Hilbert} {hbar : ℝ} {n k : ℕ} {X : Type*} [TopologicalSpace X]
    {P : X → PhasePoly n}

theorem form_scale (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (hP : SymbolFamily P) (hd : ∀ x, (P x).totalDegree ≤ 2*k) (x : X) :
    ∃ D : X → ℝ, Continuous D ∧ D x = 0 ∧ ∀ y p,
      |quadratic hh U p (weyl hbar (P x)) - quadratic hh U p (weyl hbar (P y))| ≤
        D y * quadratic hh U p (weight hh U (powerWeight k)) := by
  classical
  let mmax : Variable n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 2*k
  let t := (Finset.Icc 0 mmax).filter (fun m => m.degree ≤ 2*k)
  have he (y : X) : P y = ∑ m ∈ t, (P y).coeff m • (monomial m 1 : PhasePoly n) := by
    simp only [smul_monomial,smul_eq_mul,mul_one]
    refine (as_sum (P y)).trans (Finset.sum_subset ?_
      (fun m _ hm => by rw [notMem_support_iff.mp hm,map_zero]))
    intro m hm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨fun _ => Nat.zero_le _,fun i => ?_⟩,
      (le_totalDegree hm).trans (hd y)⟩
    change m i ≤ 2*k
    exact (le_degreeOf_of_mem_support i hm).trans ((degreeOf_le_totalDegree _ i).trans (hd y))
  choose q hq hl using fun m => symbol_list_of_conjSymbol_eq
    (monomial m 1 : PhasePoly n) (by simp [conjSymbol])
  obtain ⟨K,_,hK⟩ := polyQuant_form_bound hh U k
  let D (y : X) := ∑ m ∈ t, ‖(P x).coeff m - (P y).coeff m‖ * (K * coeffNorm (q m))
  refine ⟨D,continuous_finsetSum _ (fun m _ =>
    (continuous_const.sub (hP.coeff m)).norm.mul continuous_const),by simp [D],?_⟩
  intro y p
  let L := (innerSL ℂ (core hh U p)).toLinearMap.comp ((core hh U).comp
    ((LinearMap.applyₗ' ℂ p).comp (weyl hbar)))
  change |(L (P x)).re - (L (P y)).re| ≤ _
  rw [← Complex.sub_re,quadratic_apply,powerWeight_form]
  refine (Complex.abs_re_le_norm _).trans ?_
  have hs (z : X) : L (P z) = ∑ m ∈ t, (P z).coeff m • L (monomial m 1) := by
    conv_lhs => rw [he z,map_sum]
    exact Finset.sum_congr rfl fun m _ => map_smul _ _ _
  unfold D
  rw [hs,hs,← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm' : (monomial m 1 : PhasePoly n).totalDegree ≤ 2*k := by
    rw [totalDegree_monomial _ one_ne_zero]
    exact (mem_filter.mp hm).2
  have hb := hK (q m) (fun a ha => (hl m a ha).trans hm') p
  rw [polyQuant_eq_weyl,hq] at hb
  rw [← sub_smul,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

theorem floor_units (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)
    (k : ℕ) (p : CorePoly n) :
    ‖core hh U p‖^2 ≤ quadratic hh U p (weight hh U (powerWeight k)) := by
  have h := weight_form_le hh U (a := fun _ => 1) (b := powerWeight k)
    (fun _ => one_le_pow₀ (by simp)) p
  rw [weight_one,Module.End.one_apply] at h
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (core hh U p)).symm.le.trans h

end QG.Approximation
