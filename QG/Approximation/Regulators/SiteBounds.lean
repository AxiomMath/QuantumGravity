import QG.Approximation.Regulators.SharedWall

/-! The first lower bound on the closed raw graph and the second on the shifted energy graph. Both comparisons use the true attained eigenvalue. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
  (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

def numberTerm (v : H.E) (m : Occupation n) : ℝ :=
  level m * ‖⟪occupationBasis hh U m,v⟫_ℂ‖^2

theorem occupation_inner (m : Occupation n) (p : CorePoly n) :
    ⟪occupationBasis hh U m,core hh U p⟫_ℂ = (polyBasis hh U).repr p m := by
  have he : ((innerSL ℂ (occupationBasis hh U m)).toLinearMap.comp (core hh U)) =
      (polyBasis hh U).coord m := by
    apply (polyBasis hh U).ext
    intro k
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
      LinearMap.comp_apply, polyBasis_apply, ← occupationBasis_apply hh U]
    change ⟪occupationBasis hh U m,occupationBasis hh U k⟫_ℂ = _
    simp only [orthonormal_iff_ite.mp (occupationBasis hh U).orthonormal,
      eq_comm (a := m) (b := k)]
  exact DFunLike.congr_fun he p

theorem number_sum_le (s : Finset (Occupation n)) (p : CorePoly n) :
    ∑ m ∈ s, numberTerm hh U (core hh U p) m ≤
      quadratic hh U p (weight hh U (fun m => (level m : ℝ))) := by
  classical
  rw [quadratic_apply, weight_form]
  simp_rw [numberTerm, occupation_inner]
  let t := ((polyBasis hh U).repr p).support
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₁ := s) (s₂ := t))
    (fun _ _ _ => by positivity)).trans_eq (sum_subset subset_union_right ?_).symm
  intro m _ hm
  simp [Finsupp.notMem_support_iff.mp hm]

theorem number_floor {β : ℝ} (hβ : 0 < β) {T : PartialOp H} {q : SymbolPoly n}
    (hT : OnCore T U hbar (fun f y => Represents U y (quantize hbar q f)))
    (hp : ∀ p, β * quadratic hh U p (weight hh U (fun m => (level m : ℝ))) ≤
      quadratic hh U p (polyQuant hbar q)) {v w : H.E} (hx : Graph T v w) :
    Summable (numberTerm hh U v) ∧ β * ∑' m, numberTerm hh U v m ≤ (⟪v,w⟫_ℂ).re := by
  have hb (s : Finset (Occupation n)) :
      ∑ m ∈ s, numberTerm hh U v m ≤ (⟪v,w⟫_ℂ).re / β := by
    apply core_closed hh U hT (S := {z | (∑ m ∈ s, numberTerm hh U z.1 m)
      ≤ (⟪z.1,z.2⟫_ℂ).re / β}) _ _ hx
    · exact isClosed_le (continuous_finsetSum _ fun m _ =>
        continuous_const.mul (((continuous_const.inner (𝕜 := ℂ) continuous_fst).norm).pow _))
        ((Complex.continuous_re.comp (continuous_fst.inner (𝕜 := ℂ) continuous_snd)).div_const _)
    · intro p
      exact (number_sum_le hh U s p).trans
        ((le_div_iff₀' hβ).mpr (hp p))
  have h0 : 0 ≤ numberTerm hh U v := fun m => by
    change 0 ≤ (level m : ℝ) * ‖⟪occupationBasis hh U m,v⟫_ℂ‖^2
    positivity
  exact ⟨summable_of_sum_le h0 hb, (le_div_iff₀' hβ).mp (Real.tsum_le_of_sum_le h0 hb)⟩

theorem bottom_floor {g s : ℕ} {A : ScalarModel.Oscillator H hbar g s}
    {r : H.E} {κ Δ : ℝ} (h : Cutoffs.Trial A r κ Δ) :
    κ ≤ A.bottom := by
  have he := h.floor _ _ A.attained
  have hb := norm_inner_le_norm (𝕜 := ℂ) r A.dyn.S.vacuum
  rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq, Cutoffs.vacuumNorm, one_pow,
    mul_one, mul_one] at he
  rw [h.unit, Cutoffs.vacuumNorm, one_mul] at hb
  exact le_trans (le_add_of_nonneg_right (mul_nonneg h.gap.le (sub_nonneg.mpr
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) hb 2)))) he

variable {c : Constants} {p : Plan c} {q : Degrees} {g : References p}

def refVector (g : References p) (a : Site) : (p.H a).E :=
  core c.quantum (p.coordinates a) (g a).r

namespace PaddedStages
variable (h : PaddedStages p q g)
include h

theorem finite_ground (hw : WallFits q g p.series.wall) (a : Site) (j : ℕ) (ha : InBox j a)
    (d : ℕ) (hd : Even d) (had : q.J (max (counts a).index j) ≤ d) (w : Wall) :
    let A := atDegree p (refVector g) a d hd w
    A.bottom ∈ Set.Icc (g a).κ (g a).limit ∧ A.dyn.simple ∧
    7 / 8 ≤ ‖Cutoffs.groundProjection A.dyn (refVector g a)‖ ^ 2 ∧
    0 < (⟪refVector g a,A.dyn.S.vacuum⟫_ℂ).re ∧
    ∀ v y, Graph A.dyn.energy.operator v y → ⟪v,A.dyn.S.vacuum⟫_ℂ = 0 →
      (7 * (g a).Δ / 8) * ‖v‖ ^ 2 ≤ (⟪v,y⟫_ℂ).re := by
  have hm := atDegree_model p (refVector g) a d hd w
  have ht := (h.core_trial hw a j ha d hd had w).trial hm.wall
  obtain ⟨hs,hp,_,ho⟩ := hm.oriented_overlap_of_trial ht
  exact ⟨⟨bottom_floor ht, ht.cap⟩,hs,hp,ho,fun _ _ => ht.separated⟩

theorem finite_number (a : Site) (j : ℕ) (ha : InBox j a)
    (d : ℕ) (hd : Even d) (had : q.J (max (counts a).index j) ≤ d) (w : Wall) :
    let A := atDegree p (refVector g) a d hd w
    ∀ v y, Graph A.dyn.energy.operator v y →
      Summable (numberTerm c.quantum (p.coordinates a) v) ∧
      (g a).rate * ∑' m, numberTerm c.quantum (p.coordinates a) v m ≤
        (⟪v,y⟫_ℂ).re + A.bottom * ‖v‖ ^ 2 := by
  intro A v y hy
  have hr := (A.shifted _ _).mp hy
  have h0 := (q.increasing.monotone (le_max_left _ _)).trans had
  have hb := ha.mono ((le_of_max_le_right (q.stage_ge had)).trans (Nat.le_succ _))
  obtain ⟨_,_,_,_,ht⟩ := h.bare (counts a) hd h0
  have hl := (ht a rfl hb).1.trial
  have ht' := (atDegree_model p (refVector g) a d hd w).wall
  have hr' := number_floor c.quantum (p.coordinates a) (g a).positive ht'.onCore
    (fun u => by
      refine le_trans ((le_max_left _ _).trans (hl.lower u)) ?_
      change quadratic _ _ _ (polyQuant _ _) ≤ _
      rw [addWall_quant, map_add, quadratic_apply _ _ _ (_ • _), LinearMap.smul_apply,
        map_smul, inner_smul_right, Complex.re_ofReal_mul]
      have hw := zero_lt_one.trans_le w.property.1
      exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hw.le (p.series.confine d).1.le)
        (radial_nonneg c.quantum (p.coordinates a) (d/2+1) u))) hr
  rwa [inner_add_right, Complex.add_re, ← Complex.coe_smul, inner_smul_right,
    Complex.re_ofReal_mul, ← RCLike.re_to_complex (x := ⟪v,v⟫_ℂ), inner_self_eq_norm_sq] at hr'

end PaddedStages
end QG.Approximation
