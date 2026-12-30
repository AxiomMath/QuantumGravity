import QG.Approximation.Symbols.Deviation

/-! One angular width and one Gram neighborhood for all finite slot assignments on the entire parameter box. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {n a b g s : ℕ} {ε : ℝ}

namespace Arrangement
variable (P : Arrangement a b n) (D : Direction) (c : Constants) (A : ℕ)
  (z : Grid n g s)

def accurate (x : Table n g s a b) (ε : ℝ) (σ : Fin n → Fin n) (y : Grid n g s)
    (θ : Box a b) (k : Momenta n) :=
  σ = id ∧ ‖(↑(P.constant c A z) : ℂ)⁻¹ * P.output D c A z y θ k -
    ↑(x y θ)‖ < ε

theorem selection {u : C(Box a b,ℝ)} (hu : P.represents D z u) (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ σ y, ∀ θ : Box a b, ∀ k : Momenta n,
      dist (gram k) (gram P.center) < δ →
      (∀ i, Profile.weight a b δ (P.center (σ i)) (k i) ≠ 0) →
      P.accurate D c A z (datum z u) ε σ y θ k := by
  simp only [eventually_all]
  intro σ y
  let S : Set (Box a b × Momenta n) := univ ×ˢ P.shellSet σ
  let U := {x : Box a b × Momenta n | P.accurate D c A z (datum z u) ε σ y x.1 x.2}
  have hs : IsCompact S := isCompact_univ.prod (P.shell_compact σ)
  have ho : IsOpen U := by
    by_cases hσ : σ = id
    · simp only [U,accurate,hσ,true_and]
      exact isOpen_lt ((continuous_const.mul (P.output_continuous D c A z y)).sub
        (Complex.continuous_ofReal.comp ((datum z u y).continuous.comp continuous_fst))).norm
        continuous_const
    simp only [U,accurate,hσ,false_and]
    exact isOpen_empty
  have hdev : ContinuousOn (fun x => P.deviation σ x.2) S :=
    (P.deviation_continuous σ).comp continuous_snd.continuousOn (fun _ hx => hx.2)
  have hpos (x : Box a b × Momenta n) (_ : x ∈ S) : 0 ≤ P.deviation σ x.2 :=
    add_nonneg dist_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have he (x : Box a b × Momenta n) (hx : x ∈ S) (h : P.deviation σ x.2 = 0) : x ∈ U := by
    obtain ⟨hσ,hk⟩ := P.deviation_zero σ _ hx.2 h
    refine ⟨hσ,?_⟩
    rw [P.output_center D c A z hu y x.1 x.2 hk,Complex.ofReal_mul,inv_mul_cancel_left₀
      (Complex.ofReal_ne_zero.mpr (P.constant_ne c A z)),sub_self,norm_zero]
    exact hε
  have hc := compact_selection hs ho hdev hpos he
  obtain ⟨δ,hδ,hc'⟩ := (nhdsGT_basis (0:ℝ)).eventually_iff.mp hc
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / (1 + n*2) by positivity)] with t ht
  intro θ k hd hw
  have hne (i : Fin n) := mul_ne_zero_iff.mp (hw i)
  have hm : k ∈ P.shellSet σ := fun i =>
    shell_support (zero_lt_one.trans_le (outerSpan_ge a b)) (P.nonzero _) (hne i).1
  have hsum : ∑ i, angleError (P.center (σ i)) (k i) ≤ n * (2*t) := by
    have ha := Finset.sum_le_card_nsmul Finset.univ
      (fun i => angleError (P.center (σ i)) (k i)) (2*t)
      (fun i _ => (aperture_support ht.1 (hne i).2).le)
    simpa only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using ha
  have ht' := (lt_div_iff₀ (by positivity : (0:ℝ) < 1 + n*2)).mp ht.2
  have hdt : t*(1+n*2) ∈ Ioo 0 δ := ⟨by have := ht.1; positivity,ht'⟩
  refine hc' hdt (θ,k) ⟨mem_univ _,hm⟩ ?_
  unfold deviation
  dsimp only
  linarith

end Arrangement
end QG.Approximation
