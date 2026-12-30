import QG.Oscillator.Schwartz
import Mathlib.Data.Fin.Rev

/-! Weyl quantization on Schwartz space and its graph closure. -/

noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QG.Oscillator
open ScalarModel

variable {n : ℕ} {hbar : ℝ}

private def schwartzWord (hbar : ℝ) (l : List (Variable n)) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  l.foldr (schwartzCanonical hbar) f

private theorem coe_schwartzWord (l : List (Variable n)) (f : SchwartzMap (Coord n) ℂ) :
    (schwartzWord hbar l f : Wave n) = l.foldr (canonical hbar) f := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext x
    change schwartzCanonical hbar v (schwartzWord hbar l f) x = canonical hbar v (l.foldr (canonical hbar) f) x
    rw [schwartzCanonical_apply, ih]

/-- The Weyl average of a monomial over permutations of its positions. -/
def schwartzOrder (hbar : ℝ) (l : List (Variable n)) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  (l.length.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin l.length),
    schwartzWord hbar (List.ofFn fun i => l[σ i]) f

theorem schwartzOrder_apply (hbar : ℝ) (l : List (Variable n))
    (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    schwartzOrder hbar l f x = orderedMonomial hbar l f x := by
  simp only [schwartzOrder, orderedMonomial, smul_apply, sum_apply, coe_schwartzWord,
    smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

/-- The actual Weyl polynomial acting on Schwartz space. -/
def schwartzQuantize (hbar : ℝ) (q : SymbolPoly n) (f : SchwartzMap (Coord n) ℂ) :
    SchwartzMap (Coord n) ℂ :=
  (q.map fun m => (m.1 : ℂ) • schwartzOrder hbar m.2 f).sum

theorem schwartzQuantize_apply (hbar : ℝ) (q : SymbolPoly n)
    (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    schwartzQuantize hbar q f x = quantize hbar q f x := by
  induction q with
  | nil => rfl
  | cons m q ih =>
    change ((m.1 : ℂ) • schwartzOrder hbar m.2 f + schwartzQuantize hbar q f) x =
      (m.1 : ℂ) * orderedMonomial hbar m.2 f x + quantize hbar q f x
    rw [add_apply, smul_apply, smul_eq_mul, schwartzOrder_apply, ih]

private theorem schwartzWord_reverse_inner (l : List (Variable n))
    (f g : SchwartzMap (Coord n) ℂ) :
    ⟪(schwartzWord hbar l f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, (schwartzWord hbar l.reverse g).toLp 2 volume⟫_ℂ := by
  induction l generalizing g with
  | nil => rfl
  | cons v l ih =>
    have hr : schwartzWord hbar (v :: l).reverse g = schwartzWord hbar l.reverse (schwartzCanonical hbar v g) := by
      rw [List.reverse_cons, schwartzWord, List.foldr_append]
      rfl
    rw [hr]
    change ⟪(schwartzCanonical hbar v (schwartzWord hbar l f)).toLp 2 volume, g.toLp 2 volume⟫_ℂ = _
    rw [schwartzCanonical_symmetric, ih]

private theorem reverse_ofFn {α : Type*} {m : ℕ} (f : Fin m → α) :
    (List.ofFn f).reverse = List.ofFn (f ∘ Fin.revPerm) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, Function.comp_apply,
    Fin.revPerm_apply]
  apply congrArg f
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

/-- The Weyl average is symmetric in the Lebesgue L² inner product. -/
theorem schwartzOrder_symmetric (hbar : ℝ) (l : List (Variable n))
    (f g : SchwartzMap (Coord n) ℂ) :
    ⟪(schwartzOrder hbar l f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, (schwartzOrder hbar l g).toLp 2 volume⟫_ℂ := by
  let T := SchwartzMap.toLpCLM ℂ (E := Coord n) ℂ 2 volume
  change ⟪T (schwartzOrder hbar l f), T g⟫_ℂ = ⟪T f, T (schwartzOrder hbar l g)⟫_ℂ
  simp only [schwartzOrder, map_smul, map_sum, inner_smul_left, inner_smul_right,
    map_inv₀, Complex.conj_natCast, sum_inner, inner_sum]
  congr 1
  simp only [SchwartzMap.toLpCLM_apply, T, schwartzWord_reverse_inner, reverse_ofFn]
  exact Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin l.length)))
    (fun (σ : Equiv.Perm (Fin l.length)) =>
      ⟪f.toLp 2 volume, (schwartzWord hbar (List.ofFn fun i => l[σ i]) g).toLp 2 volume⟫_ℂ)

/-- Real Weyl polynomials are symmetric on the Lebesgue Schwartz domain. -/
theorem schwartzQuantize_symmetric (hbar : ℝ) (q : SymbolPoly n)
    (f g : SchwartzMap (Coord n) ℂ) :
    ⟪(schwartzQuantize hbar q f).toLp 2 volume, g.toLp 2 volume⟫_ℂ =
      ⟪f.toLp 2 volume, (schwartzQuantize hbar q g).toLp 2 volume⟫_ℂ := by
  let T := SchwartzMap.toLpCLM ℂ (E := Coord n) ℂ 2 volume
  induction q with
  | nil =>
    change ⟪T 0, T g⟫_ℂ = ⟪T f, T 0⟫_ℂ
    simp
  | cons m q ih =>
    change ⟪T ((m.1 : ℂ) • schwartzOrder hbar m.2 f + schwartzQuantize hbar q f), T g⟫_ℂ =
      ⟪T f, T ((m.1 : ℂ) • schwartzOrder hbar m.2 g + schwartzQuantize hbar q g)⟫_ℂ
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, T, SchwartzMap.toLpCLM_apply, ih,
      schwartzOrder_symmetric]

theorem schwartzQuantize_realize (hh : 0 < hbar) (q : SymbolPoly n) (p : CorePoly n) :
    schwartzQuantize hbar q (schwartzRealize hh p) = schwartzRealize hh (polyQuant hbar q p) := by
  ext x
  rw [schwartzQuantize_apply, schwartzRealize_apply]
  have hf : (schwartzRealize hh p : Wave n) = realize hbar p := rfl
  rw [hf, quantize_realize hh]

theorem polyQuant_symmetric (hh : 0 < hbar) (q : SymbolPoly n) (p r : CorePoly n) :
    ⟪(schwartzRealize hh (polyQuant hbar q p)).toLp 2 volume, (schwartzRealize hh r).toLp 2 volume⟫_ℂ =
      ⟪(schwartzRealize hh p).toLp 2 volume, (schwartzRealize hh (polyQuant hbar q r)).toLp 2 volume⟫_ℂ := by
  simpa only [schwartzQuantize_realize hh] using
    schwartzQuantize_symmetric hbar q (schwartzRealize hh p) (schwartzRealize hh r)

private theorem graph_mem_iff {H : Hilbert} (A : PartialOp H) (v w : H.E) :
    Graph A v w ↔ (v, w) ∈ A.graph := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨hv, hw⟩
    exact ⟨⟨v, hv⟩, rfl, hw⟩
  · rintro ⟨⟨x, hx⟩, rfl, hw⟩
    exact ⟨hx, hw⟩

private theorem eq_toLp_of_represents {H : Hilbert} {U : H.E ≃ₗᵢ[ℂ] Osc n} {v : H.E}
    {f : SchwartzMap (Coord n) ℂ} (hf : Represents U v f) : U v = f.toLp 2 volume := by
  change (U v : Coord n → ℂ) =ᵐ[volume] (f : Wave n) at hf
  exact Lp.ext (hf.trans (f.coeFn_toLp 2 volume).symm)

/-- The Schwartz realization closes to the same self-adjoint graph as the Hermite core. -/
theorem schwartz_closure {H : Hilbert} {A : PartialOp H} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    (hh : 0 < hbar) (q : SymbolPoly n) (hA : IsSelfAdjoint A)
    (hcore : OnCore A U hbar (fun f w => Represents U w (quantize hbar q f))) :
    ∀ v w, Graph A v w ↔ (v, w) ∈ closure {a : H.E × H.E | ∃ f : SchwartzMap (Coord n) ℂ,
      Represents U a.1 f ∧ Represents U a.2 (quantize hbar q f)} := by
  let C := {a : H.E × H.E | ∃ f, Hermite hbar f ∧ Represents U a.1 f ∧ Represents U a.2 (quantize hbar q f)}
  let S := {a : H.E × H.E | ∃ f : SchwartzMap (Coord n) ℂ,
    Represents U a.1 f ∧ Represents U a.2 (quantize hbar q f)}
  have hCS : C ⊆ S := by
    rintro a ⟨f, hf, ha, hb⟩
    obtain ⟨p, rfl⟩ := hermite_iff.mp hf
    exact ⟨schwartzRealize hh p, ha, hb⟩
  have hsymm (a b : H.E × H.E) (ha : a ∈ S) (hb : b ∈ S) : ⟪b.2, a.1⟫_ℂ = ⟪b.1, a.2⟫_ℂ := by
    obtain ⟨f, hf, hQf⟩ := ha
    obtain ⟨g, hg, hQg⟩ := hb
    have hRf : Represents U a.2 (schwartzQuantize hbar q f) := by
      simpa only [Represents, schwartzQuantize_apply] using hQf
    have hRg : Represents U b.2 (schwartzQuantize hbar q g) := by
      simpa only [Represents, schwartzQuantize_apply] using hQg
    rw [← U.inner_map_map b.2 a.1, ← U.inner_map_map b.1 a.2,
      eq_toLp_of_represents hRg, eq_toLp_of_represents hf, eq_toLp_of_represents hg,
      eq_toLp_of_represents hRf, schwartzQuantize_symmetric]
  have hSA : S ⊆ (A.graph : Set (H.E × H.E)) := by
    intro a ha
    rw [← LinearPMap.isSelfAdjoint_def.mp hA, LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain]
    apply (Submodule.mem_adjoint_iff _ _).mpr
    intro v w hvw
    apply sub_eq_zero.mpr
    have hclosed : IsClosed {b : H.E × H.E | ⟪b.2, a.1⟫_ℂ = ⟪b.1, a.2⟫_ℂ} :=
      isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
    have hC : C ⊆ {b : H.E × H.E | ⟪b.2, a.1⟫_ℂ = ⟪b.1, a.2⟫_ℂ} :=
      fun b hb => hsymm a b ha (hCS hb)
    exact closure_minimal hC hclosed ((hcore.2 v w).mp ((graph_mem_iff A v w).mpr hvw))
  intro v w
  change Graph A v w ↔ (v, w) ∈ closure S
  exact ⟨fun hvw => closure_mono hCS ((hcore.2 v w).mp hvw),
    fun hvw => (graph_mem_iff A v w).mpr (closure_minimal hSA hA.isClosed hvw)⟩

end QG.Oscillator
