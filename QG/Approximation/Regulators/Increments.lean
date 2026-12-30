import QG.Approximation.Regulators.TrialBlocks

/-! Extract each individual odd-even pair on old counts. A single sequence of positive scales works on every enlarged box and every core vector. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel Construction QG.Oscillator QG.Geometry

variable {n k j : ℕ} {hbar μ : ℝ}

theorem padded_succ (T : CoreOp n) (E : ℕ → CoreOp n) (h : k ≤ j) :
    Reference.padded hbar T k (j+1) μ E =
      Reference.padded hbar T k j μ E + μ • (radialOp hbar (j+1) + E (j+1)) := by
  have hset : Ioc k (j+1) = insert (j+1) (Ioc k j) := by
    ext m
    simp only [mem_Ioc,mem_insert]
    omega
  rw [Reference.padded,Reference.padded,hset,sum_insert (by simp), add_comm (_ + _) (∑ _ ∈ _, _),
    smul_add,add_assoc]

variable {c : Constants} {p : Plan c} {q : Degrees} {a : Site} {i : ℕ}

theorem BlockIdentity.increment {T : CoreOp (a.g+a.s)} {E : ℕ → CoreOp (a.g+a.s)}
    (h : BlockIdentity p q a i μ T E)
    (ha : (counts a).index ≤ i) (hb : InBox (i+1) a)
    (hj : 2*j+2 ∈ q.block i) :
    (j+1 ∈ Ioc (q.J i/2) (q.J (i+1)/2)) ∧
      bareOp p a (2*(j+1)) = bareOp p a (2*j) +
        μ • (radialOp c.hbar (j+1) + E (j+1)) := by
  obtain ⟨hl,hu⟩ := q.mem_block.mp hj
  have hJ := Nat.two_mul_div_two_of_even (q.even i)
  obtain ⟨hT,he⟩ := h.2 ha hb
  have prev : bareOp p a (2*j) = Reference.padded c.hbar T (q.J i/2) j μ E := by
    rcases (show q.J i ≤ 2*j by omega).eq_or_lt with h0|h0
    · rw [← h0, ← hT, Reference.padded, show q.J i/2 = j by omega]
      simp
    simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using
      he _ (even_two_mul j) h0 (by omega)
  refine ⟨mem_Ioc.mpr (by omega),?_⟩
  rw [he _ (even_two_mul (j+1)) (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide),
    prev, padded_succ _ _ (by omega)]

/-- Positive visit indices start at one. The scale at zero is unused. -/
structure Paired (p : Plan c) (q : Degrees) (μ : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < μ (i+1)
  pair : ∀ i a, (counts a).index ≤ i → InBox (i+1) a → ∀ j, 2*j+2 ∈ q.block i →
    ∃ E, PairBound c.quantum (p.coordinates a) (j+1) E ∧
      bareOp p a (2*(j+1)) = bareOp p a (2*j) + μ (i+1) • (radialOp c.hbar (j+1) + E)

theorem PaddedStages.paired {g : References p} (h : PaddedStages p q g) :
    ∃ μ, Paired p q μ := by
  choose scale hspos hs using h.step
  refine ⟨fun n => scale (n-1),⟨hspos,fun i a ha hb j hj => ?_⟩⟩
  obtain ⟨_,_,hr⟩ := hs i (counts a) (ha.trans (Nat.le_succ _))
  obtain ⟨T,E,ht,he⟩ := hr a rfl (hb.mono (Nat.le_succ _))
  obtain ⟨hm,hd⟩ := he.increment ha hb hj
  exact ⟨_,ht.errors _ hm,hd⟩

theorem radial_part_op {H : Hilbert} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) :
    weight hh U (fun m => μ * radialEigen hbar n j (level m)) = μ • radialOp hbar j := by
  rw [radialOp,radial_weight hh U]
  apply (polyBasis hh U).ext
  intro m
  rw [polyBasis_apply,weight_unitPoly,LinearMap.smul_apply,weight_unitPoly,
    Complex.ofReal_mul,mul_smul,Complex.coe_smul]

theorem PairBound.scaled {H : Hilbert} {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}
    {E F G : CoreOp n} (h : PairBound hh U j E)
    (he : F = G + μ • (radialOp hbar j + E)) (v : CorePoly n) :
    let y := core hh U (weight hh U (fun m => μ * radialEigen hbar n j (level m)) v)
    ‖core hh U (F v) - core hh U (G v) - y‖ ≤ errorRate j * ‖y‖ := by
  simp only [radial_part_op, he, LinearMap.add_apply, LinearMap.smul_apply, map_add, ← Complex.coe_smul, map_smul,
    add_sub_cancel_left, smul_add, norm_smul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.relative v) (norm_nonneg _)

end QG.Approximation
