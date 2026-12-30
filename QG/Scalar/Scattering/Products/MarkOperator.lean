import QG.ScalarModel.Particle

/-! The partial marks on the domains of their defining strong derivatives. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem markLine_add (w : Field x) (f : ℝ → Amp) {u v a b : x.H.E}
    (hu : HasDerivAt (fun t => w.W (f t) u) a 0)
    (hv : HasDerivAt (fun t => w.W (f t) v) b 0) :
    HasDerivAt (fun t => w.W (f t) (u + v)) (a + b) 0 := by
  convert hu.add hv using 1
  funext t
  exact map_add (w.W (f t)) u v

private theorem markLine_smul (w : Field x) (f : ℝ → Amp) (q : ℂ) {u a : x.H.E}
    (hu : HasDerivAt (fun t => w.W (f t) u) a 0) :
    HasDerivAt (fun t => w.W (f t) (q • u)) (q • a) 0 := by
  convert hu.const_smul q using 1
  funext t
  exact map_smul (w.W (f t)) q u

private def markLineDomain (w : Field x) (f : ℝ → Amp) : Submodule ℂ x.H.E where
  carrier := {u | ∃ a, HasDerivAt (fun t => w.W (f t) u) a 0}
  zero_mem' := ⟨0, by simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : x.H.E)⟩
  add_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, markLine_add w f ha hb⟩
  smul_mem' := by
    rintro q u ⟨a, ha⟩
    exact ⟨q • a, markLine_smul w f q ha⟩

private def markLineOperator (w : Field x) (f : ℝ → Amp) : PartialOp x.H :=
  LinearPMap.mk (markLineDomain w f)
    { toFun := fun u => deriv (fun t => w.W (f t) (u : x.H.E)) 0
      map_add' := fun u v => by
        obtain ⟨a, ha⟩ := u.property
        obtain ⟨b, hb⟩ := v.property
        exact (markLine_add w f ha hb).deriv.trans (congrArg₂ (· + ·) ha.deriv.symm hb.deriv.symm)
      map_smul' := fun q u => by
        obtain ⟨a, ha⟩ := u.property
        exact (markLine_smul w f q ha).deriv.trans (congrArg (q • ·) ha.deriv.symm) }

private theorem graph_markLineOperator (w : Field x) (f : ℝ → Amp) (u a : x.H.E) :
    Graph (markLineOperator w f) u a ↔ HasDerivAt (fun t => w.W (f t) u) a 0 := by
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨b, hb⟩ := h
    change deriv (fun t => w.W (f t) u) 0 = a at he
    rw [hb.deriv] at he
    exact he ▸ hb
  · intro h
    exact ⟨⟨a, h⟩, h.deriv⟩

private theorem graph_add_marks (A B : PartialOp x.H) (u a : x.H.E) :
    Graph (A + B) u a ↔ ∃ b d, Graph A u b ∧ Graph B u d ∧ a = b + d := by
  constructor
  · rintro ⟨h, he⟩
    exact ⟨A ⟨u, h.1⟩, B ⟨u, h.2⟩, ⟨h.1, rfl⟩, ⟨h.2, rfl⟩, he.symm⟩
  · rintro ⟨b, d, ⟨hb, hB⟩, ⟨hd, hD⟩, rfl⟩
    exact ⟨⟨hb, hd⟩, congrArg₂ (· + ·) hB hD⟩

private theorem graph_smul_mark (q : ℂ) (A : PartialOp x.H) (u a : x.H.E) :
    Graph (q • A) u a ↔ ∃ b, Graph A u b ∧ a = q • b := by
  constructor
  · rintro ⟨h, he⟩
    exact ⟨A ⟨u, h⟩, ⟨h, rfl⟩, he.symm⟩
  · rintro ⟨b, ⟨hb, he⟩, rfl⟩
    exact ⟨hb, congrArg (q • ·) he⟩

private def markImaginaryOperator (w : Field x) (f : Amp) : PartialOp x.H :=
  (-Complex.I) • markLineOperator w (fun t => t • Complex.I • f)

private theorem graph_markImaginaryOperator (w : Field x) (f : Amp) (u a : x.H.E) :
    Graph (markImaginaryOperator w f) u a ↔
      HasDerivAt (fun t : ℝ => w.W (t • Complex.I • f) u) (Complex.I • a) 0 := by
  rw [markImaginaryOperator, graph_smul_mark]
  simp_rw [graph_markLineOperator]
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] using hb
  · intro h
    exact ⟨Complex.I • a, h, by rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]⟩

private def markRealOperator (w : Field x) (f : Amp) (j : MarkKind) : PartialOp x.H :=
  match j with
  | .real => markLineOperator w (fun t => t • f)
  | .imaginary => markImaginaryOperator w f
  | .both => (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (markLineOperator w (fun t => t • f) + markImaginaryOperator w f)

private theorem graph_markRealOperator (w : Field x) (f : Amp) (j : MarkKind) (u a : x.H.E) :
    Graph (markRealOperator w f j) u a ↔ MarkReal w f u a j := by
  cases j with
  | real => exact graph_markLineOperator w (fun t => t • f) u a
  | imaginary => exact graph_markImaginaryOperator w f u a
  | both =>
    rw [markRealOperator, graph_smul_mark]
    simp_rw [graph_add_marks, graph_markLineOperator, graph_markImaginaryOperator]
    change _ ↔ ∃ b d, HasDerivAt (fun t : ℝ => w.W (t • f) u) b 0 ∧
      HasDerivAt (fun t : ℝ => w.W (t • Complex.I • f) u) (Complex.I • d) 0 ∧
      a = (2 : ℝ)⁻¹ • (b + d)
    simp_rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    constructor
    · rintro ⟨_, ⟨b, d, hb, hd, rfl⟩, he⟩
      exact ⟨b, d, hb, hd, he⟩
    · rintro ⟨b, d, hb, hd, he⟩
      exact ⟨b + d, ⟨b, d, hb, hd, rfl⟩, he⟩

/-- The particle mark on the intersection of the two amplitude component domains. -/
def markOperator (w : Field x) (j : MarkKind) (z : Amp) : PartialOp x.H :=
  markRealOperator w (realAmplitude z) j + Complex.I • markRealOperator w (imagAmplitude z) j

theorem graph_markOperator (w : Field x) (j : MarkKind) (z : Amp) (v u : x.H.E) :
    Graph (markOperator w j z) v u ↔ MarkGraph w j z v u := by
  rw [markOperator, graph_add_marks]
  simp_rw [graph_smul_mark, graph_markRealOperator]
  constructor
  · rintro ⟨a, _, ha, ⟨b, hb, rfl⟩, he⟩
    exact ⟨a, b, ha, hb, he⟩
  · rintro ⟨a, b, ha, hb, he⟩
    exact ⟨a, Complex.I • b, ha, ⟨b, hb, rfl⟩, he⟩

end QG.Scalar.Scattering
