import QG.Scalar.Integration.ClockCoordinates.RegisteredLinePairMass

/-! The Gram test at one age on the original and positive added
sources, with the negative summand removed. The speed factor is
exactly the Jacobian of the line coordinate. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson
open Canonical.ReleasedColumn (ReleaseIndex)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {Z : RegisteredClockBlocks} {j : ℕ} {μ : Measure Front.Fine}
    {N : Op completedHilbert} {f : completedHilbert.E → ReleaseIndex → completedHilbert.E}

local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

/-- N is the negative source projection. The fibre f retains the
square-root speed factor, with the scalar line vector still omitted. -/
structure LineGram (Z : RegisteredClockBlocks) (j : ℕ) (μ : Measure Front.Fine)
    (N : Op completedHilbert) (f : completedHilbert.E → ReleaseIndex → completedHilbert.E) : Prop where
  negative : IsStarProjection N
  measurable : ∀ u, AEStronglyMeasurable (f u) (μ.prod (volume : Measure (ℝ × Space3)))
  square : ∀ u, ∀ᵐ t : ℝ ∂volume,
    MemLp (fun q : Front.Fine × Space3 => f u (q.1,t,q.2)) 2 (μ.prod volume)
  gram : ∀ u v, ∀ᵐ t : ℝ ∂volume,
    (∫ q : Front.Fine × Space3, ⟪f u (q.1,t,q.2), f v (q.1,t,q.2)⟫_ℂ ∂μ.prod volume) =
      (clockSpeed Z.s j : ℂ) * (⟪u,v⟫_ℂ - ⟪N u,N v⟫_ℂ)

variable [IsFiniteMeasure μ] (G : Z.LineGram j μ N f)

include G in
private theorem LineGram.integrable (u : completedHilbert.E) (a : Z.line.H.E) :
    MemLp (fun p : ReleaseIndex => Z.line.Y a (clockSpeed Z.s j * p.2.1) • f u p) 2 release := by
  let k : ℂ := (clockSpeed Z.s j : ℂ) * (⟪u,u⟫_ℂ - ⟪N u,N u⟫_ℂ)
  refine Z.linePair_memLp j μ (f u) (G.measurable u) k.re ?_ a
  filter_upwards [G.square u, G.gram u u] with t hm he
  refine ⟨hm, ?_⟩
  have hh : (∫ q : Front.Fine × Space3, ⟪f u (q.1,t,q.2), f u (q.1,t,q.2)⟫_ℂ ∂μ.prod volume) = k := he
  rw [← hh]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
    integral_complex_ofReal, Complex.ofReal_re]

def LineGram.read (u : completedHilbert.E) (a : Z.line.H.E) :
    Lp completedHilbert.E 2 release :=
  (G.integrable u a).toLp _

theorem LineGram.read_ae (u : completedHilbert.E) (a : Z.line.H.E) :
    G.read u a =ᵐ[release] fun p => Z.line.Y a (clockSpeed Z.s j * p.2.1) • f u p :=
  (G.integrable u a).coeFn_toLp

theorem LineGram.inner (u : completedHilbert.E) (a : Z.line.H.E)
    (v : completedHilbert.E) (b : Z.line.H.E) :
    ⟪G.read u a, G.read v b⟫_ℂ = (⟪u,v⟫_ℂ - ⟪N u,N v⟫_ℂ) * ⟪a,b⟫_ℂ := by
  let H (p : ReleaseIndex) := ⟪G.read u a p, G.read v b p⟫_ℂ
  let k := ⟪u,v⟫_ℂ - ⟪N u,N v⟫_ℂ
  let F (t : ℝ) := conj (Z.line.Y a t) * Z.line.Y b t
  let s := clockSpeed Z.s j
  have hs : 0 < s := by unfold s clockSpeed gain r; positivity
  have hp := lineAgeInsert_preserving μ
  have hI : Integrable (fun z => H (lineAgeInsert z))
      ((volume : Measure ℝ).prod (μ.prod (volume : Measure Space3))) :=
    (hp.integrable_comp_emb lineAgeInsert.measurableEmbedding).mpr (L2.integrable_inner _ _)
  have ht : ∀ᵐ t : ℝ ∂volume,
      (∫ q : Front.Fine × Space3, H (lineAgeInsert (t,q)) ∂μ.prod volume) =
        F (s • t) * ((s : ℂ) * k) := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae (G.read_ae u a)),
      Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae (G.read_ae v b)), G.gram u v]
      with t hu hv he
    rw [show (s : ℂ) * k = _ from he.symm, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu, hv] with q h₁ h₂
    change ⟪G.read u a (lineAgeInsert (t,q)), G.read v b (lineAgeInsert (t,q))⟫_ℂ = _
    rw [h₁, h₂, inner_smul_left, inner_smul_right, ← mul_assoc]
    rfl
  change (∫ p, H p ∂release) = k * ⟪a,b⟫_ℂ
  rw [← hp.integral_comp' H, integral_prod _ hI, integral_congr_ae ht, integral_mul_const,
    Measure.integral_comp_smul_of_nonneg volume F s (hR := hs.le), Module.finrank_self,
    pow_one, Complex.real_smul, Complex.ofReal_inv, (Z.line.inner a b).2]
  change ((s : ℂ)⁻¹ * ∫ t, F t) * ((s : ℂ) * k) = k * ∫ t, F t
  have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  field_simp

end QG.Scalar.Integration.RegisteredClockBlocks
