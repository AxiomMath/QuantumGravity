import QG.Recognition.Functional

/-! Uniform bounds, strong continuity and convergence for every bounded
letter, including arbitrarily nested adjoints and variable dates. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {n : ℕ} {hbar : ℝ}

def letterOp (D : Dynamics H hbar) (a : Letter Label) : Op H :=
  (D.S.act a).toLinearIsometry.toContinuousLinearMap

theorem adjLetter (D : Dynamics H hbar) (a : Letter Label) :
    (letterOp D a).adjoint = letterOp D (-a) := by
  unfold letterOp
  rw [← inverseLetter D.S a]
  exact (D.S.act a).adjoint_eq_symm

theorem letterBound (hbar : ℝ) (a : BoundedLetter n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ H : Hilbert, ∀ (D : Dynamics H hbar) t, ‖a.eval D t‖ ≤ M := by
  induction a with
  | fixed a | date a =>
    exact ⟨1, zero_le_one, fun _ _ _ => LinearIsometry.norm_toContinuousLinearMap_le _⟩
  | energy f _ hb =>
    obtain ⟨M, hm, h⟩ := bbBound hb
    exact ⟨M, hm, fun _ D _ => boundedNorm D.energy hb hm h⟩
  | field z f _ hb =>
    obtain ⟨M, hm, h⟩ := bbBound hb
    exact ⟨M, hm, fun _ D _ => boundedNorm (D.field z) hb hm h⟩
  | adj a ih =>
    obtain ⟨M, hm, h⟩ := ih
    refine ⟨M, hm, fun H D t => ?_⟩
    rw [BoundedLetter.eval, ContinuousLinearMap.adjoint.norm_map]
    exact h H D t

theorem wordBound (hbar : ℝ) (w : List (BoundedLetter n)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ H : Hilbert, ∀ (D : Dynamics H hbar) t, ‖boundedWord D w t‖ ≤ M := by
  induction w with
  | nil => exact ⟨1, zero_le_one, fun _ _ _ => ContinuousLinearMap.norm_id_le⟩
  | cons a w ih =>
    obtain ⟨M, hm, h⟩ := letterBound hbar a
    obtain ⟨N, hn, k⟩ := ih
    exact ⟨M*N, mul_nonneg hm hn, fun H D t =>
      (norm_mul_le (a.eval D t) (boundedWord D w t)).trans
        (mul_le_mul (h H D t) (k H D t) (norm_nonneg _) hm)⟩

variable {C : Continuum hbar} {A : Arrays hbar} {J : ∀ i, Unitary (A.H i) C.H}
    {T : Set (Fin n → ℝ)}

theorem dateAdj (D : Dynamics H hbar) (t : Fin n → ℝ) (j : Fin n) :
    ((BoundedLetter.date j).eval D t).adjoint = (BoundedLetter.date j).eval D (-t) :=
  adjLetter D (.wait (t j))

theorem letterContinuous (C : Continuum hbar) (a : BoundedLetter n) (v : C.H.E) :
    (Continuous fun t => a.eval C.D t v) ∧
    Continuous fun t => (a.eval C.D t).adjoint v := by
  induction a with
  | fixed a | field _ _ _ _ | energy _ _ _ =>
    simp only [BoundedLetter.eval]
    exact ⟨continuous_const, continuous_const⟩
  | date j =>
    have h : Continuous fun t => (BoundedLetter.date j).eval C.D t v :=
      (waitContinuous C v).comp (continuous_apply j)
    simp only [dateAdj]
    exact ⟨h, h.comp continuous_neg⟩
  | adj a ih =>
    simp only [BoundedLetter.eval, ContinuousLinearMap.adjoint_adjoint]
    exact ih.symm

theorem wordContinuous (C : Continuum hbar) (w : List (BoundedLetter n)) (v : C.H.E) :
    Continuous fun t => boundedWord C.D w t v := by
  induction w with
  | nil => exact continuous_const
  | cons a w ih =>
    obtain ⟨M, _, h⟩ := letterBound hbar a
    apply continuous_iff_continuousAt.mpr
    intro t
    exact movingInput (fun s => h C.H C.D s)
      (fun x => (letterContinuous C a x).1.tendsto t) (ih.tendsto t)

theorem constantUniform {ι T V : Type} [PseudoMetricSpace V] {l : Filter ι} {s : Set T}
    {u : ι → V} {v : V} (h : Tendsto u l (𝓝 v)) :
    TendstoUniformlyOn (fun i _ => u i) (fun _ => v) l s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  exact fun ε hε => (Metric.tendsto_nhds.mp h ε hε).mono fun i hi _ _ => by rwa [dist_comm]

variable (hc : ColumnLimits A.net C.D.S J)

include hc in
theorem fixedLimit (a : Letter Label) (v : C.H.E) :
    Tendsto (fun i => carry (J i) (letterOp (A.osc i).dyn a) v)
      A.grid.tail (𝓝 (letterOp C.D a v)) := by
  simp only [carryApply]
  exact strongFixed hc (continuumTotal C) (waitContinuous C) a v

include hc in
theorem dateLimit (hT : IsCompact T) (j : Fin n) (v : C.H.E) :
    TendstoUniformlyOn (fun i t => carry (J i) ((BoundedLetter.date j).eval (A.osc i).dyn t) v)
      (fun t => (BoundedLetter.date j).eval C.D t v) A.grid.tail T := by
  simp only [carryApply]
  exact strongLetter hc (continuumTotal C) (waitContinuous C) (.wait j) (0 : Fin 0 → Label) hT v

def LetterLimit (A : Arrays hbar) (C : Continuum hbar) (J : ∀ i, Unitary (A.H i) C.H)
    (a : BoundedLetter n) (T : Set (Fin n → ℝ)) : Prop :=
  ∀ v, TendstoUniformlyOn (fun i t => carry (J i) (a.eval (A.osc i).dyn t) v)
      (fun t => a.eval C.D t v) A.grid.tail T

include hc in
theorem letterLimits (hT : IsCompact T) (a : BoundedLetter n) :
    LetterLimit A C J a T ∧ LetterLimit A C J (.adj a) T := by
  induction a with
  | fixed a =>
    refine ⟨fun v => constantUniform (fixedLimit hc a v), fun v => ?_⟩
    have he (K : Hilbert) (D : Dynamics K hbar) (t : Fin n → ℝ) :
        (BoundedLetter.adj (.fixed a)).eval D t = letterOp D (-a) := adjLetter _ _
    simp only [he]
    exact constantUniform (fixedLimit hc (-a) v)
  | date j =>
    refine ⟨dateLimit hc hT j, fun v => ?_⟩
    simp only [BoundedLetter.eval.eq_5, dateAdj]
    exact ((dateLimit hc (hT.image continuous_neg) j v).comp Neg.neg).mono
      (Set.subset_preimage_image _ _)
  | energy f hf hb =>
    refine ⟨fun v => constantUniform (energyLimits hc hf hb v), fun v => ?_⟩
    simp only [BoundedLetter.eval, boundedAdj _ hb]
    exact constantUniform (energyLimits hc (f := star f) hf.star (bbStar hb) v)
  | field z f hf hb =>
    refine ⟨fun v => constantUniform (fieldLimits hc z hf hb v), fun v => ?_⟩
    simp only [BoundedLetter.eval, boundedAdj _ hb]
    exact constantUniform (fieldLimits hc z (f := star f) hf.star (bbStar hb) v)
  | adj a ih =>
    refine ⟨ih.2, fun v => ?_⟩
    simp only [BoundedLetter.eval, ContinuousLinearMap.adjoint_adjoint]
    exact ih.1 v

end QG.Recognition
