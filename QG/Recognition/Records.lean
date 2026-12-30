import QG.Recognition.Preparation

/-! The event probabilities of every instrument define a probability kernel in its
settings, including the preceding record. Ignoring an outcome preserves the preceding
probability even on branches of mass zero. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H K L : Hilbert} {S Y : Type} [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y]

theorem probabilityBounds (M : Operation H K) (ρ : Density H.E) :
    M.probability ρ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, hs, hb, _⟩ := operationMass M ρ
  exact ⟨hs.nonneg (fun _ => sq_nonneg _), hb⟩

theorem zeroProbability (M : Operation H K) (ρ : Density H.E)
    (hp : M.probability ρ = 0) (T : Op K) : ρ.read (M.pull T) = 0 := by
  obtain ⟨v, hs, _, he⟩ := operationMass M ρ
  have hv (n : ℕ) : v n = 0 := by
    have h := hs.summable.le_tsum n (fun _ _ => sq_nonneg _)
    rw [hs.tsum_eq, hp] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  simp [he, hv]

theorem recordLaw (I : Instrument H K S Y) (ρ : Density H.E) :
    ∃ κ : ProbabilityTheory.Kernel S Y, ProbabilityTheory.IsMarkovKernel κ ∧
      ∀ s D, MeasurableSet D → (κ s).real D = (I.event s D).probability ρ := by
  let p := fun s D => (I.event s D).probability ρ
  have h0 (s : S) : p s ∅ = 0 := by
    have hs := Complex.hasSum_re (I.countable s (fun _ => ∅)
      (fun _ => MeasurableSet.empty) (fun _ _ _ => by simp) ρ 1)
    exact (summable_const_iff _).mp hs.summable
  have ha (s : S) (D : ℕ → Set Y) (hd : ∀ i, MeasurableSet (D i))
      (h : Pairwise (fun i j => Disjoint (D i) (D j))) :
      ENNReal.ofReal (p s (⋃ i, D i)) = ∑' i, ENNReal.ofReal (p s (D i)) := by
    have hs : HasSum (fun i => p s (D i)) (p s (⋃ i, D i)) :=
      Complex.hasSum_re (I.countable s D hd h ρ 1)
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun i => (probabilityBounds (I.event s (D i)) ρ).1) hs.summable]
  let μ := fun s => Measure.ofMeasurable (fun D _ => ENNReal.ofReal (p s D))
    (by rw [h0, ENNReal.ofReal_zero]) (fun {D} => ha s D)
  have he (s D) (hd : MeasurableSet D) : μ s D = ENNReal.ofReal (p s D) :=
    Measure.ofMeasurable_apply D hd
  have hm : Measurable μ := by
    apply Measure.measurable_of_measurable_coe
    intro D hd
    simp_rw [fun s => he s D hd]
    exact ((I.settings D hd ρ 1).re).ennreal_ofReal
  refine ⟨⟨μ, hm⟩, ⟨fun s => ⟨?_⟩⟩, fun s D hd => ?_⟩
  · change μ s Set.univ = 1
    rw [he s _ MeasurableSet.univ, show p s Set.univ = 1 by
      simp [p, Operation.probability, I.total, readOne], ENNReal.ofReal_one]
  · change (μ s D).toReal = _
    rw [he _ _ hd, ENNReal.toReal_ofReal (probabilityBounds _ _).1]

theorem discardRecord (M : Operation H K) (I : Instrument K L S Y)
    (s : S) (ρ : Density H.E) :
    ρ.read (M.pull ((I.event s Set.univ).pull 1)) = M.probability ρ := by
  rw [globalConsistency H K L S Y I M s ρ]
  obtain ⟨v, hs, _, he⟩ := operationMass M ρ
  rw [he]
  simpa only [one_apply_eq_self, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow] using (Complex.hasSum_ofReal.mpr hs).tsum_eq

end QG.Recognition
