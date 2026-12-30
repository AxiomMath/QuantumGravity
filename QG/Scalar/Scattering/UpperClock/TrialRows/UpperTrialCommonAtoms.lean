import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondAtoms

/-! A common coefficient for bounded trials on several Hilbert spaces. -/

noncomputable section
open Filter Set MeasureTheory TopologicalSpace QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Scattering

open QG.Scalar.Binding (FixedRowHilbertSum)
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private trialEigenParameters from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialAtoms
open private ColumnPair secondTrialColumns secondTrialGram_apply from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSecondAtoms

variable {ρ ι : Type*} {H G : ρ → Hilbert}

/-- One positive parameter in a given interval avoids every prescribed eigenvalue
across a countable family, even when the operators act on different spaces. -/
theorem exists_commonTrialPerturbation_noEigen [Countable ρ] [Countable ι]
    (hSep : ∀ i, SeparableSpace (G i).E)
    (A : ∀ i, Op (H i)) (hA : ∀ i, IsSelfAdjoint (A i))
    (K : ∀ i, (H i).E →L[ℂ] (G i).E) (b : ρ → ι → ℝ)
    (hker : ∀ i j u, K i u = 0 → A i u = (b i j : ℂ) • u → u = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (0 : ℝ) ε, ∀ i j u,
      A i u + (s : ℂ) • (K i).adjoint (K i u) = (b i j : ℂ) • u → u = 0 := by
  let bad := ⋃ i, ⋃ j, trialEigenParameters (A i) (K i) (b i j)
  have hc : bad.Countable := Set.countable_iUnion fun i => Set.countable_iUnion fun j => by
    let := hSep i
    exact trialEigenParameters_countable (A i) (hA i) (K i) (b i j) (hker i j)
  have hn : ¬ Ioo (0 : ℝ) ε ⊆ bad := fun hs =>
    hε.not_ge ((Cardinal.Real.Ioo_countable_iff).mp (hc.mono hs))
  obtain ⟨s, hs, hbad⟩ := not_subset.mp hn
  refine ⟨s, hs, fun i j u hu => ?_⟩
  by_contra! h
  exact hbad (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, u, h, hu⟩⟩)

/-- The same positive coefficient meets each operator norm budget in a finite
family and gives zero point projections at all the specified boundaries. -/
theorem exists_commonTrialCoefficient_noAtoms [Finite ρ] [Nonempty ρ] [Countable ι]
    (hSep : ∀ i, SeparableSpace (G i).E)
    (A B : ∀ i, Op (H i)) (hA : ∀ i, IsSelfAdjoint (A i))
    (K : ∀ i, (H i).E →L[ℂ] (G i).E)
    (hB : ∀ i v, (K i).adjoint (K i v) = B i v)
    (hT : ∀ i (s : ℝ), IsSelfAdjoint (A i + (s : ℂ) • B i))
    (b : ρ → ι → ℝ) (budget : ρ → ℝ) (hbudget : ∀ i, 0 < budget i)
    (hker : ∀ i j u, K i u = 0 → A i u = (b i j : ℂ) • u → u = 0) :
    ∃ s : ℝ, 0 < s ∧ (∀ i, ‖(s : ℂ) • B i‖ ≤ budget i) ∧
      ∀ i j, (boundedSpectrum (A i + (s : ℂ) • B i) (hT i s)).P {b i j} = 0 := by
  classical
  let := Fintype.ofFinite ρ
  let bound (i : ρ) := budget i / (‖B i‖ + 1)
  have hbound (i : ρ) : 0 < bound i := div_pos (hbudget i) (by positivity)
  let ε := Finset.univ.inf' Finset.univ_nonempty bound
  have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ => hbound i
  obtain ⟨s, hs, hEig⟩ := exists_commonTrialPerturbation_noEigen hSep A hA K b hker hε
  refine ⟨s, hs.1, ?_, fun i j => ?_⟩
  · intro i
    have hsi : s ≤ bound i := hs.2.le.trans (Finset.inf'_le bound (Finset.mem_univ i))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    calc
      s * ‖B i‖ ≤ bound i * ‖B i‖ := mul_le_mul_of_nonneg_right hsi (norm_nonneg _)
      _ ≤ bound i * (‖B i‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (hbound i).le
      _ = budget i := div_mul_cancel₀ _ (by positivity)
  · apply ContinuousLinearMap.ext
    intro u
    let T := A i + (s : ℂ) • B i
    let R := boundedSpectrum T (hT i s)
    let v := R.P {b i j} u
    change v = 0
    have hm : MeasurableSet ({b i j} : Set ℝ) := measurableSet_singleton _
    have hf := R.inter {b i j} {b i j} hm hm
    rw [inter_self] at hf
    have hv : R.P {b i j} v = v := DFunLike.congr_fun hf.symm u
    have he := (eigenProjection R (b i j) v).mpr hv
    rw [boundedSpectrum_operator T _, everywhereGraph] at he
    change A i v + (s : ℂ) • B i v = (b i j : ℂ) • v at he
    exact hEig i j v (by simpa only [hB] using he)

/-- A separating family of shell coefficients transfers the positive free-energy
non-atom from Cartesian product Lebesgue measure. The multiplication law is
needed just at the tested boundary, so it also applies to a bounded free-energy
clamp whose point preimage there is unchanged. -/
theorem freeTrialPoint_eq_zero_of_shellCoefficients {L : Hilbert} {κ : Type*}
    (c : Constants) (F : Spectrum L) (n : κ → ℕ) {V : κ → Type*} [∀ j, Zero (V j)]
    (coeff : ∀ j, L.E → Shell (n j) → V j)
    (hSep : ∀ v, (∀ j, coeff j v =ᵐ[volume] 0) → v = 0)
    {b : ℝ} (hb : 0 < b)
    (hPoint : ∀ j v, coeff j (F.P {b} v) =ᵐ[volume]
      fun k => if (freeTotal c.hbar k).1 = b then coeff j v k else 0) :
    F.P {b} = 0 := by
  classical
  ext v : 1
  rw [zero_apply]
  apply hSep
  intro j
  have hn (m : ℕ) : ∀ᵐ k : Shell m ∂volume, (freeTotal c.hbar k).1 ≠ b := by
    cases m with
    | zero =>
        exact Eventually.of_forall fun k => by
          simpa only [Boson.freeTotal_time, Finset.univ_eq_empty, Finset.sum_empty] using hb.ne
    | succ m =>
        exact ae_iff.mpr (by simpa only [not_not] using freeTotal_energy_level_null c m b)
  filter_upwards [hPoint j v, hn (n j)] with k hk hz
  simpa only [hz, ite_false, Pi.zero_apply] using hk

/-- For the first trial, the interaction vanishes on the Gram kernel.
A free spectral resolution with zero point projections at the coarse cuts
therefore suffices for a common choice. -/
theorem exists_commonCoarseTrialCoefficient_noAtoms [Finite ρ] [Nonempty ρ] [Countable ι]
    (hSep : ∀ i, SeparableSpace (H i).E)
    (F : ∀ i, Spectrum (H i)) (E C : ∀ i, Op (H i))
    (hE : ∀ i, IsSelfAdjoint (E i)) (hC : ∀ i, IsSelfAdjoint (C i))
    (hFreeGraph : ∀ i v, Graph (F i).operator v (E i v))
    (b : ρ → ι → ℝ) (hFree : ∀ i j, (F i).P {b i j} = 0)
    (budget : ρ → ℝ) (hbudget : ∀ i, 0 < budget i) :
    let T := fun i (s : ℝ) => E i + C i + (s : ℂ) • (C i * C i)
    have hT : ∀ i s, IsSelfAdjoint (T i s) := by
      intro i s
      change star (T i s) = _
      simp only [T, star_add, star_mul, star_smul, Complex.star_def, Complex.conj_ofReal,
        (hE i).star_eq, (hC i).star_eq]
    ∃ s : ℝ, 0 < s ∧ (∀ i, ‖(s : ℂ) • (C i * C i)‖ ≤ budget i) ∧
      ∀ i j, (boundedSpectrum (T i s) (hT i s)).P {b i j} = 0 := by
  intro T hT
  apply exists_commonTrialCoefficient_noAtoms hSep (fun i => E i + C i) (fun i => C i * C i)
    (fun i => (hE i).add (hC i)) C (fun i v => by rw [(hC i).adjoint_eq]; rfl) hT
    b budget hbudget
  intro i j v hv he
  have hg := hFreeGraph i v
  change E i v + C i v = _ at he
  rw [hv, add_zero] at he
  rw [he] at hg
  have h := (eigenProjection (F i) (b i j) v).mp hg
  rw [hFree i j, zero_apply] at h
  exact h.symm

/-- For the second trial, the full interaction and leakage columns force an
unperturbed eigenvector in their common kernel to be a free eigenvector on
the row. The free graph is required only on that row. -/
theorem exists_commonSecondTrialCoefficient_noAtoms [Finite ρ] [Nonempty ρ] [Countable ι]
    (hSep : ∀ i, SeparableSpace (H i).E)
    (F : ∀ i, Spectrum (H i)) (U E C : ∀ i, Op (H i))
    (hU : ∀ i, IsStarProjection (U i)) (hE : ∀ i, IsSelfAdjoint (E i))
    (hC : ∀ i, IsSelfAdjoint (C i))
    (hFreeGraph : ∀ i v, U i v = v → Graph (F i).operator v (E i v))
    (b : ρ → ι → ℝ) (hb : ∀ i j, 0 < b i j)
    (hFree : ∀ i j, (F i).P {b i j} = 0)
    (budget : ρ → ℝ) (hbudget : ∀ i, 0 < budget i) :
    ∃ s : ℝ, 0 < s ∧ (∀ i, ‖(s : ℂ) • secondTrialGram (U i) (E i) (C i)‖ ≤ budget i) ∧
      ∀ i j, (boundedSpectrum (secondTrialBlock (U i) (E i) (C i) s)
        (secondTrialBlock_selfAdjoint (hU i) (hE i) (hC i) s)).P {b i j} = 0 := by
  let A (i : ρ) := U i * (E i + C i) * U i
  let K (i : ρ) := secondTrialColumns (U i) (E i) (C i)
  have hA (i : ρ) : IsSelfAdjoint (A i) := by
    simpa only [secondTrialBlock, Complex.ofReal_zero, zero_smul, add_zero] using
      secondTrialBlock_selfAdjoint (hU i) (hE i) (hC i) 0
  have hsep (i : ρ) : SeparableSpace (ColumnPair (H i)).E := by
    let := hSep i
    change SeparableSpace (WithLp 2 ((H i).E × (H i).E))
    infer_instance
  apply exists_commonTrialCoefficient_noAtoms hsep A (fun i => secondTrialGram (U i) (E i) (C i))
    hA K (fun i => secondTrialGram_apply (U i) (E i) (C i))
    (fun i => secondTrialBlock_selfAdjoint (hU i) (hE i) (hC i)) b budget hbudget
  intro i j v hKv hAv
  have hUA : U i * A i = A i := by
    dsimp only [A]
    rw [← mul_assoc (U i) (U i * (E i + C i)) (U i), ← mul_assoc (U i) (U i),
      (hU i).isIdempotentElem.eq]
  have hUv : U i v = v := by
    have h := DFunLike.congr_fun hUA v
    change U i (A i v) = A i v at h
    rw [hAv, map_smul] at h
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (hb i j).ne') h
  have hCv : C i v = 0 := by
    have h := congrArg (fun p : (ColumnPair (H i)).E => (WithLp.ofLp p).1) hKv
    change C i (U i v) = 0 at h
    rwa [hUv] at h
  have hLeak : E i v = U i (E i v) := by
    have h := congrArg (fun p : (ColumnPair (H i)).E => (WithLp.ofLp p).2) hKv
    change E i (U i v) - U i (E i (U i v)) = 0 at h
    rw [hUv] at h
    exact sub_eq_zero.mp h
  have hEA : E i v = A i v := by
    change E i v = U i (E i (U i v) + C i (U i v))
    rw [hUv, hCv, add_zero]
    exact hLeak
  have hg := hFreeGraph i v hUv
  rw [hEA, hAv] at hg
  have h := (eigenProjection (F i) (b i j) v).mp hg
  rw [hFree i j, zero_apply] at h
  exact h.symm

/-- A positive-boundary atom excluded on the ambient second block is also
excluded on the restricted row used in the joint spectral assembly. -/
theorem secondTrialRow_point_eq_zero_of_block {L : Hilbert} (D : FixedRowHilbertSum L)
    (i : Option ℕ) (E C : Op L) (hE : IsSelfAdjoint E) (hC : IsSelfAdjoint C) (s : ℝ)
    (b : ℝ) (hAtom : (boundedSpectrum (secondTrialBlock (D.projection i) E C s)
      (secondTrialBlock_selfAdjoint (D.isStarProjection i) hE hC s)).P {b} = 0) :
    (boundedSpectrum (secondTrialRowOperator D i E C hE hC s)
      (secondTrialRowOperator_selfAdjoint D i E C hE hC s)).P {b} = 0 := by
  let T := secondTrialRowOperator D i E C hE hC s
  let R := boundedSpectrum T (secondTrialRowOperator_selfAdjoint D i E C hE hC s)
  let B := secondTrialBlock (D.projection i) E C s
  let S := boundedSpectrum B (secondTrialBlock_selfAdjoint (D.isStarProjection i) hE hC s)
  apply ContinuousLinearMap.ext
  intro u
  let v := R.P {b} u
  apply Subtype.ext
  change v.val = 0
  have hm : MeasurableSet ({b} : Set ℝ) := measurableSet_singleton _
  have hId := R.inter {b} {b} hm hm
  rw [inter_self] at hId
  have he := (eigenProjection R b v).mpr (DFunLike.congr_fun hId.symm u)
  rw [boundedSpectrum_operator T _, everywhereGraph] at he
  have hg : Graph S.operator v.val (b • v.val) := by
    rw [boundedSpectrum_operator B _, everywhereGraph]
    exact congrArg Subtype.val he
  have h := (eigenProjection S b v.val).mp hg
  change S.P {b} = 0 at hAtom
  rw [hAtom, zero_apply] at h
  exact h.symm


end QG.Scalar.Scattering
