import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateDyadGrid

/-! Complete each finite dyad list with its actual spectral remainder.
The unnormalized remainder mass vanishes for every original stock. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Classical Topology ENNReal

namespace QG.Scalar.Laboratory.OneDateOrdinaryGuard

open QG.ScalarModel QG.Boson QG.Witness Recognition
open private boundedAdd from QG.Spectral.Continuous
open private dyadRead_identity dyadRead_eq_read from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateFiniteFlag

variable (G : OneDateOrdinaryGuard)

def gridPrefixEvent (N : ℕ) : Set (ℝ × ℝ) :=
  ⋃ n ∈ Finset.range N, G.gridEvent true n ∪ G.gridEvent false n

theorem gridPrefixEvent_measurable (N : ℕ) : MeasurableSet (G.gridPrefixEvent N) :=
  MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    (G.gridEvent_measurable true n).union (G.gridEvent_measurable false n)

private theorem gridPrefixEvent_succ (N : ℕ) :
    G.gridPrefixEvent (N + 1) =
      G.gridPrefixEvent N ∪ (G.gridEvent true N ∪ G.gridEvent false N) := by
  ext z
  simp only [gridPrefixEvent, mem_iUnion, Finset.mem_range, mem_union]
  constructor
  · rintro ⟨n, hn, hz⟩
    rcases (Nat.lt_succ_iff_lt_or_eq.mp hn) with h | rfl
    · exact Or.inl ⟨n, h, hz⟩
    · exact Or.inr hz
  · rintro (⟨n, hn, hz⟩ | h)
    · exact ⟨n, Nat.lt_succ_of_lt hn, hz⟩
    · exact ⟨N, Nat.lt_succ_self _, h⟩

private theorem gridPrefixEvent_disjoint_next (N : ℕ) :
    Disjoint (G.gridPrefixEvent N) (G.gridEvent true N ∪ G.gridEvent false N) := by
  apply Set.disjoint_left.mpr
  intro z h₁ h₂
  simp only [gridPrefixEvent, mem_iUnion, Finset.mem_range, mem_union] at h₁
  obtain ⟨n, hn, h₁⟩ := h₁
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Set.disjoint_left.mp (@gridEvent_pairwise G (true,n) (true,N)
      (fun he => hn.ne (congrArg Prod.snd he))) h₁ h₂
  · exact Set.disjoint_left.mp (@gridEvent_pairwise G (true,n) (false,N) (by simp)) h₁ h₂
  · exact Set.disjoint_left.mp (@gridEvent_pairwise G (false,n) (true,N) (by simp)) h₁ h₂
  · exact Set.disjoint_left.mp (@gridEvent_pairwise G (false,n) (false,N)
      (fun he => hn.ne (congrArg Prod.snd he))) h₁ h₂

private theorem spectral_add_disjoint {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S : Spectral H X) {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : Disjoint A B) : S.P (A ∪ B) = S.P A + S.P B := by
  have hInd : ind (A ∪ B) = ind A + ind B := Set.indicator_union_of_disjoint h _
  apply ContinuousLinearMap.ext
  intro v
  rw [← boundedInd S (hA.union hB), hInd, boundedAdd S (indBB hA) (indBB hB),
    boundedInd S hA, boundedInd S hB]
  rfl

private theorem spectral_empty {H : Hilbert} {X : Type} [MeasurableSpace X]
    (S : Spectral H X) : S.P ∅ = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change S.P ∅ v = 0
  apply norm_eq_zero.mp
  simpa using (S.mass v ∅ MeasurableSet.empty).symm

variable {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)

def gridRemainder (N : ℕ) : Op H :=
  (G.observable.spectral (faceFockSectors F)).P (G.gridPrefixEvent N)ᶜ

theorem gridPrefix_add_remainder (N : ℕ) :
    (∑ n ∈ Finset.range N, (G.gridDyad F true n + G.gridDyad F false n)) +
      G.gridRemainder F N = 1 := by
  let S := G.observable.spectral (faceFockSectors F)
  have hSum (N : ℕ) :
      (∑ n ∈ Finset.range N, (G.gridDyad F true n + G.gridDyad F false n)) =
        S.P (G.gridPrefixEvent N) := by
    induction N with
    | zero =>
      have hEmpty : G.gridPrefixEvent 0 = ∅ := by simp [gridPrefixEvent]
      rw [hEmpty, Finset.range_zero, Finset.sum_empty]
      exact (spectral_empty S).symm
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, gridPrefixEvent_succ,
        spectral_add_disjoint S (G.gridPrefixEvent_measurable N)
          ((G.gridEvent_measurable true N).union (G.gridEvent_measurable false N))
          (G.gridPrefixEvent_disjoint_next N),
        spectral_add_disjoint S (G.gridEvent_measurable true N) (G.gridEvent_measurable false N)
          (@gridEvent_pairwise G (true,N) (false,N) (by simp))]
      rfl
  rw [hSum]
  change S.P (G.gridPrefixEvent N) + S.P (G.gridPrefixEvent N)ᶜ = 1
  rw [← spectral_add_disjoint S (G.gridPrefixEvent_measurable N)
    (G.gridPrefixEvent_measurable N).compl disjoint_compl_right, union_compl_self, S.unit]

theorem gridRemainder_mass_tendsto (ρ : State H) :
    Tendsto (fun N : ℕ => dyadMass ρ (G.gridRemainder F N)) atTop (𝓝 0) := by
  let S := G.observable.spectral (faceFockSectors F)
  let μ := stateLaw ρ S
  have hAnti : Antitone (fun N => (G.gridPrefixEvent N)ᶜ) := by
    intro i j hij z hz hi
    apply hz
    simp only [gridPrefixEvent, mem_iUnion, Finset.mem_range] at hi ⊢
    exact ⟨hi.choose, hi.choose_spec.choose.trans_le hij, hi.choose_spec.choose_spec⟩
  have hInter : (⋂ N, (G.gridPrefixEvent N)ᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z
    simp only [mem_iInter, mem_compl_iff, not_forall, not_not]
    by_cases hz : z ∈ G.good
    · have hz' : z ∈ ⋃ n, G.gridEvent true n := by
        rwa [G.iUnion_gridEvent true]
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz'
      exact ⟨n+1, by
        simp only [gridPrefixEvent, mem_iUnion, Finset.mem_range]
        exact ⟨n, Nat.lt_succ_self _, Or.inl hn⟩⟩
    · have hz' : z ∈ ⋃ n, G.gridEvent false n := by
        rwa [G.iUnion_gridEvent false]
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz'
      exact ⟨n+1, by
        simp only [gridPrefixEvent, mem_iUnion, Finset.mem_range]
        exact ⟨n, Nat.lt_succ_self _, Or.inr hn⟩⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ) (fun N =>
    (G.gridPrefixEvent_measurable N).compl.nullMeasurableSet) hAnti
    ⟨0, measure_ne_top μ _⟩
  rw [hInter, measure_empty] at ht
  have hEq (N : ℕ) :
      dyadMass ρ (G.gridRemainder F N) = (μ ((G.gridPrefixEvent N)ᶜ)).toReal := by
    let A := (G.gridPrefixEvent N)ᶜ
    have hA := (G.gridPrefixEvent_measurable N).compl
    have hAdj : (S.P A).adjoint = S.P A := (S.symm A hA).star_eq
    apply Complex.ofReal_injective
    change (dyadMass ρ (S.P A) : ℂ) = ((stateLaw ρ S).real A : ℂ)
    rw [← dyadRead_identity, dyadRead_eq_read, hAdj, mul_one, ← S.inter A A hA hA,
      inter_self, readProjection ρ S hA]
  simpa only [Function.comp_def, hEq, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht

end QG.Scalar.Laboratory.OneDateOrdinaryGuard
