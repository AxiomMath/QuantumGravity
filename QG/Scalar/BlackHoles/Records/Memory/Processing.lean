import QG.ScalarModel.Processes
import QG.Witness.Apparatus
import QG.Witness.Idle

/-! Complete error on arbitrary input promises, with the same idle throughout. -/

noncomputable section
namespace QG.Scalar.Records
open QG.ScalarModel QG.Recognition QG.Witness

variable {H K L : Hilbert}

/-- Run (A) and then (D). Their Heisenberg pulls compose in reverse order. -/
def postChannel (A : Channel H K) (D : Channel K L) : Channel H L where
  toOperation := feed A D.toOperation
  total := by
    change A.pull (D.pull 1) = 1
    rw [D.total, A.total]

@[simp] theorem postChannel_pull (A : Channel H K) (D : Channel K L) (T : Op L) :
    (postChannel A D).pull T = A.pull (D.pull T) := rfl

/-- The state distance contracts under any common channel. -/
theorem predual_reduced (D : Channel K L) {ρ σ : State K} {ρ' σ' : State L}
    (hρ : Reduced D.pull ρ ρ') (hσ : Reduced D.pull σ σ') :
    predual ρ' σ' ≤ predual ρ σ := by
  apply csSup_le (Set.nonempty_of_mem (zeroReading ρ' σ'))
  rintro _ ⟨T, _, hT, rfl⟩
  rw [hρ T, hσ T]
  exact le_csSup (unitBound ρ σ)
    ⟨D.pull T, Set.mem_univ _, (pullNorm D.toOperation T).trans hT, rfl⟩

/-- The same contraction holds when all matrix elements of a countable idle are retained. -/
theorem predual_applies {R : Type} [Countable R] (D : Channel K L)
    {ρ σ : Density (Idle K R)} {ρ' σ' : Density (Idle L R)}
    (hρ : Applies D ρ ρ') (hσ : Applies D σ σ') :
    predual ρ' σ' ≤ predual ρ σ :=
  predual_reduced (extendChannel R D) ((appliesIffRead D ρ ρ').mp hρ)
    ((appliesIffRead D σ σ').mp hσ)

theorem predual_triangle {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ σ τ : Density V) : predual ρ τ ≤ predual ρ σ + predual σ τ := by
  apply csSup_le (Set.nonempty_of_mem (zeroReading ρ τ))
  rintro _ ⟨T, hT, hn, rfl⟩
  exact (norm_sub_le_norm_sub_add_norm_sub (ρ.read T) (σ.read T) (τ.read T)).trans
    (add_le_add (le_csSup (unitBound ρ σ) ⟨T, hT, hn, rfl⟩)
      (le_csSup (unitBound σ τ) ⟨T, hT, hn, rfl⟩))

private def promisedDistances (A B : Channel H K) (S : Set (State H)) : Set ℝ :=
  {r | ∃ (R : Type) (_ : Countable R) (ρ : Density (Idle H R)) (τ : State H),
    τ ∈ S ∧ HasMarginal ρ τ ∧ ∃ σ σ', Applies A ρ σ ∧ Applies B ρ σ' ∧
    r = predual σ σ'}

private theorem promisedDistances_bddAbove (A B : Channel H K) (S : Set (State H)) :
    BddAbove (promisedDistances A B S) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨R, _, _, _, _, _, σ, τ, _, _, rfl⟩
  apply csSup_le (Set.nonempty_of_mem (zeroReading σ τ))
  rintro _ ⟨T, _, hT, rfl⟩
  exact (norm_sub_le_of_le ((readBound σ T).trans hT)
    ((readBound τ T).trans hT)).trans_eq (by norm_num)

theorem completeError_nonneg (A B : Channel H K) (S : Set (State H)) :
    0 ≤ completeError A B S := by
  change 0 ≤ sSup (promisedDistances A B S)
  by_cases h : (promisedDistances A B S).Nonempty
  · obtain ⟨r, hr⟩ := h
    have hn : 0 ≤ r := by
      obtain ⟨R, _, _, _, _, _, σ, τ, _, _, rfl⟩ := hr
      exact predualPos σ τ
    exact hn.trans (le_csSup (promisedDistances_bddAbove A B S) hr)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

@[simp] theorem completeError_empty (A B : Channel H K) :
    completeError A B (∅ : Set (State H)) = 0 := by
  simp [completeError]

theorem le_completeError {A B : Channel H K} {S : Set (State H)}
    {R : Type} [Countable R] {ρ : Density (Idle H R)} {τ : State H}
    {σ σ' : Density (Idle K R)} (hτ : τ ∈ S) (hm : HasMarginal ρ τ)
    (hσ : Applies A ρ σ) (hσ' : Applies B ρ σ') :
    predual σ σ' ≤ completeError A B S :=
  le_csSup (promisedDistances_bddAbove A B S)
    ⟨R, inferInstance, ρ, τ, hτ, hm, σ, σ', hσ, hσ', rfl⟩

/-- A common output channel contracts complete error on the same promise. -/
theorem completeError_post (A B : Channel H K) (D : Channel K L) (S : Set (State H)) :
    completeError (postChannel A D) (postChannel B D) S ≤ completeError A B S := by
  apply Real.sSup_le _ (completeError_nonneg A B S)
  rintro _ ⟨R, hR, ρ, τ, hτ, hm, σ, σ', hσ, hσ', rfl⟩
  let : Countable R := hR
  obtain ⟨α, hα, _⟩ := extendedState A ρ
  obtain ⟨β, hβ, _⟩ := extendedState B ρ
  have hDσ : Applies D α σ := fun i j T =>
    (hσ i j T).trans (hα i j (D.pull T)).symm
  have hDσ' : Applies D β σ' := fun i j T =>
    (hσ' i j T).trans (hβ i j (D.pull T)).symm
  exact (predual_applies D hDσ hDσ').trans (le_completeError hτ hm hα hβ)

/-- Both comparisons use the same joint input and its promised marginal. -/
theorem completeError_triangle (A B C : Channel H K) (S : Set (State H)) :
    completeError A C S ≤ completeError A B S + completeError B C S := by
  apply Real.sSup_le _ (add_nonneg (completeError_nonneg A B S) (completeError_nonneg B C S))
  rintro _ ⟨R, hR, ρ, τ, hτ, hm, σ, σ', hσ, hσ', rfl⟩
  let : Countable R := hR
  obtain ⟨β, hβ, _⟩ := extendedState B ρ
  exact (predual_triangle σ β σ').trans
    (add_le_add (le_completeError hτ hm hσ hβ) (le_completeError hτ hm hβ hσ'))

theorem ErrorLE_post {Φ Ψ : Pull H K} {δ : ℝ} {S : Set (State H)} (D : Channel K L)
    (h : ErrorLE Φ Ψ δ S) : ErrorLE (Φ ∘ D.pull) (Ψ ∘ D.pull) δ S := by
  obtain ⟨A, B, hp, he⟩ := h
  exact ⟨postChannel A D, postChannel B D, fun T => hp (D.pull T),
    (completeError_post A B D S).trans he⟩

theorem ErrorLE_postChannel {A B : Channel H K} {δ : ℝ} {S : Set (State H)}
    (D : Channel K L) (h : ErrorLE A.pull B.pull δ S) :
    ErrorLE (postChannel A D).pull (postChannel B D).pull δ S :=
  ErrorLE_post D h

theorem channel_eq_of_pull_eq {A B : Channel H K}
    (h : ∀ T, A.pull T = B.pull T) : A = B := by
  have hp : A.pull = B.pull := ContinuousLinearMap.ext h
  rcases A with ⟨⟨pullA, _, _⟩, _⟩
  rcases B with ⟨⟨pullB, _, _⟩, _⟩
  change pullA = pullB at hp
  subst pullB
  rfl

theorem ErrorLE_triangle {Φ Ψ Χ : Pull H K} {δ ε : ℝ} {S : Set (State H)}
    (h₁ : ErrorLE Φ Ψ δ S) (h₂ : ErrorLE Ψ Χ ε S) : ErrorLE Φ Χ (δ + ε) S := by
  obtain ⟨A, B, hp, he⟩ := h₁
  obtain ⟨B', C, hp', he'⟩ := h₂
  have hB : B = B' := channel_eq_of_pull_eq fun T => (hp T).2.symm.trans (hp' T).1
  subst B'
  exact ⟨A, C, fun T => ⟨(hp T).1, (hp' T).2⟩,
    (completeError_triangle A B C S).trans (add_le_add he he')⟩

end QG.Scalar.Records
