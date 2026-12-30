import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateCompression
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateOperators

/-! Recoil-insensitive digits on finitely many physical high subspaces.
Each cell is selected in the orthogonal complement of the earlier
moment rows. The energy mesh is compressed on the very same digits. -/

noncomputable section

open QG.ScalarModel QG.Recognition
open scoped Classical InnerProductSpace ComplexOrder

namespace QG.Scalar.Binding.PrivateCodes

variable {H : Hilbert} {d : ℕ} {α β γ ι : Type}

private theorem operators [Fintype α] (A : α → Op H)
    (hd : 0 < d)
    (hfit : (d - 1) * (4 * Fintype.card α + 1) ^ 2 < Module.finrank ℂ H.E) :
    ∃ (V : Iso (Dits d) H) (c : α → ℂ), ∀ k v u,
      ⟪V v, A k (V u)⟫_ℂ = c k * ⟪v, u⟫_ℂ := by
  obtain ⟨B, hp, hs, h⟩ := PrivateOperators.positive_partition A
  rw [pow_two, ← mul_assoc] at hfit
  obtain ⟨V, m, _, _, hV⟩ := PrivateCompression.effects B hp hs hd hfit
  exact ⟨V, h d V m hV⟩

private theorem restricted [Fintype α] [Fintype β] (S : Submodule ℂ H.E)
    (A : α → Op H) (w : β → H.E) (hd : 0 < d)
    (hfit : Fintype.card β + (d - 1) * (4 * Fintype.card α + 1) ^ 2 <
      Module.finrank ℂ S) :
    ∃ (V : Iso (Dits d) H) (c : α → ℂ), (∀ v, V v ∈ S) ∧
      (∀ i v, ⟪w i, V v⟫_ℂ = 0) ∧ ∀ k v u, ⟪V v, A k (V u)⟫_ℂ = c k * ⟪v, u⟫_ℂ := by
  let : FiniteDimensional ℂ S := FiniteDimensional.of_finrank_pos (Nat.zero_lt_of_lt hfit)
  let L : S →ₗ[ℂ] (β → ℂ) :=
    LinearMap.pi fun i => (innerₛₗ ℂ (w i)).comp S.subtype
  let K : Hilbert := { E := L.ker }
  let U : Iso K H := S.subtypeₗᵢ.comp L.ker.subtypeₗᵢ
  have hr : Module.finrank ℂ L.range ≤ Fintype.card β := by
    simpa using (Submodule.finrank_le L.range)
  have hK : (d - 1) * (4 * Fintype.card α + 1) ^ 2 < Module.finrank ℂ K.E := by
    rw [← L.finrank_range_add_finrank_ker] at hfit
    exact lt_of_add_lt_add_left (lt_of_le_of_lt (Nat.add_le_add_right hr _) hfit)
  obtain ⟨V, c, h⟩ := operators (H := K) (fun k => sandwich U.toContinuousLinearMap (A k)) hd hK
  refine ⟨U.comp V, c, fun v => (V v).val.property, fun i v => ?_, fun k v u => ?_⟩
  · exact congrFun (LinearMap.mem_ker.mp (V v).property) i
  · exact (sandwichEntry U.toContinuousLinearMap (A k) (V v) (V u)).symm.trans (h k v u)

variable [Fintype ι] [Fintype β] [Fintype γ]
    (S : ι → Submodule ℂ H.E) (T : ι → β → Op H) (P : ι → γ → Op H)

/-- Sufficient dimension for a common d-letter code on the whole finite
family of cells. The first term counts the maximum number of mixed
moment tests against the earlier cells, with no rank loss at singularities. -/
def cost (cells moments bins d : ℕ) : ℕ :=
  cells * (moments * (moments * d)) + (d - 1) * (4 * (moments * moments + bins) + 1) ^ 2

local notation "X" => (β × β ⊕ γ)

private def read (i : ι) : X → Op H :=
  Sum.elim (fun a => (T i a.1).adjoint.comp (T i a.2)) (P i)

variable (hd : 0 < d)
    (hfit : ∀ i, cost (Fintype.card ι) (Fintype.card β) (Fintype.card γ) d < Module.finrank ℂ (S i))

include hd hfit in
private theorem extend (i : ι) (s : Finset ι) (Z : ι → Iso (Dits d) H) :
    ∃ (V : Iso (Dits d) H) (c : X → ℂ), (∀ v, V v ∈ S i) ∧
      (∀ j ∈ s, ∀ a b q v, ⟪T j a (Z j (ket q)), T i b (V v)⟫_ℂ = 0) ∧
      ∀ k v u, ⟪V v, read T P i k (V u)⟫_ℂ = c k * ⟪v, u⟫_ℂ := by
  let w (a : s × β × β × Fin d) :=
    (T i a.2.2.1).adjoint (T a.1 a.2.1 (Z a.1 (ket a.2.2.2)))
  have h := hfit i
  unfold cost at h
  have hsize : Fintype.card (s × β × β × Fin d) + (d-1) * (4 * Fintype.card X + 1)^2 <
      Module.finrank ℂ (S i) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_sum]
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.card_le_univ s)) _) h
  obtain ⟨V, c, hv, hw, ha⟩ := restricted (S i) (read T P i) w hd hsize
  refine ⟨V, c, hv, ?_, ha⟩
  intro j hj a b q v
  rw [← ContinuousLinearMap.adjoint_inner_left]
  exact hw (⟨j,hj⟩,a,b,q) v

include hd hfit in
private theorem closed_family (s : Finset ι) :
    ∃ (Z : ι → Iso (Dits d) H) (c : ι → X → ℂ),
      (∀ i ∈ s, ∀ v, Z i v ∈ S i) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b q l, ⟪T i a (Z i (ket q)), T j b (Z j (ket l))⟫_ℂ = 0) ∧
      ∀ i ∈ s, ∀ k v u, ⟪Z i v, read T P i k (Z i u)⟫_ℂ = c i k * ⟪v, u⟫_ℂ := by
  induction s using Finset.induction_on with
  | empty =>
    have hzero (i : ι) : Nonempty (Iso (Dits d) H) := by
      have h := hfit i
      unfold cost at h
      obtain ⟨V,_⟩ := restricted (S i) (read T P i) (fun _ : Empty => 0) hd (by
        simp only [Fintype.card_ofIsEmpty, zero_add, Fintype.card_sum, Fintype.card_prod]
        exact lt_of_le_of_lt (Nat.le_add_left _ _) h)
      exact ⟨V⟩
    exact ⟨fun i => Classical.choice (hzero i), 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨Z, c, hm, ho, hr⟩ := ih
    obtain ⟨V, m, hV, hv, h⟩ := extend S T P hd hfit i s Z
    have ne {j : ι} (hj : j ∈ s) : j ≠ i := fun e => hi (e ▸ hj)
    refine ⟨Function.update Z i V, Function.update c i m, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using hV
      · simpa only [Function.update_of_ne (ne hj)] using hm j hj
    · intro j hj₀ k hk₀ hne a b q l
      rcases Finset.mem_insert.mp hj₀ with rfl | hj
      · have hk' := (Finset.mem_insert.mp hk₀).resolve_left hne.symm
        rw [Function.update_self, Function.update_of_ne hne.symm, ← inner_conj_symm,
          hv k hk' b a l (ket q), map_zero]
      · rw [Function.update_of_ne (ne hj)]
        rcases Finset.mem_insert.mp hk₀ with rfl | hk
        · rw [Function.update_self, hv j hj a b q (ket l)]
        · rw [Function.update_of_ne (ne hk), ho j hj k hk hne]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa using h
      · simpa only [Function.update_of_ne (ne hj)] using hr j hj

include hd hfit in
/-- The same physical isometries obey the two momentum Gram laws and
the scalar mesh law. The selected subspaces stay inside the supplied
high ranges on every vector. -/
theorem select :
    ∃ (Z : ι → Iso (Dits d) H) (M : ι → β → β → ℂ) (μ : ι → γ → ℂ),
      (∀ i v, Z i v ∈ S i) ∧
      (∀ i j, i ≠ j → ∀ a b q l, ⟪T i a (Z i (ket q)), T j b (Z j (ket l))⟫_ℂ = 0) ∧
      (∀ i a b v u, ⟪T i a (Z i v), T i b (Z i u)⟫_ℂ = M i a b * ⟪v,u⟫_ℂ) ∧
      ∀ i k v u, ⟪Z i v, P i k (Z i u)⟫_ℂ = μ i k * ⟪v,u⟫_ℂ := by
  obtain ⟨Z,c,hm,ho,hr⟩ := closed_family S T P hd hfit Finset.univ
  refine ⟨Z, fun i a b => c i (.inl (a,b)), fun i k => c i (.inr k),
    fun i => hm i (Finset.mem_univ _),
    fun i j => ho i (Finset.mem_univ _) j (Finset.mem_univ _), ?_,
    fun i k => hr i (Finset.mem_univ _) (.inr k)⟩
  intro i a b v u
  rw [← ContinuousLinearMap.adjoint_inner_right]
  exact hr i (Finset.mem_univ _) (.inl (a,b)) v u

end QG.Scalar.Binding.PrivateCodes
