import QG.Scalar.BlackHoles.Records.Outgoing.HousingTensorAssembly

/-! Finite permutation identities for the canonical marker and appended soft legs. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Canonical.BH.Driven

private theorem housing_symmetrize_left {A B I Z : Type*} [Fintype A] [Fintype I]
    [DecidableEq A] [DecidableEq I]
    (e : A ⊕ B ≃ I) (F : (A → Z) → ℂ) (G : (B → Z) → ℂ) (z : I → Z) :
    (∑ π : Equiv.Perm I, (∑ τ : Equiv.Perm A, F (z ∘ π ∘ e ∘ Sum.inl ∘ τ)) *
      G (z ∘ π ∘ e ∘ Sum.inr)) =
    ((Fintype.card A).factorial : ℂ) *
      ∑ π : Equiv.Perm I, F (z ∘ π ∘ e ∘ Sum.inl) * G (z ∘ π ∘ e ∘ Sum.inr) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (τ : Equiv.Perm A) :
      (∑ π : Equiv.Perm I, F (z ∘ π ∘ e ∘ Sum.inl ∘ τ) * G (z ∘ π ∘ e ∘ Sum.inr)) =
        ∑ π : Equiv.Perm I, F (z ∘ π ∘ e ∘ Sum.inl) * G (z ∘ π ∘ e ∘ Sum.inr) := by
    let t : Equiv.Perm I := e.symm.trans ((Equiv.sumCongr τ (Equiv.refl B)).trans e)
    have hl (i : A) : t (e (.inl i)) = e (.inl (τ i)) := by simp [t]
    have hr (i : B) : t (e (.inr i)) = e (.inr i) := by simp [t]
    let f (π : Equiv.Perm I) := F (z ∘ π ∘ e ∘ Sum.inl) * G (z ∘ π ∘ e ∘ Sum.inr)
    calc
      _ = ∑ π : Equiv.Perm I, f ((Equiv.mulRight t) π) := by
        refine Finset.sum_congr rfl fun π _ => ?_
        have h₁ : z ∘ π ∘ e ∘ Sum.inl ∘ τ = z ∘ (Equiv.mulRight t) π ∘ e ∘ Sum.inl := by
          funext i
          change z (π (e (.inl (τ i)))) = z ((π * t) (e (.inl i)))
          rw [Equiv.Perm.mul_apply, hl]
        have h₂ : z ∘ π ∘ e ∘ Sum.inr = z ∘ (Equiv.mulRight t) π ∘ e ∘ Sum.inr := by
          funext i
          change z (π (e (.inr i))) = z ((π * t) (e (.inr i)))
          rw [Equiv.Perm.mul_apply, hr]
        exact congrArg₂ (· * ·) (congrArg F h₁) (congrArg G h₂)
      _ = _ := Equiv.sum_comp (Equiv.mulRight t) f
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

/-- The residual-first ordering of the three distinct blocks. -/
private def housing_marker_order (n m : ℕ) : Fin (n + 3 + m) ≃ Fin (n + m + 3) :=
  finCongr (Nat.add_right_comm n 3 m)

private def housing_permute_marker (n m : ℕ) : Equiv.Perm (Fin (n + m + 3)) :=
  let toBlocks : Fin (n + m + 3) ≃ (Fin n ⊕ Fin m) ⊕ Fin 3 :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let fromBlocks : (Fin n ⊕ Fin 3) ⊕ Fin m ≃ Fin (n + m + 3) :=
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
      (finSumFinEquiv.trans (housing_marker_order n m))
  toBlocks.trans ((Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      ((Equiv.sumAssoc _ _ _).symm.trans fromBlocks)))

private def housing_marker_head (n m : ℕ) (i : Fin (n + 3)) : Fin (n + m + 3) :=
  housing_marker_order n m (Fin.castAdd m i)

private def housing_marker_tail (n m : ℕ) (i : Fin m) : Fin (n + m + 3) :=
  housing_marker_order n m (Fin.natAdd (n + 3) i)

private theorem housing_permute_marker_body {n m : ℕ} (i : Fin n) :
    housing_permute_marker n m (Fin.castAdd 3 (Fin.castAdd m i)) =
      housing_marker_head n m (Fin.castAdd 3 i) := by simp [housing_permute_marker, housing_marker_head]

private theorem housing_permute_marker_mark {n m : ℕ} (i : Fin 3) :
    housing_permute_marker n m (Fin.natAdd (n+m) i) =
      housing_marker_head n m (Fin.natAdd n i) := by simp [housing_permute_marker, housing_marker_head]

private theorem housing_permute_marker_soft {n m : ℕ} (i : Fin m) :
    housing_permute_marker n m (Fin.castAdd 3 (Fin.natAdd n i)) =
      housing_marker_tail n m i := by simp [housing_permute_marker, housing_marker_tail]

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

private def housingMarkerRaw {n : ℕ} (a : ℝ) (U : Set ℝ)
    (g : Space3 → Sector n) (z : Fin (n + 3) → Space3 × Component) : ℂ :=
  let k := Prod.fst ∘ z
  let σ := Prod.snd ∘ z
  let y := fun i : Fin 3 => Fin.natAdd n i
  let t := fun i : Fin n => Fin.castAdd 3 i
  let q := c.length • ∑ i, k (y i)
  if (∀ i, σ (y i) = sc) ∧ Body.row p c a false true q (k ∘ t) (σ ∘ t) ∧
      Body.price p c a true (k ∘ t) ∈ U then
    (∏ i, Body.marker a false (frequency c (k (y i)))) * g q (k ∘ t) (σ ∘ t)
  else 0

/-- The combined residual coefficient keeps the original body price and row
conditions and multiplies by the soft wave on the appended residual legs. -/
def housingMarkerResidual {n m : ℕ} (a : ℝ) (U : Set ℝ)
    (g : Space3 → Sector n) (W : Sector m) : Space3 → Sector (n + m) :=
  fun q k σ =>
    let h := fun i : Fin n => Fin.castAdd m i
    let l := fun i : Fin m => Fin.natAdd n i
    if Body.row p c a false true q (k ∘ h) (σ ∘ h) ∧ Body.price p c a true (k ∘ h) ∈ U then
      g q (k ∘ h) (σ ∘ h) * W (k ∘ l) (σ ∘ l)
    else 0

set_option maxHeartbeats 800000 in
/-- At a fixed total occupation, appending soft legs gives an exact new
marker section provided every nonzero summand passes the attached row test. -/
theorem housingMarkerSection_append {n m : ℕ} (a : ℝ) (U : Set ℝ)
    (g : Space3 → Sector n) (W : Sector m) (k : Shell (n + m + 3)) (σ : Spins (n + m + 3))
    (hrow : ∀ (π : Equiv.Perm (Fin (n+m+3))),
      let t := fun i : Fin (n+m) => π (Fin.castAdd 3 i)
      let q := c.length • ∑ i : Fin 3, k (π (Fin.natAdd (n+m) i))
      let h := fun i : Fin n => t (Fin.castAdd m i)
      let l := fun i : Fin m => t (Fin.natAdd n i)
      Body.row p c a false true q (k ∘ h) (σ ∘ h) →
      Body.price p c a true (k ∘ h) ∈ U → g q (k ∘ h) (σ ∘ h) ≠ 0 →
      W (k ∘ l) (σ ∘ l) ≠ 0 →
      Body.row p c a false true q (k ∘ t) (σ ∘ t)) :
    (∑ π : Equiv.Perm (Fin (n + m + 3)),
      Body.sectionWave p x a false true U g (k ∘ π ∘ housing_marker_head n m)
        (σ ∘ π ∘ housing_marker_head n m) *
      W (k ∘ π ∘ housing_marker_tail n m) (σ ∘ π ∘ housing_marker_tail n m)) =
      ((n + 3).factorial : ℂ) *
        Body.sectionWave p x a false true Set.univ (housingMarkerResidual (c := c) (p := p) a U g W) k σ := by
  let e := finSumFinEquiv.trans (housing_marker_order n m)
  let z := fun i => (k i, σ i)
  let L := fun y : Fin m → Space3 × Component => W (Prod.fst ∘ y) (Prod.snd ∘ y)
  let F := housingMarkerRaw (c := c) (p := p) a U g
  have hsym := housing_symmetrize_left e F L z
  have he₁ (i : Fin (n+3)) : e (.inl i) = housing_marker_head n m i := rfl
  have he₂ (i : Fin m) : e (.inr i) = housing_marker_tail n m i := rfl
  have hlhs : (∑ π : Equiv.Perm (Fin (n+m+3)),
      Body.sectionWave p x a false true U g (k ∘ π ∘ housing_marker_head n m)
        (σ ∘ π ∘ housing_marker_head n m) *
        W (k ∘ π ∘ housing_marker_tail n m) (σ ∘ π ∘ housing_marker_tail n m)) =
      ∑ π : Equiv.Perm (Fin (n+m+3)), (∑ τ : Equiv.Perm (Fin (n+3)),
        F (z ∘ π ∘ e ∘ Sum.inl ∘ τ)) * L (z ∘ π ∘ e ∘ Sum.inr) := by
    refine Finset.sum_congr rfl fun π _ => ?_
    rfl
  simp only [Fintype.card_fin] at hsym
  rw [hlhs, hsym]
  congr 1
  let H (π : Equiv.Perm (Fin (n+m+3))) := F (z ∘ π ∘ e ∘ Sum.inl) * L (z ∘ π ∘ e ∘ Sum.inr)
  calc
    _ = ∑ π : Equiv.Perm (Fin (n+m+3)), H (π * (housing_permute_marker n m).symm) :=
      (Equiv.sum_comp (Equiv.mulRight (housing_permute_marker n m).symm) H).symm
    _ = _ := by
      unfold Body.sectionWave
      refine Finset.sum_congr rfl fun π _ => ?_
      have hb (i : Fin n) : (housing_permute_marker n m).symm
          (housing_marker_head n m (Fin.castAdd 3 i)) = Fin.castAdd 3 (Fin.castAdd m i) :=
        (housing_permute_marker n m).symm_apply_eq.mpr (housing_permute_marker_body i).symm
      have hm (i : Fin 3) : (housing_permute_marker n m).symm
          (housing_marker_head n m (Fin.natAdd n i)) = Fin.natAdd (n+m) i :=
        (housing_permute_marker n m).symm_apply_eq.mpr (housing_permute_marker_mark i).symm
      have hl (i : Fin m) : (housing_permute_marker n m).symm (housing_marker_tail n m i) =
          Fin.castAdd 3 (Fin.natAdd n i) :=
        (housing_permute_marker n m).symm_apply_eq.mpr (housing_permute_marker_soft i).symm
      simp only [H, F, L, housingMarkerRaw, housingMarkerResidual, z, Function.comp_def,
        he₁, he₂, Equiv.Perm.mul_apply, hb, hm, hl,
        Set.mem_univ, and_true]
      split <;> rename_i hs
      · split <;> rename_i ht
        · rw [ite_eq_left hs.2, mul_assoc]
        · rw [mul_assoc]
          apply mul_eq_zero_of_right
          by_contra hn
          exact ht ⟨hs.1, hrow π hs.2.1 hs.2.2
            (fun hg => hn (mul_eq_zero_of_left hg _)) (fun hw => hn (mul_eq_zero_of_right _ hw))⟩
      · rw [zero_mul]
        split <;> rename_i ht
        · rw [ite_eq_right (fun hk => hs ⟨ht.1, hk⟩), mul_zero]
        · rfl

end QG.Scalar.Records
