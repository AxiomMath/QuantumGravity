import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorRead
import QG.Scalar.Measurements.Stations.Pulses.StationLetterCoefficients
import QG.Scalar.Measurements.Stations.Writing.StationBatteryCoordinates
import QG.Scalar.Measurements.Stations.Recovery.StationCodeTensor

/-! The normalized survivor columns on the complete occupation factor. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Canonical.StationRows

set_option autoImplicit false

variable {N : ℕ} {k : Scale N} {ι : Type} [DecidableEq ι] [Fintype ι]

private def survivorLetter (a : ℕ) (b : ι → Bit) : (StationCountRegister (ι → ℕ)).E :=
  ∑ r : StationLetterIndex ι, stationLetterWeight a b r • stationCountBasis _ (stationLetterNumber a r)

private theorem survivorLetter_gram {a : ℕ} (ha : 0 < a) (b d : ι → Bit) :
    ⟪survivorLetter a b, survivorLetter a d⟫_ℂ = if b = d then 1 else 0 := by
  have hb (r s : StationLetterIndex ι) :
      ⟪stationCountBasis _ (stationLetterNumber a r), stationCountBasis _ (stationLetterNumber a s)⟫_ℂ =
      if r = s then 1 else 0 := by
    rw [stationBasis_inner]
    exact ite_congr ((stationLetterNumber_injective ha).eq_iff).eq (fun _ => rfl) (fun _ => rfl)
  simp only [survivorLetter, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hb,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  convert stationLetterWeight_gram ha b d using 1
  apply Finset.sum_congr (by ext x; simp)
  intro x _
  exact mul_comm _ _

private theorem survivorLetter_entry {a : ℕ} (ha : 0 < a) (b : ι → Bit) (n : ι → ℕ) :
    ⟪stationCountBasis _ n, survivorLetter a b⟫_ℂ = ∏ j, (letterCoeff a (b j) (n j) : ℂ) := by
  simp only [survivorLetter, inner_sum, inner_smul_right]
  by_cases h : ∃ r, stationLetterNumber a r = n
  · obtain ⟨r, rfl⟩ := h
    rw [Finset.sum_eq_single r]
    · rw [stationBasis_inner, ite_eq_left rfl, mul_one]
      rfl
    · intro s _ hs
      rw [stationBasis_inner, ite_eq_right (fun he => hs ((stationLetterNumber_injective ha) he.symm)), mul_zero]
    · simp
  · have hz (j : ι) (hallowed : n j = 0 ∨ n j = a ∨ n j = 2*a) :
        ∃ t : Fin 3, a * t.val = n j := by
      rcases hallowed with h₀ | h₁ | h₂
      · exact ⟨0, by simp [h₀]⟩
      · exact ⟨1, by simp [h₁]⟩
      · exact ⟨2, by simpa [h₂] using Nat.mul_comm a 2⟩
    obtain ⟨j, hj⟩ : ∃ j, ¬(n j = 0 ∨ n j = a ∨ n j = 2*a) := by
      by_contra! hAll
      choose t ht using fun j => hz j (hAll j)
      exact h ⟨t, funext ht⟩
    have h₀ : n j ≠ 0 := fun e => hj (Or.inl e)
    have h₁ : n j ≠ a := fun e => hj (Or.inr (Or.inl e))
    have h₂ : n j ≠ 2*a := fun e => hj (Or.inr (Or.inr e))
    rw [Finset.sum_eq_zero, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [letterCoeff,h₀,h₁,h₂])]
    intro r _
    rw [stationBasis_inner, ite_eq_right (fun hr => h ⟨r,hr.symm⟩), mul_zero]

private def survivorLetterMap (a : ℕ) :
    (Register (ι → Bit)).E →ₗ[ℂ] (StationCountRegister (ι → ℕ)).E :=
  (EuclideanSpace.basisFun (ι → Bit) ℂ).toBasis.constr ℂ (survivorLetter a)

private theorem survivorLetterMap_ket (a : ℕ) (b : ι → Bit) :
    survivorLetterMap a (ket b) = survivorLetter a b :=
  (EuclideanSpace.basisFun (ι → Bit) ℂ).toBasis.constr_basis ℂ _ b

private def survivorLetterIso {a : ℕ} (ha : 0 < a) :
    Iso (Register (ι → Bit)) (StationCountRegister (ι → ℕ)) :=
  (survivorLetterMap a).isometryOfOrthonormal (v := (EuclideanSpace.basisFun (ι → Bit) ℂ).toBasis)
    (EuclideanSpace.basisFun (ι → Bit) ℂ).orthonormal
    (orthonormal_iff_ite.mpr fun b d => by
      change ⟪survivorLetterMap a (ket b), survivorLetterMap a (ket d)⟫_ℂ = _
      rw [survivorLetterMap_ket, survivorLetterMap_ket, survivorLetter_gram ha])

private theorem survivorLetterIso_entry {a : ℕ} (ha : 0 < a)
    (v : (Register (ι → Bit)).E) (n : ι → ℕ) :
    ⟪stationCountBasis _ n, survivorLetterIso ha v⟫_ℂ =
      ∑ b : ι → Bit, v b * ∏ j, (letterCoeff a (b j) (n j) : ℂ) := by
  conv_lhs => rw [← register_sum_kets v]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : survivorLetterIso ha (ket b) = survivorLetter a b := survivorLetterMap_ket a b
  rw [hb, survivorLetter_entry ha]

set_option maxHeartbeats 1200000

private theorem stationLevel_pos (k : Scale N) : 0 < k.level := by
  have := k.large
  omega

abbrev SurvivorNumber (k : Scale N) (Q : Mask) := StationCountRegister (SurvivorPorts k Q → ℕ)

def survivorNumberRaw (C : Encoder) (Q : Mask) (i : k.Places → Shares.String k.s) (m : Missing k Q) :
    (SurvivorNumber k Q).E :=
  survivorLetterIso (ι := SurvivorPorts k Q) (stationLevel_pos k) (survivorRaw C Q i m)

def survivorNumberCol (C : Encoder) (Q : Mask) (i : k.Places → Shares.String k.s) (m : Missing k Q) :
    (SurvivorNumber k Q).E :=
  survivorLetterIso (ι := SurvivorPorts k Q) (stationLevel_pos k) (survivorColumn C Q i m)

theorem survivorNumberCol_scale (C : Encoder) (Q : Mask) (i : k.Places → Shares.String k.s)
    (m : Missing k Q) : survivorNumberCol C Q i m =
      (2 : ℂ) ^ (Fintype.card k.Places * k.s) • survivorNumberRaw C Q i m := by
  unfold survivorNumberCol survivorColumn survivorNumberRaw
  exact map_smul _ _ _

theorem survivorNumberCol_orthonormal (C : Encoder) (hC : FiveCode C) (Q : Mask) (hQ : Q.card = 3) :
    Orthonormal ℂ (fun p : (k.Places → Shares.String k.s) × Missing k Q => survivorNumberCol C Q p.1 p.2) :=
  orthonormal_iff_ite.mpr fun p q => by
    let D := survivorLetterIso (ι := SurvivorPorts k Q) (stationLevel_pos k)
    change ⟪D (survivorColumn C Q p.1 p.2), D (survivorColumn C Q q.1 q.2)⟫_ℂ = _
    rw [D.inner_map_map]
    exact orthonormal_iff_ite.mp (survivorColumn_orthonormal C hC Q hQ) p q

theorem survivorNumberRaw_entry (C : Encoder) (Q : Mask) (i : k.Places → Shares.String k.s)
    (m : Missing k Q) (n : SurvivorPorts k Q → ℕ) :
    ⟪stationCountBasis _ n, survivorNumberRaw C Q i m⟫_ℂ =
      ∑ b : SurvivorBits k Q, survivorRaw C Q i m b * ∏ j, (letterCoeff k.level (b j) (n j) : ℂ) :=
  survivorLetterIso_entry (ι := SurvivorPorts k Q) (stationLevel_pos k) (survivorRaw C Q i m) n

theorem survivorNumberCol_entry (C : Encoder) (Q : Mask) (i : k.Places → Shares.String k.s)
    (m : Missing k Q) (n : SurvivorPorts k Q → ℕ) :
    ⟪stationCountBasis _ n, survivorNumberCol C Q i m⟫_ℂ =
      ∑ b : SurvivorBits k Q, survivorColumn C Q i m b * ∏ j, (letterCoeff k.level (b j) (n j) : ℂ) :=
  survivorLetterIso_entry (ι := SurvivorPorts k Q) (stationLevel_pos k) (survivorColumn C Q i m) n

end QG.Scalar.Measurements.Stations
