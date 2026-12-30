import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorHighEnergy

/-! Coordinate ordering in the harmonic Cauchy jets. -/

noncomputable section
open Filter Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge
open private box_eq_principal_sub_contracted from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceForce

/-- At the corresponding differentiability order, permuting an ordered
coordinate word leaves its value unchanged on the open slab. -/
theorem exteriorD4Word_perm {O : Set Four} (hO : IsOpen O) {f : Function4}
    {L M : List Index} (h : L.Perm M) (hf : ContDiffOn ℝ (L.length : ℕ∞ω) f O)
    {p : Four} (hp : p ∈ O) : exteriorD4Word L f p = exteriorD4Word M f p := by
  induction h generalizing p with
  | nil => rfl
  | @cons k L M h ih =>
    have hl : ContDiffOn ℝ (L.length : ℕ∞ω) f O :=
      hf.of_le (by exact_mod_cast (Nat.le_succ L.length))
    have hEq : exteriorD4Word _ f =ᶠ[𝓝 p] exteriorD4Word _ f :=
      (show ∀ᶠ q in 𝓝 p, q ∈ O from hO.mem_nhds hp).mono fun q hq => ih hl hq
    exact (exteriorD4Word_eventuallyEq hEq [k]).eq_of_nhds
  | swap i j L =>
    apply ADM.d4_comm_at
    exact (exteriorD4Word_contDiffOn hO L 2 (by
      rw [show 2 + L.length = (j::i::L).length by simp only [List.length_cons]; omega]
      exact hf)).contDiffAt (hO.mem_nhds hp)
  | trans h₁ h₂ ih₁ ih₂ =>
    exact (ih₁ hf hp).trans (ih₂ (by simpa only [← h₁.length_eq] using hf) hp)

/-- On the harmonic chart the wave operator of an ordered word is
exactly the metric inverse contraction of its two additional derivatives. -/
theorem carrierExterior_box_word_principal {Z : Development} {p : Four}
    (hGauge : waveGauge Z.1 p) (j : ReducedComponent) (L : List Index) :
    box Z.1 (exteriorD4Word L (carrierField Z j)) p =
      ∑ i : Index, ∑ k : Index, (Z.1 p)⁻¹ i k *
        exteriorD4Word (i::k::L) (carrierField Z j) p := by
  have hTrace (a : Index) : contractedConnection Z.1 a p = 0 := hGauge a
  rw [box_eq_principal_sub_contracted]
  simp [hTrace,wavePrincipalPart,contract,secondDerivative,exteriorD4Word]

private theorem perm_two_time_indices {L : List Index} (hL : 2 ≤ L.count 0) :
    ∃ M, L.Perm (0 :: 0 :: M) := by
  have hMem : (0 : Index) ∈ L := List.count_pos_iff.mp (by omega)
  have h := List.perm_cons_erase hMem
  have hCount := h.count_eq (0 : Index)
  simp only [List.count_cons_self] at hCount
  have hMem' : (0 : Index) ∈ L.erase 0 := List.count_pos_iff.mp (by omega)
  exact ⟨(L.erase 0).erase 0, h.trans ((List.perm_cons_erase hMem').cons 0)⟩

/-- A harmonic Cauchy slice needs only the spatial derivatives of its
configuration and velocity. At each fixed total order, inversion of the
time-time principal entry recovers the remaining coordinate derivatives. -/
theorem exists_carrierExterior_timeWord_bound (n : ℕ) {A D : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ K ≥ 0, ∀ {Z : Development} {O : Set Four} {p : Four} {w : ℝ},
      IsOpen O → p ∈ O → 0 ≤ w → waveGauge Z.1 p →
      (Z.1 p)⁻¹ 0 0 ≠ 0 → ‖((Z.1 p)⁻¹ 0 0)⁻¹‖ ≤ A →
      (∀ a b, ‖(Z.1 p)⁻¹ a b‖ ≤ A) →
      (∀ j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (carrierField Z j) O) →
      (∀ j (L : List Index), L.length = n + 2 → L.count 0 ≤ 1 →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ D * w) →
      (∀ j (L : List Index), L.length = n →
        ‖box Z.1 (exteriorD4Word L (carrierField Z j)) p‖ ≤ D * w) →
      ∀ j (L : List Index), L.length = n + 2 →
        ‖exteriorD4Word L (carrierField Z j) p‖ ≤ K * w := by
  have hBound (k : ℕ) :
      ∃ K ≥ 0, ∀ {Z : Development} {O : Set Four} {p : Four} {w : ℝ},
        IsOpen O → p ∈ O → 0 ≤ w → waveGauge Z.1 p →
        (Z.1 p)⁻¹ 0 0 ≠ 0 → ‖((Z.1 p)⁻¹ 0 0)⁻¹‖ ≤ A →
        (∀ a b, ‖(Z.1 p)⁻¹ a b‖ ≤ A) →
        (∀ j, ContDiffOn ℝ ((n + 2 : ℕ) : ℕ∞ω) (carrierField Z j) O) →
        (∀ j (L : List Index), L.length = n + 2 → L.count 0 ≤ 1 →
          ‖exteriorD4Word L (carrierField Z j) p‖ ≤ D * w) →
        (∀ j (L : List Index), L.length = n →
          ‖box Z.1 (exteriorD4Word L (carrierField Z j)) p‖ ≤ D * w) →
        ∀ j (L : List Index), L.length = n + 2 → L.count 0 ≤ k →
          ‖exteriorD4Word L (carrierField Z j) p‖ ≤ K * w := by
    induction k with
    | zero =>
      exact ⟨D,hD,fun hO hp hw hGauge hTime hInv hCoeff hReg hCauchy hBox j L hLen hCount =>
        hCauchy j L hLen (by omega)⟩
    | succ k ih =>
      obtain ⟨K,hK,hPrev⟩ := ih
      let B := max D (A * (D + 15 * (A * K)))
      refine ⟨B,hD.trans (le_max_left ..),?_⟩
      intro Z O p w hO hp hw hGauge hTime hInv hCoeff hReg hCauchy hBox j L hLen hCount
      by_cases hKnown : L.count 0 ≤ 1
      · exact (hCauchy j L hLen hKnown).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hw)
      obtain ⟨M,hPerm⟩ := perm_two_time_indices (by omega : 2 ≤ L.count 0)
      have hM : M.length = n := by
        have h := hPerm.length_eq
        simp only [List.length_cons] at h
        omega
      have hMcount : M.count 0 + 2 ≤ k + 1 := by
        have h := hPerm.count_eq (0 : Index)
        simp only [List.count_cons_self] at h
        omega
      let T (a b : Index) := exteriorD4Word (a :: b :: M) (carrierField Z j) p
      let g (a b : Index) := (Z.1 p)⁻¹ a b
      have hOther' (a b : Index) (hne : a ≠ 0 ∨ b ≠ 0) :
          ‖g a b * T a b‖ ≤ A * (K * w) := by
        rw [norm_mul]
        refine mul_le_mul (hCoeff a b) (hPrev hO hp hw hGauge hTime hInv hCoeff hReg hCauchy hBox j _
          (by simp [hM]) ?_) (norm_nonneg _) hA
        rcases hne with ha | hb
        · rw [List.count_cons_of_ne ha]
          rw [List.count_cons]
          split <;> omega
        · rw [List.count_cons,List.count_cons_of_ne hb]
          split <;> omega
      let e := box Z.1 (exteriorD4Word M (carrierField Z j)) p
      let r₁ := ∑ b : Axis, g 0 b.succ * T 0 b.succ
      let r₂ := ∑ a : Axis, g a.succ 0 * T a.succ 0
      let r₃ := ∑ a : Axis, ∑ b : Axis, g a.succ b.succ * T a.succ b.succ
      have hEq : e = g 0 0 * T 0 0 + r₁ + r₂ + r₃ := by
        unfold e r₁ r₂ r₃
        rw [carrierExterior_box_word_principal hGauge j M]
        change (∑ a, ∑ b, g a b * T a b) = _
        rw [Fin.sum_univ_succ]
        simp_rw [Fin.sum_univ_succ (f := fun b => g _ b * T _ b)]
        rw [Finset.sum_add_distrib]
        ring
      have hSum {f : Axis → ℝ} {J : ℝ} (h : ∀ i, ‖f i‖ ≤ J) :
          ‖∑ i, f i‖ ≤ 3 * J :=
        (norm_sum_le _ _).trans (by simpa [Axis] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i)
      have h₁ : ‖r₁‖ ≤ 3 * (A * (K * w)) := hSum fun b => hOther' 0 b.succ (Or.inr b.succ_ne_zero)
      have h₂ : ‖r₂‖ ≤ 3 * (A * (K * w)) := hSum fun a => hOther' a.succ 0 (Or.inl a.succ_ne_zero)
      have h₃ : ‖r₃‖ ≤ 3 * (3 * (A * (K * w))) :=
        hSum fun a => hSum fun b => hOther' a.succ b.succ (Or.inl a.succ_ne_zero)
      have hSolve : T 0 0 = (g 0 0)⁻¹ * (e - r₁ - r₂ - r₃) := by
        have ht : g 0 0 ≠ 0 := hTime
        rw [hEq]
        field_simp
        ring
      have hf : ContDiffOn ℝ (L.length : ℕ∞ω) (carrierField Z j) O := by
        rw [hLen]
        exact hReg j
      rw [exteriorD4Word_perm hO hPerm hf hp]
      change ‖T 0 0‖ ≤ B * w
      rw [hSolve,norm_mul]
      have hR := (norm_sub_le (e-r₁-r₂) r₃).trans
        (add_le_add ((norm_sub_le (e-r₁) r₂).trans
          (add_le_add ((norm_sub_le e r₁).trans (add_le_add (hBox j M hM) h₁)) h₂)) h₃)
      have hPrice : ‖e - r₁ - r₂ - r₃‖ ≤ (D + 15 * (A * K)) * w := by
        refine hR.trans_eq ?_
        ring
      exact (mul_le_mul hInv hPrice (norm_nonneg _) hA).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) hw)
  obtain ⟨K,hK,hEst⟩ := hBound (n+2)
  refine ⟨K,hK,?_⟩
  intro Z O p w hO hp hw hGauge hTime hInv hCoeff hReg hCauchy hBox j L hLen
  exact hEst hO hp hw hGauge hTime hInv hCoeff hReg hCauchy hBox j L hLen
    (hLen ▸ List.count_le_length)

end QG.Scalar.Geometry.AuxiliaryPrice
