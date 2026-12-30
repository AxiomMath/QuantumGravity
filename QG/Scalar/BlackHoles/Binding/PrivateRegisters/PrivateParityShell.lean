import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateParity
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateSignExterior
import QG.Canonical.BlackHoles.BodyPlacement

/-! Select one scalar parity while retaining the shell, rotation and exterior bounds. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped Classical

namespace QG.Scalar.Binding.PrivateParityShell

open PressureFillingOccupationLocalization (test)

private theorem wave_parity {c : Constants} (x : Realized c) (e : Bool)
    (j : ℕ) (u : x.H.E) :
    ∀ᵐ k ∂volume, ∀ σ : Spins j,
      x.F.wave j (RowSign.parity x.θ.boundary.symmetry e u) k σ =
        (1 / 2 : ℂ) * (x.F.wave j u k σ +
          RowSign.eigenvalue e * (RowSign.weight σ * x.F.wave j u k σ)) := by
  let F := RowTableSpectrum.sectors x
  let D := x.θ.boundary.symmetry
  let z := RowSign.eigenvalue e
  rw [RowSign.parity_apply]
  filter_upwards [F.wave_smul j (1 / 2 : ℂ) (u + z • D.sign u),
    F.wave_add j u (z • D.sign u), F.wave_smul j z (D.sign u),
    RowSign.wave_sign D j u] with k h₁ h₂ h₃ h₄ σ
  change x.F.wave j ((1 / 2 : ℂ) • (u + z • D.sign u)) k σ = _
  change x.F.wave j ((1 / 2 : ℂ) • (u + z • D.sign u)) k =
    (1 / 2 : ℂ) • x.F.wave j (u + z • D.sign u) k at h₁
  change x.F.wave j (u + z • D.sign u) k =
    x.F.wave j u k + x.F.wave j (z • D.sign u) k at h₂
  change x.F.wave j (z • D.sign u) k = z • x.F.wave j (D.sign u) k at h₃
  rw [h₁, h₂, h₃]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, h₄]
  rfl

private theorem parity_singlet {c : Constants} (x : Realized c) (e : Bool)
    {u : x.H.E} (hu : BodyPlacement.RotationSinglet x u) :
    BodyPlacement.RotationSinglet x (RowSign.parity x.θ.boundary.symmetry e u) := by
  intro A hA
  let D := x.θ.boundary.symmetry
  have hcomm := DFunLike.congr_fun (RowSign.rotation_sign x A hA).eq u
  change x.F.boost A (D.sign u) = D.sign (x.F.boost A u) at hcomm
  simp only [RowSign.parity_apply, map_smul, map_add]
  rw [hcomm, hu A hA]

private theorem even_with_markers {n : ℕ} (e : Bool) (σ : Spins n)
    (h : RowSign.weight σ = RowSign.eigenvalue e) :
    Even ((Finset.univ.filter (fun j => σ j = sc)).card + (if e then 3 else 0) + 3) := by
  have hweight : RowSign.weight σ = (-1 : ℂ) ^ (Finset.univ.filter (fun j => σ j = sc)).card := by
    rw [RowSign.weight, ← Finset.prod_filter, Finset.prod_const]
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).mp
  rw [pow_add, pow_add, ← hweight, h]
  cases e <;> norm_num [RowSign.eigenvalue]

/-- A selected parity range retains at least half the source rank and inherits
its shell support, singlet property and exterior estimate. -/
theorem select {c : Constants} (x : Realized c) (S : Submodule ℂ x.H.E)
    [FiniteDimensional ℂ S] {n : ℕ} (P : Shell n → Spins n → Prop) {ℓ r B : ℝ}
    (hℓ : 0 < ℓ) (hB : 0 ≤ B)
    (h : ∀ v ∈ S,
      BodyPlacement.RotationSinglet x v ∧
      (∀ j, j ≠ n → x.F.wave j v =ᵐ[volume] 0) ∧
      (∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 → P k σ) ∧
      ‖test x hℓ r n v‖ ≤ B * ‖v‖) :
    ∃ (e : Bool) (T : Submodule ℂ x.H.E), FiniteDimensional ℂ T ∧
      Module.finrank ℂ S ≤ 2 * Module.finrank ℂ T ∧
      ∀ v ∈ T,
        BodyPlacement.RotationSinglet x v ∧
        (∀ j, j ≠ n → x.F.wave j v =ᵐ[volume] 0) ∧
        (∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
          P k σ ∧ Even ((Finset.univ.filter (fun j => σ j = sc)).card +
            (if e then 3 else 0) + 3)) ∧
        ‖test x hℓ r n v‖ ≤ 2 * B * ‖v‖ := by
  obtain ⟨e, T, hT, hrank, hpreimage⟩ := PrivateParity.select_parity x S
  refine ⟨e, T, hT, hrank, ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl, hnorm⟩ := hpreimage v hv
  obtain ⟨hsinglet, hzero, hP, htest⟩ := h u hu
  refine ⟨parity_singlet x e hsinglet, ?_, ?_, ?_⟩
  · intro j hj
    filter_upwards [wave_parity x e j u, hzero j hj] with k hw hz
    change x.F.wave j u k = 0 at hz
    funext σ
    change x.F.wave j (RowSign.parity x.θ.boundary.symmetry e u) k σ = 0
    simp [hw σ, hz]
  · let D := x.θ.boundary.symmetry
    let v := RowSign.parity D e u
    let z := RowSign.eigenvalue e
    have heig := (RowTableSpectrum.sectors x).wave_smul n z v
    change x.F.wave n (z • v) =ᵐ[volume] z • x.F.wave n v at heig
    rw [← RowSign.parity_eigen D e u] at heig
    filter_upwards [wave_parity x e n u, hP, heig, RowSign.wave_sign D n v]
      with k hp hPu he hs σ hn
    change x.F.wave n (D.sign v) k = z • x.F.wave n v k at he
    change x.F.wave n v k σ ≠ 0 at hn
    have heq : RowSign.weight σ * x.F.wave n v k σ = z * x.F.wave n v k σ := by
      rw [← hs σ, he]
      rfl
    refine ⟨hPu σ ?_, even_with_markers e σ (mul_right_cancel₀ hn heq)⟩
    intro h0
    apply hn
    change x.F.wave n (RowSign.parity x.θ.boundary.symmetry e u) k σ = 0
    rw [hp σ, h0]
    simp
  · refine (PrivateSignExterior.test_parity_le x hℓ r n e u).trans (htest.trans ?_)
    calc
      B * ‖u‖ ≤ B * (2 * ‖RowSign.parity x.θ.boundary.symmetry e u‖) :=
        mul_le_mul_of_nonneg_left hnorm hB
      _ = _ := by ring

end QG.Scalar.Binding.PrivateParityShell
