import QG.Scalar.BlackHoles.Records.Memory.JoinCappedNumberPrice

/-! Gibbs entropy on the literal join with a common prompt subspace. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

/-- A single one-particle basis diagonalizes the Schur price and separates
the common prompt from its priced orthogonal complement. -/
theorem promptSchur_axes {I : Type} [Fintype I] (P : Submodule ℂ (Register I).E)
    (W : Op (Register I)) (hW : 1 ≤ W) :
    ∃ (U : Unitary (Register I) (Register I)) (m : I → ℝ),
      (∀ j, promptSchurPrice P (CFC.sqrt W) (U (ket j)) = (m j : ℂ) • U (ket j)) ∧
      (∀ j, m j = 0 ↔ U (ket j) ∈ P) ∧
      (∀ j, m j ≠ 0 → U (ket j) ∈ Pᗮ) := by
  let H := Register I
  let T : Op H := promptSchurPrice P (CFC.sqrt W)
  have hT : T.IsSymmetric := (promptSchurPrice_nonneg P (CFC.sqrt W)).isSelfAdjoint.isSymmetric
  let e := Fintype.equivFin I
  have hcard : Module.finrank ℂ H.E = Fintype.card I :=
    Module.finrank_eq_card_basis (EuclideanSpace.basisFun I ℂ).toBasis
  let b := (hT.eigenvectorBasis hcard).reindex e.symm
  let m (j : I) := hT.eigenvalues hcard (e j)
  let U : Unitary H H := b.repr.symm
  have hU (j : I) : U (ket j) = b j := b.repr_symm_single j
  have he (j : I) : T (U (ket j)) = (m j : ℂ) • U (ket j) := by
    rw [hU]
    have hb : b j = hT.eigenvectorBasis hcard (e j) := by
      change ((hT.eigenvectorBasis hcard).reindex e.symm) j = _
      rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    rw [hb]
    exact hT.apply_eigenvectorBasis hcard (e j)
  refine ⟨U, m, he, ?_, ?_⟩
  · intro j
    rw [← promptSchurPrice_eq_zero_iff P (CFC.sqrt W) (promptHeatFactor W hW).2]
    change m j = 0 ↔ T (U (ket j)) = 0
    rw [he, smul_eq_zero, Complex.ofReal_eq_zero]
    simp [hU, b.orthonormal.ne_zero j]
  · intro j hj
    rw [Submodule.mem_orthogonal']
    intro p hp
    have hz : T p = 0 := promptSchurPrice_eq_zero P (CFC.sqrt W) hp
    have hz' := hT (U (ket j)) p
    change ⟪T (U (ket j)), p⟫_ℂ = ⟪U (ket j), T p⟫_ℂ at hz'
    rw [he, hz, inner_zero_right, inner_smul_left, Complex.conj_ofReal] at hz'
    exact (mul_eq_zero.mp hz').resolve_left (Complex.ofReal_ne_zero.mpr hj)

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- The mounted Gibbs test for four times the prompt Schur price, with
separate prices for the actual count-excess flags. The heat trace comes
from the full heat operator, and the auxiliary cost is proportional to
the dimension of the common prompt and the logarithm of the old cap. -/
theorem joinOnly_entropy_le_promptSchurGibbs (V : Run Q r)
    {ρ : State Letters} {ν : State Q.tape.H} (hν : Reduced V.read.record.pull ρ ν)
    {ι κ K : Type} [Fintype ι] [Fintype κ] [Fintype K]
    (axes : ι ⊕ κ ≃ ↥(joinOnlyPart Q))
    (U : Unitary (Register ↥(joinOnlyPart Q)) (Register ↥(joinOnlyPart Q)))
    (P : Submodule ℂ (Register ↥(joinOnlyPart Q)).E)
    (W W_inv : Op (Register ↥(joinOnlyPart Q))) (hW : 1 ≤ W)
    (hInv : ∀ v, W_inv ((CFC.sqrt W).adjoint (CFC.sqrt W v)) = v)
    (basis : OrthonormalBasis K ℂ (Register ↥(joinOnlyPart Q)).E)
    (w : K → ℝ) (hw : ∀ j, 1 ≤ w j)
    (hSpectral : ∀ j, W_inv (basis j) = ((w j)⁻¹ : ℂ) • basis j)
    (m : ι → ℝ)
    (hHeat : ∀ j, U (ket (axes (Sum.inl j))) ∈ Pᗮ)
    (hEig : ∀ j, promptSchurPrice P (CFC.sqrt W) (U (ket (axes (Sum.inl j)))) =
      (m j : ℂ) • U (ket (axes (Sum.inl j))))
    (hPrompt : ∀ j, U (ket (axes (Sum.inr j))) ∈ P)
    (flag : ↥(joinCountOverflowLabels V) → ℝ) {β : ℝ} (hβ : 1 ≤ β) :
    let cost := joinGibbsPrice (joinGibbsDigitChart V axes) (fun j => 4 * m j) flag
    let test := joinGibbsMountedPrice V (joinSpectralBasis V U) cost
    ∃ t, V.read.d.size ν (joinOnlyPart Q) t ∧
      t ≤ β * (ν.read (V.read.d.read (joinOnlyPart Q) test)).re +
        (2 * Real.exp (1 - β) * (∑ j, Real.exp (-w j)) +
          (Module.finrank ℂ P : ℝ) * Real.log ((V.oldReceipt.cap : ℝ) + 1) +
          Real.log (1 + ∑ j, Real.exp (-(β * flag j)))) := by
  let u (j : ι) := U (ket (axes (Sum.inl j)))
  have hu : Orthonormal ℂ u :=
    ((EuclideanSpace.basisFun ↥(joinOnlyPart Q) ℂ).map U).orthonormal.comp _
      (axes.injective.comp Sum.inl_injective)
  have hm (j : ι) : 1 ≤ m j := by
    have hform := promptSchurPrice_form_ge P (CFC.sqrt W) (promptHeatFactor W hW).2 (hHeat j)
    have hnorm : (⟪u j, u j⟫_ℂ).re = 1 := by
      change RCLike.re ⟪u j, u j⟫_ℂ = 1
      rw [inner_self_eq_norm_sq, hu.1 j, one_pow]
    change ‖u j‖ ^ 2 ≤ (⟪u j, promptSchurPrice P (CFC.sqrt W) (u j)⟫_ℂ).re at hform
    have hEig' : promptSchurPrice P (CFC.sqrt W) (u j) = (m j : ℂ) • u j := hEig j
    rwa [hEig', inner_smul_right, Complex.re_ofReal_mul, hnorm, mul_one, hu.1 j, one_pow] at hform
  have hprice (j : ι) : 1 ≤ 4 * m j := by linarith only [hm j]
  have htrace := promptSchurPrice_heatTrace P (CFC.sqrt W) W_inv
    (promptHeatFactor W hW).2 hInv u hu hHeat basis m w hw hEig hSpectral (β := 1) le_rfl
  simp only [mul_one, one_mul] at htrace
  let v (j : κ) : P := ⟨U (ket (axes (Sum.inr j))), hPrompt j⟩
  have hv : Orthonormal ℂ v := by
    have hv' : Orthonormal ℂ (fun j : κ => U (ket (axes (Sum.inr j)))) :=
      ((EuclideanSpace.basisFun ↥(joinOnlyPart Q) ℂ).map U).orthonormal.comp
      (fun j : κ => axes (Sum.inr j)) (axes.injective.comp Sum.inr_injective)
    exact ⟨fun j => hv'.1 j, fun _ _ hne => hv'.2 hne⟩
  have hdim : (Fintype.card κ : ℝ) ≤ Module.finrank ℂ P := by
    exact_mod_cast hv.linearIndependent.fintype_card_le_finrank
  have haux := (joinAuxiliaryDigits_log_card_le V axes).trans
    (mul_le_mul_of_nonneg_right hdim (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  have hscale : 0 ≤ 2 * Real.exp (1 - β) := mul_nonneg (by norm_num) (Real.exp_nonneg _)
  obtain ⟨t, ht, hg⟩ := joinOnly_entropy_le_spectralGibbs V hν U axes hprice flag hβ
  refine ⟨t, ht, hg.trans (add_le_add_right ?_ _)⟩
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_left htrace hscale) haux) _

end QG.Scalar.Records
