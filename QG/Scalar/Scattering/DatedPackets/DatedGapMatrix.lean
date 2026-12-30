import QG.Scalar.Scattering.DatedPackets.DatedGapDaughters
import QG.Scalar.Scattering.DatedPackets.DatedGapTensor
import QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
import QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
import QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra
import QG.Scalar.Scattering.Products.SingleRange

/-! The tensor matrix of the dated daughters against the adjoint ordered split. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Boson.TensorTests Fields
open private singleShell_preserving pairTotal_pullback from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private ae_symmetrize_congr from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private fieldJoinAppend fieldJoinAppend_preserving from QG.Scalar.Scattering.DatedPackets.FieldJoinWave
open private sectorInner_swap from QG.Scalar.Scattering.DatedPackets.FieldOpeningTest
open private swapTwo from QG.Scalar.Scattering.Collision.Angular.MixedChartInjection
open private sectorInner_add_right_of_memLp from QG.Scalar.Scattering.Shifts.HardShiftLiftAlgebra

private theorem addSlot_single_ae {a b : Sector 1} {f g : Amp}
    (hf : a =ᵐ[volume] oneBody f) (hg : b =ᵐ[volume] oneBody g) :
    addSlot a b =ᵐ[volume] productLabel ![f,g] := by
  have he := (fieldJoinAppend_preserving 1 1).symm (fieldJoinAppend 1 1)
  filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae hf,
    (Measure.quasiMeasurePreserving_snd.comp he.quasiMeasurePreserving).ae hg] with k h₀ h₁
  change a (k ∘ Fin.castAdd 1) = oneBody f (k ∘ Fin.castAdd 1) at h₀
  change b (k ∘ Fin.natAdd 1) = oneBody g (k ∘ Fin.natAdd 1) at h₁
  funext i
  simp only [addSlot, ← Function.comp_def, h₀, h₁, productLabel]
  change _ = ∏ j : Fin 2, ![f,g] j (k j) (i j)
  rw [Fin.prod_univ_two]
  rfl

private theorem symmetrize_productPair (f g : Amp) :
    symmetrize (productLabel ![f,g]) =
      (2 : ℂ)⁻¹ • (productLabel ![f,g] + productLabel ![g,f]) := by
  funext k i
  have hSwap : productLabel ![f,g] (k ∘ swapTwo) (i ∘ swapTwo) = productLabel ![g,f] k i := by
    simp only [productLabel, Fin.prod_univ_two, Function.comp_apply, swapTwo,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact mul_comm _ _
  rw [symmetrize_two_slots, hSwap]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem productPair_memLp {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (b : Spins 2) : MemLp (fun k => productLabel ![f,g] k b) 2 volume := by
  refine product_mem ?_ b
  intro i
  fin_cases i
  · exact hf
  · exact hg

/-- Both labelled tensor orderings contribute to the matrix against the
adjoint split. The binomial and ordered-row normalizations give one factor
of the inverse quantum of action for each ordering. -/
theorem datedGap_matrix {c : Constants} {x : Realized c} {S : Sectors x.H}
    (p : Packets x) (hF : x.F = S.fock c.hbar) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) (hfTT : TensorOnly f) (hgTT : TensorOnly g)
    (d : Axis × Axis) (h : Space3 → ℂ)
    (hu : Amplitude (fun k => h k • screenCoordinate (tt d.1 d.2) k)) :
    let u : Amp := fun k => h k • screenCoordinate (tt d.1 d.2) k
    let K (f g : Amp) (a b : Axis × Axis) (z : Space3 × Space3) :=
      (rareReturn_gapShell cut D n z : ℂ) * conj (fastTensorGap c a b d z) *
        f z.1 (tt a.1 a.2) * g z.2 (tt b.1 b.2) * conj (h (z.1+z.2))
    ⟪datedGapDaughters p S cut D n (p.single u),
      (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))⟫_ℂ =
      (c.hbar : ℂ)⁻¹ * ∑ a : Axis × Axis, ∑ b : Axis × Axis,
        ∫ z, (K f g a b z + K g f a b z) := by
  intro u K
  let J := (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))
  let T := datedGapRow c cut D n (S.wave 1 (p.single u))
  let U := datedGapRow c cut D n (rareSingleSector u)
  have hSingle {w : Amp} (hw : Amplitude w) : S.wave 1 (p.single w) =ᵐ[volume] oneBody w := by
    change (S.fock c.hbar).wave 1 (p.single w) =ᵐ[volume] _
    rw [← hF]
    exact single_wave p hw
  have hParent : T =ᵐ[volume] U := by
    filter_upwards [pairTotal_pullback.ae
      (singleShell_preserving.quasiMeasurePreserving.ae (hSingle hu))] with k hk
    change S.wave 1 (p.single u) (fun _ => k 0 + k 1) =
      rareSingleSector u (fun _ => k 0 + k 1) at hk
    funext s
    simp only [T, U, datedGapRow, hk]
  have hJoin : S.wave 2 J =ᵐ[volume]
      ((Real.sqrt 2 : ℂ) / 2) • (productLabel ![f,g] + productLabel ![g,f]) := by
    refine (orderedSplit_adjoint_wave S 1 1 (p.single f) (p.single g)).trans ?_
    have hRoot : Real.sqrt (((1 + 1).choose 1 : ℕ) : ℝ) = Real.sqrt 2 := by norm_num [Nat.choose]
    rw [hRoot, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    have hAdd := ae_symmetrize_congr (addSlot_single_ae (hSingle hf) (hSingle hg))
    refine (hAdd.const_smul (Real.sqrt 2 : ℂ)).trans (ae_of_all _ fun k => ?_)
    rw [symmetrize_productPair, smul_smul, div_eq_mul_inv]
  have hMatrix :
      ⟪datedGapDaughters p S cut D n (p.single u),J⟫_ℂ = sectorInner T (S.wave 2 J) := by
    rw [← inner_conj_symm, datedGapDaughters_inner p hF, sectorInner_swap]
  have hU (b : Spins 2) : MemLp (fun k => U k b) 2 volume :=
    ((datedGap_ordered S c cut D n (p.single u)).1 b).ae_eq
      (hParent.mono fun _ hk => congrFun hk b)
  obtain ⟨hfg, hIntfg⟩ := datedGap_tensor c cut D n hf hg hfTT hgTT d h hu
  obtain ⟨hgf, hIntgf⟩ := datedGap_tensor c cut D n hg hf hgTT hfTT d h hu
  change sectorInner U (productLabel ![f,g]) =
    (Real.sqrt 2 : ℂ) / (c.hbar : ℂ) * ∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K f g a b z at hfg
  change sectorInner U (productLabel ![g,f]) =
    (Real.sqrt 2 : ℂ) / (c.hbar : ℂ) * ∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K g f a b z at hgf
  have hSum :
      (∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, (K f g a b z + K g f a b z)) =
        (∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K f g a b z) +
          (∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K g f a b z) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => integral_add (hIntfg a b) (hIntgf a b)
  have hRoot : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : 0 ≤ (2 : ℝ))
  rw [hMatrix, sectorInner_congr hParent hJoin, sectorInner_const_smul_right,
    sectorInner_add_right_of_memLp hU (productPair_memLp hf hg) (productPair_memLp hg hf),
    hfg, hgf, hSum]
  calc
    _ = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) / 2) *
        ((c.hbar : ℂ)⁻¹ * ((∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K f g a b z) +
          (∑ a : Axis × Axis, ∑ b : Axis × Axis, ∫ z, K g f a b z))) := by ring
    _ = _ := by rw [hRoot]; norm_num

end QG.Scalar.Scattering
