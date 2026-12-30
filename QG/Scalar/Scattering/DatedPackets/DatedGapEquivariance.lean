import QG.Scalar.Scattering.DatedPackets.DatedGapCovariance
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairMate

/-! Symmetries of the unsigned daughter vector specified by the ordered gap row. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields QG.Scalar.Binding
open BindingSourceRotation (spinMix)
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private carrierRotation_wave carrierSign_wave restRotation singleShell_preserving
  pairTotal_pullback from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private orderedPlaneCoefficient from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private mixedCoefficient_mate tensorScalarVertex_mate tensorTensorScreened_mate
  gapVertexCoefficient_mate from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairMate
open private sign_zero_wave mate_zero_wave rotation_zero_wave from
  QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairUpSymmetry
open private ae_symmetrize_congr from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private spinMix_perm from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation

variable {H : Hilbert}

private theorem planeCoefficient_sign (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : Space3 × Space3) (b : Spins 2) (t : Component) :
    orderedPlaneCoefficient c cut D n z (b 0) (b 1) t * RowSign.weight (fun _ : Fin 1 => t) =
      RowSign.weight b * orderedPlaneCoefficient c cut D n z (b 0) (b 1) t := by
  rcases h₀ : b 0 with ⟨i,j⟩ | u <;> rcases h₁ : b 1 with ⟨a,d⟩ | w <;> rcases t with ⟨r,s⟩ | q
  all_goals
    first | cases u | skip
    first | cases w | skip
    first | cases q | skip
    simp [orderedPlaneCoefficient, RowSign.weight, Fin.prod_univ_two, h₀, h₁, sc]

private theorem datedGap_sign (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    datedGapRow c cut D n (S.wave 1 (S.sign v)) =ᵐ[volume]
      (fun k b => RowSign.weight b * datedGapRow c cut D n (S.wave 1 v) k b) := by
  filter_upwards [pairTotal_pullback.ae (singleShell_preserving.quasiMeasurePreserving.ae
    (carrierSign_wave S v 1))] with k hk
  change ∀ t : Spins 1, S.wave 1 (S.sign v) (fun _ => k 0 + k 1) t =
    RowSign.weight t * S.wave 1 v (fun _ => k 0 + k 1) t at hk
  funext b
  unfold datedGapRow
  rw [mul_left_comm (RowSign.weight b), Finset.mul_sum _ _ (RowSign.weight b)]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hk, ← mul_assoc (orderedPlaneCoefficient c cut D n (k 0,k 1) (b 0) (b 1) t),
    planeCoefficient_sign, mul_assoc]

private theorem planeCoefficient_mate (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (z : Space3 × Space3) (a b t : Component) :
    orderedPlaneCoefficient c cut D n (-z.1,-z.2) a b t =
      conj (orderedPlaneCoefficient c cut D n z a b t) := by
  rcases a with ⟨i,j⟩ | ⟨⟩ <;> rcases b with ⟨d,e⟩ | ⟨⟩ <;> rcases t with ⟨r,s⟩ | ⟨⟩
  all_goals simp only [orderedPlaneCoefficient, map_zero]
  · exact gapVertexCoefficient_mate cut D n _ (tensorTensorScreened_mate c r s (tt i j) (tt d e)) z
  · exact mixedCoefficient_mate c cut D n i j z
  · exact gapVertexCoefficient_mate cut D n _ (tensorScalarVertex_mate c r s) z

private theorem datedGap_mate (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    datedGapRow c cut D n (S.wave 1 (S.mate v)) =ᵐ[volume]
      mateSector (datedGapRow c cut D n (S.wave 1 v)) := by
  filter_upwards [pairTotal_pullback.ae (singleShell_preserving.quasiMeasurePreserving.ae
    (S.wave_mate v 1))] with k hk
  have hNeg : -(fun _ : Fin 1 => k 0 + k 1) = (fun _ => (-k) 0 + (-k) 1) := by
    funext i
    exact neg_add _ _
  change S.wave 1 (S.mate v) (fun _ => k 0 + k 1) =
    mateSector (S.wave 1 v) (fun _ => k 0 + k 1) at hk
  funext b
  simp only [datedGapRow, mateSector, map_mul, map_sum, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [congrFun hk (fun _ => t)]
  have h := planeCoefficient_mate c cut D n ((-k) 0,(-k) 1) (b 0) (b 1) t
  simp only [Pi.neg_apply, neg_neg] at h
  simp only [mateSector, hNeg, h, Pi.neg_apply]

private theorem symmetrize_sign {m : ℕ} (f : Sector m) :
    symmetrize (fun k b => RowSign.weight b * f k b) =
      (fun k b => RowSign.weight b * symmetrize f k b) := by
  funext k b
  simp only [symmetrize, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  have h : RowSign.weight (b ∘ π) = RowSign.weight b :=
    Equiv.prod_comp π (fun i => if b i = sc then (-1 : ℂ) else 1)
  rw [h]

private theorem symmetrize_mate (f : Sector 2) :
    symmetrize (mateSector f) = mateSector (symmetrize f) := by
  funext k b
  simp only [symmetrize, mateSector, map_div₀, map_sum, map_natCast]
  rfl

private theorem symmetrize_rotation {m : ℕ} (R : Space3 ≃ₗᵢ[ℝ] Space3) (f : Sector m) :
    symmetrize (fun k => spinMix R (f (vacancyShellIsometry R.symm m k))) =
      (fun k => spinMix R (symmetrize f (vacancyShellIsometry R.symm m k))) := by
  funext k b
  let q := vacancyShellIsometry R.symm m k
  calc
    _ = (∑ π : Equiv.Perm (Fin m), spinMix R (fun t => f (q ∘ π) (t ∘ π)) b) /
        (Nat.factorial m : ℂ) := by
      unfold symmetrize
      congr 1
      exact Finset.sum_congr rfl fun π _ => spinMix_perm R (f (q ∘ π)) π b
    _ = _ := by
      simp only [spinMix, symmetrize, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, q]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun π _ => by ring

/-- The wave specification of the unsigned daughter map intertwines the
actual carrier sign, mate, and every physical rotation. -/
theorem datedGap_equivariance (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (T : H.E → H.E)
    (hT : ∀ v, S.wave 2 (T v) =ᵐ[volume] symmetrize (datedGapRow c cut D n (S.wave 1 v)) ∧
      ∀ m, m ≠ 2 → S.wave m (T v) =ᵐ[volume] 0) :
    (∀ v, T (S.sign v) = S.sign (T v)) ∧
    (∀ v, T (S.mate v) = S.mate (T v)) ∧
    ∀ g v, T (wickVertexDyadic_physicalRotation S g v) =
      wickVertexDyadic_physicalRotation S g (T v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    apply S.ext
    intro m
    by_cases hm : m = 2
    · subst m
      have h := (hT (S.sign v)).1.trans (ae_symmetrize_congr (datedGap_sign S c cut D n v))
      rw [symmetrize_sign] at h
      filter_upwards [h, carrierSign_wave S (T v) 2, (hT v).1] with k hL hs hR
      funext b
      rw [hL, hs b, hR]
    · exact ((hT (S.sign v)).2 m hm).trans (sign_zero_wave S ((hT v).2 m hm)).symm
  · intro v
    apply S.ext
    intro m
    by_cases hm : m = 2
    · subst m
      have h := (hT (S.mate v)).1.trans (ae_symmetrize_congr (datedGap_mate S c cut D n v))
      rw [symmetrize_mate] at h
      exact h.trans ((S.wave_mate (T v) 2).trans (mateSector_congr (hT v).1)).symm
    · exact ((hT (S.mate v)).2 m hm).trans (mate_zero_wave S ((hT v).2 m hm)).symm
  · intro g v
    let V := wickVertexDyadic_physicalRotation S g
    let R := restRotation g
    apply S.ext
    intro m
    by_cases hm : m = 2
    · subst m
      have hRow : datedGapRow c cut D n (S.wave 1 (V v)) =ᵐ[volume]
          (fun k => spinMix R (datedGapRow c cut D n (S.wave 1 v) (vacancyShellIsometry R.symm 2 k))) :=
        (datedGap_rotate S c cut D n g v).mono fun _ hk => funext hk
      have h := (hT (V v)).1.trans (ae_symmetrize_congr hRow)
      rw [symmetrize_rotation] at h
      filter_upwards [h, carrierRotation_wave S g (T v) 2,
        (vacancyShellIsometry_measurePreserving R.symm 2).quasiMeasurePreserving.ae (hT v).1]
        with k hL hV hR
      exact hL.trans ((funext hV).trans (congrArg (spinMix R) hR)).symm
    · exact ((hT (V v)).2 m hm).trans (rotation_zero_wave S g ((hT v).2 m hm)).symm

end QG.Scalar.Scattering
