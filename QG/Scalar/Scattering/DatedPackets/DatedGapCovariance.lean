import QG.Scalar.Scattering.DatedPackets.DatedGapContact
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation

/-! Rotation covariance of the full ordered dated gap row. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition QG.Scalar.Binding
open BindingSourceRotation (spinEntry spinWeight spinMix)
open QG.Boson.TensorTests (screenCoordinate)
open private Rotation from QG.Scalar.Fields.Occupation.Frames
open private carrierRotation_wave restFrame restRotation singleShell_preserving
  pairTotal_pullback spinMix_sc_one gapShell_rotate from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry
open private orderedPlaneCoefficient spinSingleEquiv from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairContact
open private scalarTripleSpin from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private mixedFibre tensorFibre mixedFibre_rotate screenedVertex screenedVertex_expand
  screenedVertex_rotate scalarDaughters scalarDaughters_rotate spinMix_scalarLast_three
  rotateFibre vertexGapWeight splitGap_rotate spinEntry_toScalar spinMix_two spinMix_scale
  spinMix_add from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairCurvatureRotation

private def planeSpinSum (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) (f : Fibre) (b : Spins 2) : ℂ :=
  ∑ t : Component, orderedPlaneCoefficient c cut D n z (b 0) (b 1) t * f t

private theorem planeSpinSum_split (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) (f : Fibre) :
    planeSpinSum c cut D n z f = fun b =>
      (if b 1 = sc then mixedFibre c cut D n z (b 0) * f sc else 0) +
        vertexGapWeight cut D n z *
          (scalarDaughters c z f ![b 0,b 1,sc] + screenedVertex c z (b 0) (b 1) f) := by
  funext b
  have hScalar : (![b 0,b 1,sc] : Spins 3) = scalarTripleSpin ↔ b 0 = sc ∧ b 1 = sc := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h₀,h₁⟩
      funext i
      fin_cases i <;> first | assumption | rfl
  have hLeft (u : Unit) (a : Component) : screenedVertex c z (.inr u) a f = 0 := by
    simp [screenedVertex_expand, rareReturn_tensorTensorScreened, screenCoordinate, tt]
  have hRight (u : Unit) (a : Component) : screenedVertex c z a (.inr u) f = 0 := by
    simp [screenedVertex_expand, rareReturn_tensorTensorScreened, screenCoordinate, tt]
  simp only [scalarDaughters, hScalar]
  rcases h₀ : b 0 with ⟨i,j⟩ | u <;> rcases h₁ : b 1 with ⟨a,d⟩ | w
  all_goals
    first | cases u | skip
    first | cases w | skip
    simp only [planeSpinSum, h₀, h₁, mixedFibre, tensorFibre, Matrix.of_apply,
      orderedPlaneCoefficient, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique,
      hLeft, hRight, vertexGapWeight, rareReturn_gapVertexCoefficient, zero_mul, mul_zero,
      Finset.sum_const_zero, zero_add, add_zero, sc, tt, Sum.inl_ne_inr,
      and_false, and_true, ite_true, ite_false]
  · rw [screenedVertex_expand]
    simp only [Finset.mul_sum, mul_assoc, tt]
  · simp only [Finset.mul_sum, mul_assoc]

private theorem spinMix_one (R : Space3 ≃ₗᵢ[ℝ] Space3) (f : Fibre) (a : Component) :
    spinMix R (fun b : Spins 1 => f (b 0)) (fun _ => a) = rotateFibre R f a := by
  simp only [spinMix, spinWeight, Fin.prod_univ_one, rotateFibre]
  exact Equiv.sum_comp spinSingleEquiv (fun t => spinEntry R a t * f t)

private theorem scalarDaughters_two_rotate (R : Space3 ≃ₗᵢ[ℝ] Space3) (c : Constants)
    (z : Space3 × Space3) (f : Fibre) (b : Spins 2) :
    scalarDaughters c (R z.1,R z.2) (rotateFibre R f) ![b 0,b 1,sc] =
      spinMix R (fun t => scalarDaughters c z f ![t 0,t 1,sc]) b := by
  have hSupport : scalarDaughters c z f = fun s =>
      if s 2 = sc then scalarDaughters c z f ![s 0,s 1,sc] else 0 := by
    funext s
    by_cases hs : s 2 = sc
    · have he : (![s 0,s 1,sc] : Spins 3) = s := by
        funext i
        fin_cases i
        · rfl
        · rfl
        · exact hs.symm
      rw [ite_eq_left hs, he]
    · have he : s ≠ scalarTripleSpin := fun h => hs (congrFun h 2)
      simp only [ite_eq_right hs, scalarDaughters, ite_eq_right he]
  have hB : (![b 0,b 1] : Spins 2) = b := by
    funext i
    fin_cases i <;> rfl
  have h := scalarDaughters_rotate R c z f ![b 0,b 1,sc]
  rw [hSupport, spinMix_scalarLast_three R (fun x y => scalarDaughters c z f ![x,y,sc])] at h
  rw [← hB, spinMix_two]
  exact h

set_option maxHeartbeats 1000000 in
private theorem planeSpinSum_rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (z : Space3 × Space3)
    (hx : z.1 ≠ 0) (hy : z.2 ≠ 0) (f : Fibre) (b : Spins 2) :
    let R := (vacancyLorentzRotation A hA).val
    planeSpinSum c cut D n (R z.1,R z.2) (rotateFibre R f) b =
      spinMix R (planeSpinSum c cut D n z f) b := by
  intro R
  have hB : (![b 0,b 1] : Spins 2) = b := by
    funext i
    fin_cases i <;> rfl
  have hMix (w : Spins 2 → ℂ) : spinMix R w b =
      ∑ x, ∑ y, (spinEntry R (b 0) x * spinEntry R (b 1) y) * w ![x,y] := by
    rw [← hB, spinMix_two]
    rfl
  have hTensor : screenedVertex c (R z.1,R z.2) (b 0) (b 1) (rotateFibre R f) =
      spinMix R (fun t => screenedVertex c z (t 0) (t 1) f) b := by
    rw [hMix]
    exact screenedVertex_rotate A hA c z hx hy (b 0) (b 1) f
  have hParent : rotateFibre R f sc = f sc :=
    (spinMix_one R f sc).symm.trans (spinMix_sc_one R _)
  have hMixed :
      (if b 1 = sc then mixedFibre c cut D n (R z.1,R z.2) (b 0) * rotateFibre R f sc else 0) =
        spinMix R (fun t => if t 1 = sc then mixedFibre c cut D n z (t 0) * f sc else 0) b := by
    rw [hMix, mixedFibre_rotate, hParent]
    change _ = ∑ x, ∑ y, (spinEntry R (b 0) x * spinEntry R (b 1) y) *
      (if y = sc then mixedFibre c cut D n z x * f sc else 0)
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      spinEntry_toScalar]
    by_cases hb : b 1 = sc
    · simp only [hb, ite_true, mul_one, rotateFibre, Finset.sum_mul, mul_assoc]
    · simp only [hb, ite_false, zero_mul, Finset.sum_const_zero]
  simp only [planeSpinSum_split, spinMix_add, spinMix_scale, vertexGapWeight,
    gapShell_rotate, splitGap_rotate, hMixed, hTensor, scalarDaughters_two_rotate]

/-- The ordered daughter row intertwines physical rotations on every spin
fibre, at almost every pair of daughter momenta. -/
theorem datedGap_rotate {H : Hilbert} (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (g : Rotation) (v : H.E) :
    let R := restRotation g
    let V := wickVertexDyadic_physicalRotation S g
    ∀ᵐ k ∂volume, ∀ b : Spins 2,
      datedGapRow c cut D n (S.wave 1 (V v)) k b =
        spinMix R (datedGapRow c cut D n (S.wave 1 v) (vacancyShellIsometry R.symm 2 k)) b := by
  intro R V
  have hw := pairTotal_pullback.ae (singleShell_preserving.quasiMeasurePreserving.ae
    (carrierRotation_wave S g v 1))
  filter_upwards [hw, Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure Space3)) 0 0,
    Measure.ae_eval_ne (fun _ : Fin 2 => (volume : Measure Space3)) 1 0] with k hk hx hy
  let q := vacancyShellIsometry R.symm 2 k
  let z := (q 0,q 1)
  let f : Fibre := fun a => S.wave 1 v (fun _ => z.1 + z.2) (fun _ => a)
  have hMomentum : vacancyShellIsometry R.symm 1 (fun _ => k 0 + k 1) =
      (fun _ => z.1 + z.2) := by
    funext i
    exact R.symm.map_add (k 0) (k 1)
  have hLegs : (R z.1,R z.2) = (k 0,k 1) :=
    Prod.ext (R.apply_symm_apply _) (R.apply_symm_apply _)
  have h₀ : z.1 ≠ 0 := fun h => hx (R.symm.injective (h.trans (map_zero R.symm).symm))
  have h₁ : z.2 ≠ 0 := fun h => hy (R.symm.injective (h.trans (map_zero R.symm).symm))
  have hWave : (fun a => S.wave 1 (V v) (fun _ => k 0 + k 1) (fun _ => a)) = rotateFibre R f := by
    funext a
    change ∀ t : Spins 1, S.wave 1 (V v) (fun _ => k 0 + k 1) t =
      spinMix R (S.wave 1 v (vacancyShellIsometry R.symm 1 (fun _ => k 0 + k 1))) t at hk
    rw [hk, hMomentum, ← spinMix_one]
    congr 1
    funext t
    have ht : (fun _ : Fin 1 => t 0) = t := by
      funext i
      rw [Subsingleton.elim i 0]
    rw [show f (t 0) = S.wave 1 v (fun _ => z.1 + z.2) (fun _ => t 0) from rfl, ht]
  intro b
  change (Real.sqrt 2 : ℂ) * (planeSpinSum c cut D n (k 0,k 1)
    (fun a => S.wave 1 (V v) (fun _ => k 0 + k 1) (fun _ => a)) b) =
    spinMix R (fun t => (Real.sqrt 2 : ℂ) * planeSpinSum c cut D n z f t) b
  rw [hWave, ← hLegs, spinMix_scale]
  congr 1
  exact planeSpinSum_rotate (restFrame g) (wickVertexDyadic_restFrame_fixes_time g 1)
    c cut D n z h₀ h₁ f b

end QG.Scalar.Scattering
