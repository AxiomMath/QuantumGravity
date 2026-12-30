import QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScalarBlock
import QG.Scalar.Fields.Occupation.TripleFibre
import QG.Scalar.Scattering.Radial.Injections

/-! Symmetric completed occupation blocks for a second splitting. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private tripleSplit from QG.Scalar.Fields.Occupation.TripleFibre
open private SplitPlane splitMeasure incidentMeasure splitCoordinates splitIncident_quasiPreserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private pairMomenta pairMomenta_preserving from QG.Scalar.Fields.Returns.Laws.RareFilterGraph

private def occupationPermute {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    SpinWave n →ₗᵢ[ℂ] SpinWave n :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (shell_perm_preserving σ)

private def symmetrizedSpinCoord {n : ℕ} (f : Spins n → SpinWave n) (s : Spins n) : SpinWave n :=
  (n.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), occupationPermute σ (f (s ∘ σ))

private theorem symmetrizedSpinCoord_ae {n : ℕ} (f : Spins n → SpinWave n) (s : Spins n) :
    symmetrizedSpinCoord f s =ᵐ[volume] fun k => symmetrize (fun q a => f a q) k s := by
  let F (σ : Equiv.Perm (Fin n)) := occupationPermute σ (f (s ∘ σ))
  have hF := ae_all_iff.mpr (fun σ : Equiv.Perm (Fin n) =>
    Lp.coeFn_compMeasurePreserving (f (s ∘ σ)) (shell_perm_preserving σ))
  filter_upwards [Lp.coeFn_smul ((n.factorial : ℂ)⁻¹) (∑ σ, F σ),
    Lp.coeFn_finsetSum Finset.univ F, hF] with k hs hsum hk
  change (((n.factorial : ℂ)⁻¹) • ∑ σ, F σ : SpinWave n) k = _
  rw [hs, Pi.smul_apply, hsum, Finset.sum_apply]
  simp only [symmetrize, div_eq_inv_mul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  exact hk σ

private theorem symmetrizedSpinCoord_norm {n : ℕ} (f : Spins n → SpinWave n) {B : ℝ}
    (hf : ∀ s, ‖f s‖ ≤ B) (s : Spins n) : ‖symmetrizedSpinCoord f s‖ ≤ B := by
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [symmetrizedSpinCoord, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ‖occupationPermute σ (f (s ∘ σ))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hfac.le)
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), B :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => by
        rw [LinearIsometry.norm_map]; exact hf _) (inv_nonneg.mpr hfac.le)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hfac.ne', one_mul]

/-- Realize an ordered spin family on the original completed carrier after
the standard symmetric projection. The norm estimate uses the sum of the
actual component prices. -/
theorem rareReturn_liftOccupation {H : Hilbert} (S : Sectors H) {n : ℕ}
    (f : Spins n → SpinWave n) (hf : Ordered (fun k s => f s k)) :
    ∃ v : H.E, S.wave n v =ᵐ[volume] symmetrize (fun k s => f s k) ∧
      (∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0) ∧
      ‖v‖^2 = ∑ s : Spins n, ‖symmetrizedSpinCoord f s‖^2 := by
  obtain ⟨v, hv, hz⟩ := single_sector S (QG.Scalar.Scattering.ordered_symmetrize hf)
  have he (s : Spins n) : spinCoord S n s v = symmetrizedSpinCoord f s := by
    apply Lp.ext
    have hw : (fun k => S.wave n v k s) =ᵐ[volume]
        (fun k => symmetrize (fun q a => f a q) k s) := hv.mono fun _ h => congrFun h s
    exact (spinCoord_ae S v s).trans (hw.trans (symmetrizedSpinCoord_ae f s).symm)
  refine ⟨v, hv, hz, ?_⟩
  have hi := sector_only_pairing S hz v
  rw [sector_pairing] at hi
  have h := congrArg Complex.re hi
  simpa only [Complex.re_sum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re, he] using h

private theorem tripleSplit_preserving : MeasurePreserving tripleSplit
    (volume : Measure (Shell 3)) (splitMeasure (volume : Measure Space3)) := by
  change MeasurePreserving tripleSplit volume ((volume : Measure SplitPlane).prod volume)
  rw [← Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow Space3)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) 2))

private theorem pairMomenta_symm_preserving :
    MeasurePreserving pairMomenta.symm (incidentMeasure (volume : Measure Space3)) volume := by
  have hP := pairMomenta_preserving.symm pairMomenta
  rw [Measure.volume_eq_prod] at hP
  exact hP

private def pairSpinLp {H : Hilbert} (S : Sectors H) (i j : Axis) :
    H.E →L[ℂ] Lp ℂ 2 (incidentMeasure (volume : Measure Space3)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ pairMomenta.symm pairMomenta_symm_preserving).toContinuousLinearMap.comp
    (spinCoord S 2 ![tt i j, sc])

private theorem pairSpinLp_ae {H : Hilbert} (S : Sectors H) (i j : Axis) (v : H.E) :
    pairSpinLp S i j v =ᵐ[incidentMeasure (volume : Measure Space3)]
      fun z => S.wave 2 v (pairMomenta.symm z) ![tt i j, sc] :=
  (Lp.coeFn_compMeasurePreserving (spinCoord S 2 ![tt i j, sc] v) pairMomenta_symm_preserving).trans
    (pairMomenta_symm_preserving.quasiMeasurePreserving.ae_eq_comp (spinCoord_ae S v ![tt i j, sc]))

private abbrev splitToTriple :
    Lp ℂ 2 (splitMeasure (volume : Measure Space3)) →ₗᵢ[ℂ] SpinWave 3 :=
  Lp.compMeasurePreservingₗᵢ ℂ tripleSplit tripleSplit_preserving

private theorem tripleSplit_apply (k : Shell 3) : tripleSplit k = ((k 0, k 1), k 2) := rfl

private def tensorScalarOccupationCoord {H : Hilbert} (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) : SpinWave 3 :=
  (2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis,
    splitToTriple (rareReturn_tensorScalarBlock volume c cut D n i j (pairSpinLp S i j v))

private def scalarTripleSpin : Spins 3 := fun _ => sc

private def scalarOccupationOrdered (g : SpinWave 3) (s : Spins 3) : SpinWave 3 :=
  if s = scalarTripleSpin then g else 0

private theorem scalarTripleSpin_update (s : Spins 3) (b : Fin 3) (i j : Axis) :
    Function.update s b (tt i j) ≠ scalarTripleSpin := by
  intro h
  have hs := congrFun h b
  simp [scalarTripleSpin, tt, sc] at hs

private theorem scalarOccupation_ordered (g : SpinWave 3) :
    Ordered (fun k s => scalarOccupationOrdered g s k) := by
  refine ⟨fun s => Lp.memLp _, ?_⟩
  have h0 := Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))
  filter_upwards [h0] with k hk s b
  have hz (i j : Axis) : scalarOccupationOrdered g (Function.update s b (tt i j)) k = 0 := by
    simp only [scalarOccupationOrdered, scalarTripleSpin_update s b i j, ite_false, hk,
      Pi.zero_apply]
  simp [Screen, hz]

private theorem liftScalarOccupation {H : Hilbert} (S : Sectors H) (g : SpinWave 3) :
    ∃ y : H.E, S.wave 3 y =ᵐ[volume] symmetrize (fun k s => scalarOccupationOrdered g s k) ∧
      (∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) ∧ ‖y‖ ≤ ‖g‖ := by
  let f := scalarOccupationOrdered g
  obtain ⟨y, hy, hz, hn⟩ := rareReturn_liftOccupation S f (scalarOccupation_ordered g)
  have hchosen (s : Spins 3) (σ : Equiv.Perm (Fin 3)) :
      s ∘ σ = scalarTripleSpin ↔ s = scalarTripleSpin := by
    constructor
    · intro hs
      funext b
      have h := congrFun hs (σ.symm b)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, scalarTripleSpin] using h
    · rintro rfl
      rfl
  have hzero (s : Spins 3) (hs : s ≠ scalarTripleSpin) : symmetrizedSpinCoord f s = 0 := by
    simp only [symmetrizedSpinCoord, f, scalarOccupationOrdered, hchosen, hs, ite_false,
      map_zero, Finset.sum_const_zero, smul_zero]
  have hchosenBound : ‖symmetrizedSpinCoord f scalarTripleSpin‖ ≤ ‖g‖ := by
    apply symmetrizedSpinCoord_norm
    intro s
    by_cases hs : s = scalarTripleSpin <;>
      simp only [f, scalarOccupationOrdered, hs, ite_true, ite_false, norm_zero,
        norm_nonneg, le_refl]
  refine ⟨y, hy, hz, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [hn, Finset.sum_eq_single scalarTripleSpin]
  · exact pow_le_pow_left₀ (norm_nonneg _) hchosenBound 2
  · intro s _ hs
    simp [hzero s hs]
  · simp

private theorem ae_symmetrize_congr {n : ℕ} {f g : Sector n} (h : f =ᵐ[volume] g) :
    symmetrize f =ᵐ[volume] symmetrize g := by
  have H := ae_all_iff.mpr (fun σ : Equiv.Perm (Fin n) =>
    (shell_perm_preserving σ).quasiMeasurePreserving.ae_eq_comp h)
  filter_upwards [H] with k hk
  funext s
  unfold symmetrize
  congr 1
  exact Finset.sum_congr rfl fun σ _ => congrFun (hk σ) (s ∘ σ)

private theorem tensorScalarOccupationCoord_ae {H : Hilbert} (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    tensorScalarOccupationCoord S c cut D n v =ᵐ[volume] fun k =>
      (2 * Real.sqrt 3 : ℂ) * ∑ i : Axis, ∑ j : Axis,
        rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) (k 0, k 1) *
          S.wave 2 v ![k 0 + k 1, k 2] ![tt i j, sc] := by
  let ν : Measure Space3 := volume
  let F (i j : Axis) := rareReturn_tensorScalarBlock ν c cut D n i j (pairSpinLp S i j v)
  let G (i j : Axis) := splitToTriple (F i j)
  have hG (i j : Axis) : G i j =ᵐ[volume] fun k =>
      rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) (k 0, k 1) *
        S.wave 2 v ![k 0 + k 1, k 2] ![tt i j, sc] := by
    have hF := rareReturn_tensorScalarBlock_ae ν c cut D n i j (pairSpinLp S i j v)
    have hP := (splitIncident_quasiPreserving ν).ae_eq_comp (pairSpinLp_ae S i j v)
    have hcomp := Lp.coeFn_compMeasurePreserving (F i j) tripleSplit_preserving
    filter_upwards [hcomp, tripleSplit_preserving.quasiMeasurePreserving.ae_eq_comp hF,
      tripleSplit_preserving.quasiMeasurePreserving.ae hP] with k hk hF hP
    change Lp.compMeasurePreserving tripleSplit tripleSplit_preserving (F i j) k = _
    rw [hk]
    change F i j (tripleSplit k) = _
    change F i j (tripleSplit k) =
      rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) (tripleSplit k).1 *
        pairSpinLp S i j v ((tripleSplit k).1.1 + (tripleSplit k).1.2, (tripleSplit k).2) at hF
    rw [hF]
    change pairSpinLp S i j v (splitCoordinates (tripleSplit k)).2 = _ at hP
    rw [tripleSplit_apply] at hP ⊢
    change pairSpinLp S i j v (k 0 + k 1, k 2) =
      S.wave 2 v (pairMomenta.symm (k 0 + k 1, k 2)) ![tt i j, sc] at hP
    rw [hP]
    rfl
  have hsum := ae_all_iff.mpr (fun i : Axis => Lp.coeFn_finsetSum Finset.univ (G i))
  have hG' := ae_all_iff.mpr fun i : Axis => ae_all_iff.mpr (hG i)
  filter_upwards [Lp.coeFn_smul (2 * Real.sqrt 3 : ℂ) (∑ i, ∑ j, G i j),
    Lp.coeFn_finsetSum Finset.univ (fun i => ∑ j, G i j), hsum, hG'] with k h₁ h₂ h₃ h₄
  change ((2 * Real.sqrt 3 : ℂ) • ∑ i, ∑ j, G i j : SpinWave 3) k = _
  rw [h₁, Pi.smul_apply, h₂, Finset.sum_apply, smul_eq_mul]
  simp only [h₃, Finset.sum_apply, h₄]

/-- The ordered two-to-three Wick kernel lifts to the original Fock
carrier. Only the three-scalar output survives, with the factor
`2√3` before the standard symmetric projection. -/
theorem rareReturn_tensorScalarOccupation {H : Hilbert} (S : Sectors H)
    (c : Constants) (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    ∃ y : H.E,
      S.wave 3 y =ᵐ[volume] symmetrize (fun k s =>
        if s = (fun _ => sc) then
          (2 * Real.sqrt 3 : ℂ) * ∑ i : Axis, ∑ j : Axis,
            rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorScalarVertex c i j) (k 0, k 1) *
              S.wave 2 v ![k 0 + k 1, k 2] ![tt i j, sc]
        else 0) ∧
      (∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0) ∧
      ‖y‖ ≤ ‖tensorScalarOccupationCoord S c cut D n v‖ := by
  obtain ⟨y, hy, hz, hn⟩ := liftScalarOccupation S (tensorScalarOccupationCoord S c cut D n v)
  refine ⟨y, hy.trans (ae_symmetrize_congr ?_), hz, hn⟩
  filter_upwards [tensorScalarOccupationCoord_ae S c cut D n v,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hk h0
  funext s
  have hS : scalarTripleSpin = fun _ => sc := rfl
  by_cases hs : s = scalarTripleSpin
  · simp only [scalarOccupationOrdered, hs, ite_true, hk, hS]
  · simp only [scalarOccupationOrdered, hs, ite_false, ← hS, h0, Pi.zero_apply]

end QG.Scalar.Fields
