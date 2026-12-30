import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates

/-! The scalar-to-mixed Wick shell as a bounded operator on screened
occupation waves, with the standard one-to-two Wick factor. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private SplitPlane splitMeasure incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private orderedMixedRow from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpinRows
open private tensorScalarSector from QG.Scalar.Fields.Returns.Laws.RareFilterGraph
open private ae_symmetrize_congr from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private physicalPair physicalPair_preserving physicalLp_inverse
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates

variable {H : Hilbert}

private abbrev physicalPairInsert : Lp ℂ 2 (splitMeasure spectator) →ₗᵢ[ℂ] SpinWave 2 :=
  Lp.compMeasurePreservingₗᵢ (p := 2) ℂ physicalPair physicalPair_preserving

private def physicalMixedOrdered (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (s : Spins 2) : H.E →L[ℂ] SpinWave 2 :=
  match s 0, s 1 with
  | .inl (i,j), .inr _ =>
    physicalPairInsert.toContinuousLinearMap.comp
      ((rareReturn_gapMixedBlock spectator c cut D n i j).comp
        (rareReturn_ordered_physicalSingleCoord S))
  | _, _ => 0

def rareReturn_ordered_physicalOpeningShell (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) : Op H :=
  (Real.sqrt 2 : ℂ) • rareReturn_ordered_physicalLift S (physicalMixedOrdered S c cut D n)

private theorem physicalMixedCoefficient_screen (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (z : SplitPlane) :
    Screen z.1 (fun a => match a with
      | .inl (i,j) => rareReturn_gapMixedCoefficient c cut D n i j z
      | .inr _ => 0) := by
  by_cases hk : z.1 = 0
  · have he : (fun a : Component => match a with
      | .inl (i,j) => rareReturn_gapMixedCoefficient c cut D n i j z
      | .inr _ => 0) = 0 := by
      funext a
      rcases a with ⟨i,j⟩ | a <;>
        simp [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, rarePairPrefactor, hk]
    rw [he]
    exact screen_zero _
  let l := z.1+z.2
  let r := ‖z.1‖+‖z.2‖+‖l‖
  let d := 2^(3/2 : ℝ) * (2*Real.pi)^(3/2 : ℝ) *
    Real.sqrt (‖z.1‖*‖z.2‖*‖l‖)
  let B := ((-c.kappa*Real.sqrt c.hbar/d : ℝ) : ℂ) *
    ((rareReturn_gapShell cut D n z : ℂ) * ((1/(rareSplitGap z : ℂ)) - 1/(r : ℂ)))
  let T (a : Component) : ℂ := match a with
    | .inl (i,j) => TTproject z.1 (Matrix.of fun x y => l x * l y) i j
    | .inr _ => 0
  have he : (fun a : Component => match a with
      | .inl (i,j) => rareReturn_gapMixedCoefficient c cut D n i j z
      | .inr _ => 0) = B • T := by
    funext a
    rcases a with ⟨i,j⟩ | a
    · simp only [rareReturn_gapMixedCoefficient, rareReturn_openingPairKernel, rarePairPrefactor,
        Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add, mul_one, B, d, r, l, T, rareSplitGap,
        Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, div_eq_mul_inv]
      ring
    · simp [T]
  rw [he]
  exact screen_smul B (rankOne_projected_screen z.1 l hk)

private theorem physicalMixedOrdered_ae (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (u : H.E) :
    let f := rareReturn_ordered_physicalSingleCoord S u
    (fun k s => physicalMixedOrdered S c cut D n s u k) =ᵐ[volume]
      fun k s => orderedMixedRow
        (fun z i j => rareReturn_gapMixedCoefficient c cut D n i j z * f (z.1+z.2,()))
        (k 0,k 1) (s 0) (s 1) := by
  intro f
  refine (ae_all_iff.mpr fun s : Spins 2 => ?_).mono fun _ hk => funext hk
  change ∀ᵐ k ∂volume, physicalMixedOrdered S c cut D n s u k =
    orderedMixedRow (fun z i j => rareReturn_gapMixedCoefficient c cut D n i j z *
      f (z.1+z.2,())) (k 0,k 1) (s 0) (s 1)
  rcases h₀ : s 0 with ⟨i,j⟩ | a <;> rcases h₁ : s 1 with ⟨l,m⟩ | b
  · apply ae_of_all
    intro k
    simp [physicalMixedOrdered, h₀, h₁, orderedMixedRow]
  · let K := rareReturn_gapMixedBlock spectator c cut D n i j
    have h :
        physicalPairInsert (K f) =ᵐ[volume] (fun k : Shell 2 =>
          rareReturn_gapMixedCoefficient c cut D n i j (k 0,k 1) * f (k 0+k 1,())) :=
      (Lp.coeFn_compMeasurePreserving (K f) physicalPair_preserving).trans
        (physicalPair_preserving.quasiMeasurePreserving.ae_eq_comp
          (rareReturn_gapMixedBlock_ae spectator c cut D n i j f))
    filter_upwards [h] with k hk
    change physicalPairInsert (K f) k = _ at hk
    simpa only [physicalMixedOrdered, h₀, h₁, orderedMixedRow, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap] using hk
  · apply ae_of_all
    intro k
    simp [physicalMixedOrdered, h₀, h₁, orderedMixedRow]
  · apply ae_of_all
    intro k
    simp [physicalMixedOrdered, h₀, h₁, orderedMixedRow]

private theorem physicalMixedOrdered_screened (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (u : H.E) :
    Ordered (fun k s => physicalMixedOrdered S c cut D n s u k) := by
  refine ⟨fun _ => Lp.memLp _, (physicalMixedOrdered_ae S c cut D n u).mono fun k hk s t => ?_⟩
  let f := rareReturn_ordered_physicalSingleCoord S u
  have ho : Screen (k 0) (fun a => match a with
      | .inl (i,j) => rareReturn_gapMixedCoefficient c cut D n i j (k 0,k 1) *
        f (k 0+k 1,())
      | .inr _ => 0) := by
    convert screen_smul (f (k 0+k 1,())) (physicalMixedCoefficient_screen c cut D n (k 0,k 1)) using 1
    funext a
    rcases a with ⟨i,j⟩ | a <;> simp [mul_comm]
  let U : Sector 2 := fun k s => orderedMixedRow
    (fun z i j => rareReturn_gapMixedCoefficient c cut D n i j z * f (z.1+z.2,()))
    (k 0,k 1) (s 0) (s 1)
  change (fun s => physicalMixedOrdered S c cut D n s u k) = U k at hk
  change Screen (k t) (fun a => physicalMixedOrdered S c cut D n (Function.update s t a) u k)
  rw [show (fun a => physicalMixedOrdered S c cut D n (Function.update s t a) u k) =
    (fun a => U k (Function.update s t a)) from funext fun a => congrFun hk _]
  by_cases ht : t = 0
  · subst t
    rcases h : s 1 with ⟨i,j⟩ | a
    · have he : (fun b => U k (Function.update s 0 b)) = 0 := by
        funext b
        rcases b with ⟨l,m⟩ | b <;>
          simp [U, h, orderedMixedRow]
      rw [he]
      exact screen_zero _
    · convert ho using 1
      funext b
      rcases b with ⟨l,m⟩ | b <;>
        simp [U, h, orderedMixedRow]
  · rw [Fin.eq_one_of_ne_zero _ ht]
    have hzero (i j : Axis) : U k (Function.update s 1 (tt i j)) = 0 := by
      rcases h : s 0 with ⟨l,m⟩ | a <;>
        simp [U, h, orderedMixedRow, tt]
    exact ⟨fun i j => by simp only [hzero], by simp only [hzero, Finset.sum_const_zero],
      fun j => by simp only [hzero, mul_zero, Finset.sum_const_zero]⟩

private theorem physicalPermutation_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  classical
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h' := DFunLike.congr_fun h (0 : Fin 2)
    norm_num at h'
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simp [Fintype.card_perm, hne]

/-- The mixed row acts on any carrier input through its scalar
single coordinate, and has only the mixed pair wave as output. -/
theorem rareReturn_ordered_physicalOpeningShell_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (u : H.E) :
    let f := rareReturn_ordered_physicalSingleCoord S u
    let v := rareReturn_ordered_physicalOpeningShell S c cut D n u
    (S.wave 2 v =ᵐ[volume] tensorScalarSector
      (fun z i j => rareReturn_gapMixedCoefficient c cut D n i j z * f (z.1+z.2,()))) ∧
    ∀ m, m ≠ 2 → S.wave m v =ᵐ[volume] 0 := by
  classical
  intro f v
  let F := physicalMixedOrdered S c cut D n
  have hev : v = (Real.sqrt 2 : ℂ) • rareReturn_ordered_physicalLift S F u := by
    simp only [v, F, rareReturn_ordered_physicalOpeningShell, smul_apply]
  let G (z : SplitPlane) (i j : Axis) :=
    rareReturn_gapMixedCoefficient c cut D n i j z * f (z.1+z.2,())
  obtain ⟨hF,hF₀⟩ := rareReturn_ordered_physicalLift_wave S F u
    (physicalMixedOrdered_screened S c cut D n u)
  constructor
  · let U : Sector 2 := fun k s => orderedMixedRow G (k 0,k 1) (s 0) (s 1)
    have hSym : S.wave 2 (rareReturn_ordered_physicalLift S F u) =ᵐ[volume] symmetrize U :=
      hF.trans (ae_symmetrize_congr (physicalMixedOrdered_ae S c cut D n u))
    have hne : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap 0 1} : Finset _) := by
      simp only [Finset.mem_singleton]
      intro he
      have h' := DFunLike.congr_fun he (0 : Fin 2)
      norm_num at h'
    have hNorm (k : Shell 2) (s : Spins 2) :
        (Real.sqrt 2 : ℂ) * symmetrize U k s = tensorScalarSector G k s := by
      unfold symmetrize
      rw [physicalPermutation_two, Finset.sum_insert hne, Finset.sum_singleton]
      simpa [U, Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using rareReturn_mixedWick_single_normalization G k s
    filter_upwards [S.wave_smul 2 (Real.sqrt 2 : ℂ) (rareReturn_ordered_physicalLift S F u),
      hSym] with k hk h
    rw [hev, hk, Pi.smul_apply, h]
    exact funext (hNorm k)
  · intro m hm
    filter_upwards [S.wave_smul m (Real.sqrt 2 : ℂ) (rareReturn_ordered_physicalLift S F u),
      hF₀ m hm] with k hk h
    rw [hev, hk, Pi.smul_apply, h, Pi.zero_apply, smul_zero]

end QG.Scalar.Fields
