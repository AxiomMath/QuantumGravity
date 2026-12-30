import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalThreePrefix

/-! Match the mixed descendant's ordered spin coordinates with the
two-colour prefix consumed by the graph estimate. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private incidentMeasure splitIncident_quasiPreserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator unitIncident_fst_preserving attachUnit attachUnit_apply attachUnit_preserving
  tensorScalarDescendantFactor from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private nextIncident_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapSecondInsertion
open private physicalPair_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates
open private ae_symmetrize_congr from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private physicalMixedDaughterRow physicalMixedReplacedPair_qmp
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalMixedDaughter
open private ordered_mixedShellCoord ordered_mixedPrefix
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledMixed

variable {H : Hilbert}

private abbrev MixedSpin := (Axis × Axis) × (Axis × Axis)

private def physicalMixedChildTerm (c : Constants) (cut : ShearCut) (D : RareGapCut) (a b : ℕ)
    (f : Lp ℂ 2 (volume : Measure Space3)) (p : MixedSpin) (k : Shell 3) : ℂ :=
  rareReturn_gapMixedCoefficient c cut D b p.2.1 p.2.2 (k 0,k 1) *
    (rareReturn_gapMixedCoefficient c cut D a p.1.1 p.1.2 (k 2,k 0+k 1) *
      f (k 2+(k 0+k 1)))

private theorem physicalMixedChildCoord_ae (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (a b : ℕ) (f : Lp ℂ 2 (volume : Measure Space3)) (p : MixedSpin) :
    (fun k s => ordered_mixedShellCoord c cut D a b p.1.1 p.1.2 p.2.1 p.2.2 f s k) =ᵐ[volume]
      fun k s => if s 0 = tt p.2.1 p.2.2 ∧ s 1 = sc ∧ s 2 = tt p.1.1 p.1.2 then
        tensorScalarDescendantFactor * physicalMixedChildTerm c cut D a b f p k else 0 := by
  let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
  let P := rareReturn_gapMixedTwoBlock spectator c cut D a b p.1.1 p.1.2 p.2.1 p.2.2 g
  let F := Lp.compMeasurePreservingₗᵢ ℂ attachUnit attachUnit_preserving P
  let mp := attachUnit_preserving.quasiMeasurePreserving
  have hP := mp.ae (rareReturn_gapMixedTwoBlock_ae spectator c cut D a b p.1.1 p.1.2 p.2.1 p.2.2 g)
  have hMap := (splitIncident_quasiPreserving spectator).comp
    ((nextIncident_preserving spectator).quasiMeasurePreserving.comp
      ((splitIncident_quasiPreserving (incidentMeasure spectator)).comp mp))
  have hInput := hMap.ae_eq_comp (Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving)
  have hF : F =ᵐ[volume] fun k => physicalMixedChildTerm c cut D a b f p k := by
    filter_upwards [Lp.coeFn_compMeasurePreserving P attachUnit_preserving, hP, hInput]
      with k hk hP hI
    change F k = P (attachUnit k) at hk
    change P (attachUnit k) = _ at hP
    rw [hk, hP, attachUnit_apply]
    dsimp only
    change g (k 2+(k 0+k 1), ()) = f (k 2+(k 0+k 1)) at hI
    rw [hI]
    rfl
  filter_upwards [Lp.coeFn_smul tensorScalarDescendantFactor F, hF,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))] with k hs hk hz
  funext s
  by_cases h : s 0 = tt p.2.1 p.2.2 ∧ s 1 = sc ∧ s 2 = tt p.1.1 p.1.2
  · simp only [ordered_mixedShellCoord, ite_eq_left h]
    change (tensorScalarDescendantFactor • F) k = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hk]
  · simp only [ordered_mixedShellCoord, ite_eq_right h, hz, Pi.zero_apply]

/-- Composition of the two actual mixed rows preserves the tensor
spectator and gives the exact component formula for the priced column. -/
theorem rareReturn_ordered_physicalMixedDaughterDescendant_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (u : H.E)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hf : rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f) :
    let v := rareReturn_ordered_physicalOpeningShell S c cut D a u
    let y := rareReturn_ordered_physicalMixedDaughterShell S c cut D b v
    (S.wave 3 y =ᵐ[volume] symmetrize (fun k s => (∑ p : MixedSpin,
      ordered_mixedShellCoord c cut D a b p.1.1 p.1.2 p.2.1 p.2.2 f s) k)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro v y
  obtain ⟨hy,hy₀⟩ := rareReturn_ordered_physicalMixedDaughter_wave S c cut D b v
  have hv := (rareReturn_ordered_physicalOpeningShell_wave S c cut D a u).1
  rw [hf] at hv
  let P := physicalMixedReplacedPair_qmp
  have harg := Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving
  have hmap := (splitIncident_quasiPreserving spectator).comp
    (physicalPair_preserving.quasiMeasurePreserving.comp P)
  let G (p : MixedSpin) (s : Spins 3) :=
    ordered_mixedShellCoord c cut D a b p.1.1 p.1.2 p.2.1 p.2.2 f s
  have hSum := ae_all_iff.mpr (fun s : Spins 3 => Lp.coeFn_fun_finsetSum Finset.univ fun p => G p s)
  have hCoord := ae_all_iff.mpr (physicalMixedChildCoord_ae c cut D a b f)
  refine ⟨hy.trans (ae_symmetrize_congr ?_), hy₀⟩
  filter_upwards [P.ae_eq_comp hv, hmap.ae harg, hSum, hCoord] with k hk hI hs hc
  funext s
  change physicalMixedDaughterRow S c cut D b v k s = (∑ p, G p s) k
  rw [hs s]
  have hmatch (p : MixedSpin) : G p s k =
      if s 0 = tt p.2.1 p.2.2 ∧ s 1 = sc ∧ s 2 = tt p.1.1 p.1.2 then
        tensorScalarDescendantFactor * physicalMixedChildTerm c cut D a b f p k else 0 :=
    congrFun (hc p) s
  change physicalMixedDaughterRow S c cut D b v k s = ∑ p : MixedSpin, G p s k
  simp_rw [hmatch]
  rcases h₀ : s 0 with ⟨l,m⟩ | x <;> rcases h₁ : s 1 with ⟨q,r⟩ | y <;>
    rcases h₂ : s 2 with ⟨i,j⟩ | z
  all_goals try
    simp [physicalMixedDaughterRow, h₀, h₁, h₂, tt, sc]
  rw [Finset.sum_eq_single ((i,j),(l,m))]
  · have h := congrFun hk ![tt i j,sc]
    let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
    change S.wave 2 v ![k 2,k 0+k 1] ![tt i j,sc] =
      (rareReturn_gapMixedCoefficient c cut D a i j (k 2,k 0+k 1) *
        g (k 2+(k 0+k 1),())) / (Real.sqrt 2 : ℂ) at h
    change g (k 2+(k 0+k 1),()) = f (k 2+(k 0+k 1)) at hI
    simp only [tt, sc] at h
    rw [h,hI]
    simp [physicalMixedChildTerm, tensorScalarDescendantFactor]
    ring
  · rintro ⟨⟨i',j'⟩,⟨l',m'⟩⟩ _ hne
    have hneq : ¬(l = l' ∧ m = m') ∨ ¬(i = i' ∧ j = j') := by
      by_contra! h
      exact hne (by rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl⟩; rfl)
    rcases hneq with hn | hn <;> simp [hn]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

def rareReturn_ordered_physicalMixedDaughterPrefix (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (B : Finset ℕ) : Op H :=
  ∑ n ∈ B, rareReturn_ordered_physicalMixedDaughterShell S c cut D n

/-- The summed scalar-daughter row meets the published mixed-prefix wave
premise on the actual two-colour shell sequence. -/
theorem rareReturn_ordered_physicalMixedDaughterPrefix_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (A B : Finset ℕ) {u : H.E}
    (hu : rareReturn_orderedOccupation S 1 u = u)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hf : rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f) :
    let v := rareReturn_orderedRaise S 1 (rareReturn_ordered_physicalOpening S c cut D A) u
    let y := rareReturn_orderedRaise S 2 (rareReturn_ordered_physicalMixedDaughterPrefix S c cut D B) v
    (S.wave 3 y =ᵐ[volume] rareReturn_ordered_mixedPrefixWave c cut D A B f) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro v y
  let I := A ×ˢ B
  let G (ab : ℕ × ℕ) (p : MixedSpin) (s : Spins 3) :=
    ordered_mixedShellCoord c cut D ab.1 ab.2 p.1.1 p.1.2 p.2.1 p.2.2 f s
  let F (ab : ℕ × ℕ) : Sector 3 := fun k s => (∑ p, G ab p s) k
  have hRow := rareReturn_ordered_physicalThreePrefix_wave S c cut D A B
    (rareReturn_ordered_physicalMixedDaughterShell S c cut D)
    (fun ab => symmetrize (F ab)) hu
    (fun ab _ => rareReturn_ordered_physicalMixedDaughterDescendant_wave S c cut D ab.1 ab.2 u f hf)
  have hs : (∑ ab ∈ I, symmetrize (F ab)) = symmetrize (∑ ab ∈ I, F ab) := by
    funext k s
    simp only [symmetrize, Finset.sum_apply, Finset.sum_div]
    exact Finset.sum_comm
  refine ⟨hRow.1.trans ?_, hRow.2⟩
  change (∑ ab ∈ I, symmetrize (F ab)) =ᵐ[volume] _
  rw [hs]
  unfold rareReturn_ordered_mixedPrefixWave
  apply ae_symmetrize_congr
  have hAE := ae_all_iff.mpr (fun s : Spins 3 =>
    Lp.coeFn_fun_finsetSum I (fun ab => ∑ p, G ab p s))
  filter_upwards [hAE] with k hk
  funext s
  change (∑ ab ∈ I, F ab) k s = (∑ ap ∈ I ×ˢ Finset.univ, G ap.1 ap.2 s) k
  rw [Finset.sum_product I Finset.univ]
  simp only [Finset.sum_apply, F]
  exact (hk s).symm

end QG.Scalar.Fields
