import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar

/-! The tensor-to-two-tensor ordered Wick row with an undisturbed scalar spectator. -/

noncomputable section

open MeasureTheory
namespace QG.Scalar.Fields
open ScalarModel Boson Recognition
open private SplitPlane splitIncident_quasiPreserving
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private splitToTriple tripleSplit_preserving pairSpinLp pairSpinLp_ae ae_symmetrize_congr
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation
open private tensorScreen_finset_sum from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen
open private spectator unitIncident_fst_preserving tensorScalarDescendantFactor
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
open private tensorDescendantRow tensorDescendantWave
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorDescendant
open private physicalPair_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalCoordinates
open private physicalTensorPair_qmp from QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedPhysicalTensorScalar

variable {H : Hilbert}

private def physicalTensorTensorBlock (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (i j : Axis) (x y : Component) :=
  let h := rareReturn_tensorTensorScreened_bound c
  rareReturn_gapVertexBlock (volume : Measure Space3) cut D n
    (rareReturn_tensorTensorScreened c i j x y)
    (rareReturn_tensorTensorScreened_measurable c i j x y) h.choose h.choose_spec.1
    (h.choose_spec.2 cut D n i j x y)

private def physicalTensorTensorFamily (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (s : Spins 3) : H.E →L[ℂ] SpinWave 3 :=
  if s 2 = sc then
    (2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis,
      splitToTriple.toContinuousLinearMap.comp
        ((physicalTensorTensorBlock c cut D n i j (s 0) (s 1)).comp (pairSpinLp S i j))
  else 0

def rareReturn_ordered_physicalTensorTensorShell (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) : Op H :=
  rareReturn_ordered_physicalLift S (physicalTensorTensorFamily S c cut D n)

private def physicalTensorTensorTerm (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (k : Shell 3) (i j : Axis) (x y : Component) (g : ℂ) : ℂ :=
  rareReturn_gapVertexCoefficient cut D n (rareReturn_tensorTensorScreened c i j x y)
    (k 0,k 1) * g

private def physicalTensorTensorRow (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3) : ℂ :=
  if s 2 = sc then
    (2 * Real.sqrt 3 : ℂ) * ∑ i : Axis, ∑ j : Axis,
      physicalTensorTensorTerm c cut D n k i j (s 0) (s 1)
        (S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc])
  else 0

private theorem physicalTensorTensorFamily_ae (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) :
    (fun k s => physicalTensorTensorFamily S c cut D n s v k) =ᵐ[volume]
      physicalTensorTensorRow S c cut D n v := by
  refine (ae_all_iff.mpr fun s : Spins 3 => ?_).mono fun _ hk => funext hk
  by_cases hs : s 2 = sc
  · let B (i j : Axis) := physicalTensorTensorBlock c cut D n i j (s 0) (s 1)
    let g (i j : Axis) := pairSpinLp S i j v
    let F (i j : Axis) := splitToTriple (B i j (g i j))
    have hF (i j : Axis) : F i j =ᵐ[volume] fun k =>
        physicalTensorTensorTerm c cut D n k i j (s 0) (s 1)
          (S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc]) := by
      let h := rareReturn_tensorTensorScreened_bound c
      have hB := rareReturn_gapVertexBlock_ae (volume : Measure Space3) cut D n
        (rareReturn_tensorTensorScreened c i j (s 0) (s 1))
        (rareReturn_tensorTensorScreened_measurable c i j (s 0) (s 1))
        h.choose h.choose_spec.1 (h.choose_spec.2 cut D n i j (s 0) (s 1)) (g i j)
      let M := tripleSplit_preserving.quasiMeasurePreserving
      have hG := (splitIncident_quasiPreserving (volume : Measure Space3)).comp M
      filter_upwards [Lp.coeFn_compMeasurePreserving (B i j (g i j)) tripleSplit_preserving,
        M.ae_eq_comp hB, hG.ae_eq_comp (pairSpinLp_ae S i j v)] with k hk hb hg
      change F i j k = B i j (g i j) _ at hk
      change B i j (g i j) _ = _ at hb
      rw [hk, hb]
      change g i j (k 0+k 1,k 2) = S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc] at hg
      change rareReturn_gapVertexCoefficient cut D n
        (rareReturn_tensorTensorScreened c i j (s 0) (s 1)) (k 0,k 1) *
          g i j (k 0+k 1,k 2) = _
      rw [hg]
      rfl
    have hMap : physicalTensorTensorFamily S c cut D n s v =
        (2 * Real.sqrt 3 : ℂ) • ∑ i : Axis, ∑ j : Axis, F i j := by
      simp only [physicalTensorTensorFamily, ite_eq_left hs, smul_apply, sum_apply,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, F, B, g]
    change (fun k => physicalTensorTensorFamily S c cut D n s v k) =ᵐ[volume]
      fun k => physicalTensorTensorRow S c cut D n v k s
    rw [hMap]
    filter_upwards [Lp.coeFn_smul (2 * Real.sqrt 3 : ℂ) (∑ i : Axis, ∑ j : Axis, F i j),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : Axis => ∑ j : Axis, F i j),
      ae_all_iff.mpr (fun i => Lp.coeFn_fun_finsetSum Finset.univ (F i)),
      ae_all_iff.mpr (fun i => ae_all_iff.mpr (hF i))] with k h₀ h₁ h₂ h₃
    simp only [physicalTensorTensorRow, ite_eq_left hs, h₀, Pi.smul_apply, smul_eq_mul,
      h₁, h₂, h₃]
  · change (fun k => physicalTensorTensorFamily S c cut D n s v k) =ᵐ[volume]
      fun k => physicalTensorTensorRow S c cut D n v k s
    simp only [physicalTensorTensorFamily, physicalTensorTensorRow, ite_eq_right hs, zero_apply]
    exact Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 3))

private theorem physicalTensorTensorRow_screen (S : Sectors H) (c : Constants) (cut : ShearCut)
    (D : RareGapCut) (n : ℕ) (v : H.E) (k : Shell 3) (s : Spins 3) (d : Fin 3) :
    Screen (k d) (fun x => physicalTensorTensorRow S c cut D n v k (Function.update s d x)) := by
  let g (i j : Axis) := S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc]
  let R (i j : Axis) (x y : Component) := physicalTensorTensorTerm c cut D n k i j x y (g i j)
  let z : SplitPlane := (k 0,k 1)
  let m (i j : Axis) : ℂ := (rareReturn_gapShell cut D n z / rareSplitGap z : ℝ) * g i j
  have hleft (i j : Axis) (y : Component) : Screen (k 0) (fun x => R i j x y) := by
    convert screen_smul (m i j) (rareReturn_tensorTensorScreened_left c i j y z) using 1
    funext x
    simp only [R, physicalTensorTensorTerm, rareReturn_gapVertexCoefficient, m, z,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hright (i j : Axis) (x : Component) : Screen (k 1) (fun y => R i j x y) := by
    convert screen_smul (m i j) (rareReturn_tensorTensorScreened_right c i j x z) using 1
    funext y
    simp only [R, physicalTensorTensorTerm, rareReturn_gapVertexCoefficient, m, z,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases d
  · change Screen (k 0) (fun x => physicalTensorTensorRow S c cut D n v k (Function.update s 0 x))
    by_cases hs : s 2 = sc
    · have h := screen_smul (2 * Real.sqrt 3 : ℂ)
        (tensorScreen_finset_sum (k 0) Finset.univ
          (fun i : Axis => ∑ j : Axis, fun x => R i j x (s 1))
          fun i _ => tensorScreen_finset_sum _ Finset.univ _ fun j _ => hleft i j (s 1))
      convert h using 1
      funext x
      simp only [physicalTensorTensorRow, R, g, Function.update_self,
        Function.update_of_ne h01.symm, Function.update_of_ne h02.symm, hs, ite_true,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    · simpa only [physicalTensorTensorRow, Function.update_of_ne h02.symm, hs, ite_false]
        using (show Screen (k 0) (fun _ : Component => 0) from screen_zero (k 0))
  · change Screen (k 1) (fun x => physicalTensorTensorRow S c cut D n v k (Function.update s 1 x))
    by_cases hs : s 2 = sc
    · have h := screen_smul (2 * Real.sqrt 3 : ℂ)
        (tensorScreen_finset_sum (k 1) Finset.univ
          (fun i : Axis => ∑ j : Axis, fun y => R i j (s 0) y)
          fun i _ => tensorScreen_finset_sum _ Finset.univ _ fun j _ => hright i j (s 0))
      convert h using 1
      funext y
      simp only [physicalTensorTensorRow, R, g, Function.update_self,
        Function.update_of_ne h01, Function.update_of_ne h12.symm, hs, ite_true,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    · simpa only [physicalTensorTensorRow, Function.update_of_ne h12.symm, hs, ite_false]
        using (show Screen (k 1) (fun _ : Component => 0) from screen_zero (k 1))
  · change Screen (k 2) (fun x => physicalTensorTensorRow S c cut D n v k (Function.update s 2 x))
    simp [Screen, physicalTensorTensorRow, tt, sc]

/-- The physical two-tensor output uses the symmetric projection of the
ordered screened row. The scalar leg is carried through at its old momentum. -/
theorem rareReturn_ordered_physicalTensorTensor_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (n : ℕ) (v : H.E) :
    let y := rareReturn_ordered_physicalTensorTensorShell S c cut D n v
    (S.wave 3 y =ᵐ[volume] symmetrize (physicalTensorTensorRow S c cut D n v)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro y
  let F := physicalTensorTensorFamily S c cut D n
  have hF := physicalTensorTensorFamily_ae S c cut D n v
  have ho : Ordered (fun k s => F s v k) := by
    refine ⟨fun _ => Lp.memLp _, hF.mono fun k hk s d => ?_⟩
    rw [hk]
    exact physicalTensorTensorRow_screen S c cut D n v k s d
  obtain ⟨hw,h₀⟩ := rareReturn_ordered_physicalLift_wave S F v ho
  have hSym := @ae_symmetrize_congr 3 _ _ hF
  simpa only [y, rareReturn_ordered_physicalTensorTensorShell, F] using
    (And.intro (hw.trans hSym) h₀)

/-- The ordered tensor-to-tensor row on an opened pair gives the
two-tensor addend of the exact three-particle prefix. -/
theorem rareReturn_ordered_physicalTensorTensorDescendant_wave (S : Sectors H) (c : Constants)
    (cut : ShearCut) (D : RareGapCut) (a b : ℕ) (u : H.E)
    (f : Lp ℂ 2 (volume : Measure Space3))
    (hf : rareReturn_ordered_physicalSingleCoord S u =
      Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f) :
    let v := rareReturn_ordered_physicalOpeningShell S c cut D a u
    let y := rareReturn_ordered_physicalTensorTensorShell S c cut D b v
    (S.wave 3 y =ᵐ[volume] symmetrize (tensorDescendantWave c cut D a b f)) ∧
    ∀ m, m ≠ 3 → S.wave m y =ᵐ[volume] 0 := by
  intro v y
  obtain ⟨hy,hy₀⟩ := rareReturn_ordered_physicalTensorTensor_wave S c cut D b v
  have hv := (rareReturn_ordered_physicalOpeningShell_wave S c cut D a u).1
  rw [hf] at hv
  let P := physicalTensorPair_qmp
  have harg := Lp.coeFn_compMeasurePreserving f unitIncident_fst_preserving
  have hmap := (splitIncident_quasiPreserving spectator).comp
    (physicalPair_preserving.quasiMeasurePreserving.comp P)
  refine ⟨hy.trans (ae_symmetrize_congr ?_), hy₀⟩
  filter_upwards [P.ae_eq_comp hv, hmap.ae harg] with k hk hI
  funext s
  by_cases hs : s 2 = sc
  · simp only [physicalTensorTensorRow, tensorDescendantWave, ite_eq_left hs,
      physicalTensorTensorTerm, tensorDescendantRow, tensorScalarDescendantFactor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have h := congrFun hk ![tt i j,sc]
    let g := Lp.compMeasurePreservingₗᵢ ℂ _ unitIncident_fst_preserving f
    change S.wave 2 v ![k 0+k 1,k 2] ![tt i j,sc] =
      (rareReturn_gapMixedCoefficient c cut D a i j (k 0+k 1,k 2) *
        g (k 0+k 1+k 2,())) / (Real.sqrt 2 : ℂ) at h
    change g (k 0+k 1+k 2,()) = f (k 0+k 1+k 2) at hI
    rw [h, hI]
    ring
  · simp only [physicalTensorTensorRow, tensorDescendantWave, ite_eq_right hs]

end QG.Scalar.Fields
