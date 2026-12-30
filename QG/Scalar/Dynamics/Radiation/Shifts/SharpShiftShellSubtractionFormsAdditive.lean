import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionFormsPower
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveShell

/-! Transfer in the complementary sum for rows that leave the spectator
energy invariant. The total-energy compression stays on both ends. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Boson QG.Recognition

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields
open private impulseActiveObservable from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseLocalGraph
open private colour_active_add_exterior colour_activeEnergy_value_nonneg
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourActiveShell

set_option autoImplicit false

private theorem active_total_cut_commute {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    {V : Set Space3} (hV : MeasurableSet V) {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Commute ((impulseActiveEnergy S ħ hV).P s) ((S.fock ħ).energy.P t) :=
  shell_commute S _ _ hs (ht.preimage measurable_fst)

private theorem additive_wave_cut {H : Hilbert} (S : Sectors H) {ħ : ℝ}
    {V : Set Space3} (hV : MeasurableSet V) {D : ℝ}
    {s t z : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) (hz : MeasurableSet z)
    (hInclude : ∀ a ∈ s, ∀ b ∈ t, a+b ≤ D → a+b ∈ z) (v : H.E) :
    let E := (S.fock ħ).energy
    let X := impulseActiveEnergy S ħ hV
    let Y := impulseActiveEnergy S ħ hV.compl
    let w := Y.P t (X.P s (E.P (Iic D) v))
    E.P z w = w := by
  intro E X Y w
  let A := impulseActiveObservable ħ hV
  let B := impulseActiveObservable ħ hV.compl
  apply S.ext
  intro n
  have hE (F : Set ℝ) (hF : MeasurableSet F) (u : H.E) :
      ∀ᵐ k ∂volume, S.wave n (E.P F u) k =
        if (freeTotal ħ k).1 ∈ F then S.wave n u k else 0 :=
    (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' F)
      (hF.preimage measurable_fst) n u
  filter_upwards [hE z hz w, B.spectral_event S t ht n (X.P s (E.P (Iic D) v)),
    A.spectral_event S s hs n (E.P (Iic D) v), hE (Iic D) measurableSet_Iic v]
    with k hzK htK hsK hDK
  change S.wave n w k = (if B.value n k ∈ t then _ else _) at htK
  change S.wave n (X.P s (E.P (Iic D) v)) k =
    (if A.value n k ∈ s then _ else _) at hsK
  rw [hzK, htK, hsK, hDK]
  have hAdd : A.value n k + B.value n k = (freeTotal ħ k).1 :=
    colour_active_add_exterior ħ hV n k
  by_cases hb : B.value n k ∈ t
  · by_cases ha : A.value n k ∈ s
    · by_cases hd : (freeTotal ħ k).1 ≤ D
      · have hm : (freeTotal ħ k).1 ∈ z := by
          rw [← hAdd]
          exact hInclude _ ha _ hb (hAdd.symm ▸ hd)
        simp only [ite_eq_left ha, ite_eq_left hb, ite_eq_left hm]
      · simp [ha, hb, hd]
    · simp [ha, hb]
  · simp [hb]

private theorem active_fixed_of_total {H : Hilbert} (S : Sectors H) {ħ : ℝ}
    (hħ : 0 ≤ ħ) {V : Set Space3} (hV : MeasurableSet V) (D : ℝ) (v : H.E) :
    (impulseActiveEnergy S ħ hV).P (Icc 0 D) ((S.fock ħ).energy.P (Iic D) v) =
      (S.fock ħ).energy.P (Iic D) v := by
  let u := (S.fock ħ).energy.P (Iic D) v
  let A := impulseActiveObservable ħ hV
  apply S.ext
  intro n
  filter_upwards [A.spectral_event S (Icc 0 D) measurableSet_Icc n u,
    (ShellObservable.charge ħ).spectral_event S (Prod.fst ⁻¹' Iic D)
      (measurableSet_Iic.preimage measurable_fst) n v] with k ha hu
  change S.wave n ((A.spectral S).P (Icc 0 D) u) k = S.wave n u k
  change S.wave n u k =
    @ite _ ((freeTotal ħ k).1 ≤ D) (Classical.propDecidable _) (S.wave n v k) 0 at hu
  rw [ha, hu]
  by_cases hD : (freeTotal ħ k).1 ≤ D
  · have hA : A.value n k ∈ Icc 0 D :=
      ⟨colour_activeEnergy_value_nonneg hħ hV n k, by
        change A.value n k ≤ D
        have hAdd : A.value n k + (impulseActiveObservable ħ hV.compl).value n k =
          (freeTotal ħ k).1 := colour_active_add_exterior ħ hV n k
        linarith only [colour_activeEnergy_value_nonneg hħ hV.compl n k, hAdd, hD]⟩
    simp [hA, hD]
  · simp [hD]

section Transfer

variable {H : Hilbert} (S : Sectors H) {ħ : ℝ}
    (hħ : 0 ≤ ħ) {V : Set Space3} (hV : MeasurableSet V)

set_option maxHeartbeats 1000000 in
include hħ in
/-- If an energy-compressed row commutes with all spectral projections of
the unchanged complementary energy, then a total transfer width `u`
gives active transfer at width `2*u`. No bound on the exterior energy
other than the given total compression is needed. -/
theorem shell_subtraction_active_transfer (T : Op H) {D u : ℝ} (hu : 0 < u)
    (hQ : let Q := (S.fock ħ).energy.P (Iic D); Q * T * Q = T)
    (hSpec : ∀ {F : Set ℝ}, MeasurableSet F →
      Commute T ((impulseActiveEnergy S ħ hV.compl).P F))
    (hTotal : ∀ {s t : Set ℝ}, MeasurableSet s → MeasurableSet t →
      (∀ x ∈ s, ∀ y ∈ t, u ≤ |x-y|) →
      ((S.fock ħ).energy.P s).comp (T.comp ((S.fock ħ).energy.P t)) = 0)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hSeparate : ∀ x ∈ s, ∀ y ∈ t, 2*u ≤ |x-y|) :
    let X := impulseActiveEnergy S ħ hV
    (X.P s).comp (T.comp (X.P t)) = 0 := by
  intro X
  let E := (S.fock ħ).energy
  let Y := impulseActiveEnergy S ħ hV.compl
  let Q := E.P (Iic D)
  let η := u/4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (D/η)
  have hMW : D < η*M := by
    simpa only [mul_comm] using (div_lt_iff₀ hη).mp hM
  let J (j : ℕ) := wickVertexDyadic_energyBin η 0 D j
  have hJ (j : ℕ) : MeasurableSet (J j) := wickVertexDyadic_energyBin_measurable _ _ _ _
  let shifted (F : Set ℝ) (a : ℝ) := ⋃ z : F, Ioo (z.val+a-η) (z.val+a+2*η)
  have hshift (F : Set ℝ) (a : ℝ) : MeasurableSet (shifted F a) :=
    (isOpen_iUnion fun _ => isOpen_Ioo).measurableSet
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  simp only [zero_apply, inner_zero_right]
  change ⟪x, X.P s (T (X.P t y))⟫_ℂ = 0
  rw [← (X.P s).adjoint_inner_left, (X.symm _ hs).adjoint_eq]
  let x' := X.P s (Q x)
  let y' := X.P t (Q y)
  have hQTy : Q (T (Q (X.P t y))) = T (X.P t y) :=
    DFunLike.congr_fun hQ (X.P t y)
  have hPair : ⟪X.P s x,T (X.P t y)⟫_ℂ = ⟪x',T y'⟫_ℂ := by
    rw [← hQTy, ← Q.adjoint_inner_left, (E.symm _ measurableSet_Iic).adjoint_eq]
    change ⟪Q (X.P s x), T (Q (X.P t y))⟫_ℂ = _
    have hx : Q (X.P s x) = x' :=
      DFunLike.congr_fun (active_total_cut_commute S ħ hV hs measurableSet_Iic).eq.symm x
    have hy : Q (X.P t y) = y' :=
      DFunLike.congr_fun (active_total_cut_commute S ħ hV ht measurableSet_Iic).eq.symm y
    rw [hx, hy]
  have hyFix : Y.P (Icc 0 D) y' = y' := by
    rw [show Y.P (Icc 0 D) (X.P t (Q y)) = X.P t (Y.P (Icc 0 D) (Q y)) from
      DFunLike.congr_fun (shell_commute S (impulseActiveObservable ħ hV.compl)
        (impulseActiveObservable ħ hV) measurableSet_Icc ht).eq (Q y)]
    exact congrArg (X.P t) (active_fixed_of_total S hħ hV.compl D y)
  have hySum : (∑ j ∈ Finset.range M, Y.P (J j) y') = y' :=
    (wickVertexDyadic_energyBin_resolution Y hη le_rfl hMW y').1.trans hyFix
  rw [hPair, ← hySum, map_sum, inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  let a := η*(j : ℝ)
  let A := shifted s a
  let B := shifted t a
  have hA : MeasurableSet A := hshift s a
  have hB : MeasurableSet B := hshift t a
  have hBin (k : ℝ) (hk : k ∈ J j) : a ≤ k ∧ k < a+η := by
    refine ⟨hk.2.1, hk.2.2.trans_le ?_⟩
    dsimp [a]
    linarith
  have hSub (F : Set ℝ) (z : ℝ) (hz : z ∈ F) (k : ℝ) (hk : k ∈ J j) :
      z+k ∈ shifted F a := by
    obtain ⟨hlo, hhi⟩ := hBin k hk
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, by constructor <;> dsimp <;> linarith⟩
  have hxA := additive_wave_cut S (ħ := ħ) hV (D := D) hs (hJ j) hA (fun z hz k hk _ => hSub s z hz k hk) x
  have hyB := additive_wave_cut S (ħ := ħ) hV (D := D) ht (hJ j) hB (fun z hz k hk _ => hSub t z hz k hk) y
  have hAB (p : ℝ) (hp : p ∈ A) (q : ℝ) (hq : q ∈ B) : u ≤ |p-q| := by
    obtain ⟨z, hz⟩ := mem_iUnion.mp hp
    obtain ⟨k, hk⟩ := mem_iUnion.mp hq
    have h0 := hSeparate _ z.property _ k.property
    have hp : z.val+a-η < p ∧ p < z.val+a+2*η := hz
    have hq : k.val+a-η < q ∧ q < k.val+a+2*η := hk
    rcases le_total z.val k.val with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h0
      exact (show u ≤ -(p-q) by dsimp [η] at hp hq; linarith).trans (neg_le_abs _)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h0
      exact (show u ≤ p-q by dsimp [η] at hp hq; linarith).trans (le_abs_self _)
  have hComm : T (Y.P (J j) (Y.P (J j) y')) = Y.P (J j) (T (Y.P (J j) y')) :=
    DFunLike.congr_fun (hSpec (hJ j)).eq _
  have hId : Y.P (J j) (Y.P (J j) y') = Y.P (J j) y' := by
    have h := Y.inter (J j) (J j) (hJ j) (hJ j)
    rw [inter_self] at h
    exact DFunLike.congr_fun h.symm y'
  rw [hId] at hComm
  rw [hComm, ← (Y.P (J j)).adjoint_inner_left, (Y.symm _ (hJ j)).adjoint_eq]
  change E.P A (Y.P (J j) x') = Y.P (J j) x' at hxA
  change E.P B (Y.P (J j) y') = Y.P (J j) y' at hyB
  have hZero : E.P A (T (E.P B (Y.P (J j) y'))) = 0 :=
    DFunLike.congr_fun (hTotal hA hB hAB) _
  calc
    _ = ⟪E.P A (Y.P (J j) x'), T (E.P B (Y.P (J j) y'))⟫_ℂ := by rw [hxA, hyB]
    _ = 0 := by
      have h := (E.P A).adjoint_inner_left (T (E.P B (Y.P (J j) y'))) (Y.P (J j) x')
      rwa [(E.symm _ hA).adjoint_eq, hZero, inner_zero_right] at h

end Transfer
end QG.Scalar.Dynamics.Radiation
