import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftColourAdditive
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContactFloor
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWeightedOverlap

/-! The annular input occupation truncates the finite middle ladder. -/

noncomputable section

open Set MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Oscillator QG.Scalar.Fields

open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private countSpatial from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountSpatial
open private countMiddleTranslate from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysicalContact
open private countSpatial_band_event from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContactFloor
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem broad_middle_cap {H : Hilbert} (S : Sectors H)
    {ann : Set Space3} (ha : MeasurableSet ann) {d : ℕ} (T : Columns H (Occupation d))
    (hT : ∀ (a : Occupation d) w, ((relativeEntry_countBandNumber ann ha).spectral S).P
      (Ici (Oscillator.level a : ℝ)) (T.V a w) = T.V a w)
    (cap q : ℕ) (j : Fin d) (F : ℕ → ℝ) {r : ℝ} (hr : r ≤ (q : ℝ)) (v : H.E)
    (hv : ((relativeEntry_countBandNumber ann ha).spectral S).P (Iic r) v = v) :
    relativeEntry_countMiddle T cap j F v = relativeEntry_countMiddle T (min cap q) j F v := by
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  let P := N.P (Iic r)
  have hSelf : P.adjoint = P := (N.symm _ measurableSet_Iic).adjoint_eq
  have hZero (a : Occupation d) (hq : q < Oscillator.level a) :
      (countMiddleEmbedding T a).adjoint v = 0 := by
    have hDisjoint : Disjoint (Iic r) (Ici (Oscillator.level a : ℝ)) :=
      Iic_disjoint_Ici.mpr (not_le.mpr (hr.trans_lt (by exact_mod_cast hq)))
    have hProj (w : T.rem.E) : P (T.V a w) = 0 := by
      calc
        P (T.V a w) = (N.P (Iic r) * N.P (Ici (Oscillator.level a : ℝ))) (T.V a w) := by
          rw [mul_apply_eq_comp, hT]
        _ = 0 := by
          rw [← N.inter _ _ measurableSet_Iic measurableSet_Ici,
            disjoint_iff_inter_eq_empty.mp hDisjoint]
          exact (lawZero N MeasurableSet.empty (T.V a w)).mp measure_empty
    apply ext_inner_left ℂ
    intro w
    rw [← hv, ContinuousLinearMap.adjoint_inner_right, inner_zero_right,
      ← ContinuousLinearMap.adjoint_inner_left, hSelf]
    change ⟪P (T.V a w), v⟫_ℂ = 0
    rw [hProj, inner_zero_left]
  simp only [relativeEntry_countMiddle, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]
  symm
  apply Finset.sum_subset
  · intro a hma
    exact (mem_countMiddleOccupations cap a).mpr
      (((mem_countMiddleOccupations (min cap q) a).mp hma).trans (min_le_left ..))
  · intro a hca hma
    have hq : q < Oscillator.level a := lt_of_not_ge fun h =>
      hma ((mem_countMiddleOccupations (min cap q) a).mpr
        (le_min ((mem_countMiddleOccupations cap a).mp hca) h))
    rw [hZero a hq, map_zero, smul_zero]

private theorem broad_cube_cap {N : ℕ} (C : WickVertexCubeFamily N)
    (l : Fin 3 → WickVertexCubeLabel N) {H : Hilbert} (S : Sectors H)
    {hbar : ℝ} (hh : hbar ≠ 0) (m cap q : ℕ) (F : ℕ → ℝ) {ann : Set Space3}
    (ha : MeasurableSet ann)
    (hCube : ∀ j, wickVertexHalfOpenCube ((2 : ℝ)^(l j).ring * (1 / (N : ℝ))) (l j).cell.val ⊆ ann)
    (u v : H.E) (hv : ((relativeEntry_countBandNumber ann ha).spectral S).P (Iic (q : ℝ)) v = v) :
    wickVertexCubeTranslatedForm C l S hbar m cap F u v =
      wickVertexCubeTranslatedForm C l S hbar m (min cap q) F u v := by
  let N := (relativeEntry_countBandNumber ann ha).spectral S
  let P := N.P (Iic ((q : ℝ) - 1))
  let L (b : Space3) := relativeEntry_countAnnihilation S m
    (relativeEntry_countProbe_memLp (C.amplitude (l 2)) b)
  let e := wickVertexCubeModes C l
  have hMode (j : Fin 3) : ∀ᵐ k ∂volume, k ∉ ann → C.mode (l j) k = 0 :=
    ae_of_all _ fun k hk => wickVertexCubeMode_zero_off C (l j) (fun h => hk (hCube j h))
  have heAnn (a : Fin (wickVertexCubeDimension l)) : ∀ᵐ k ∂volume, k ∉ ann → e a k = 0 := by
    obtain ⟨j, rfl⟩ := wickVertexCubeSlot_surjective l a
    simpa only [e, wickVertexCubeModes_slot] using hMode j
  have hEvent : (fun s : ℝ => 1 + s) ⁻¹' Iic (q : ℝ) = Iic ((q : ℝ) - 1) := by
    ext s
    simp only [mem_preimage, mem_Iic, le_sub_iff_add_le, add_comm 1 s]
  have hShift (b : Space3) : P (L b v) = L b v := by
    have h := relativeEntry_countAnnihilation_band_event S ha m
      (relativeEntry_countProbe_memLp (C.amplitude (l 2)) b)
      (relativeEntry_countProbe_band_support (hMode 2) b) (measurableSet_Iic (a := (q : ℝ)))
    rw [hEvent] at h
    have hb := DFunLike.congr_fun h v
    change L b (N.P (Iic (q : ℝ)) v) = P (L b v) at hb
    rw [hv] at hb
    exact hb.symm
  unfold wickVertexCubeTranslatedForm
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun b => by
    have hSpace : P (countSpatial S hbar (-b) (L b v)) = countSpatial S hbar (-b) (L b v) :=
      (countSpatial_band_event S hh ha measurableSet_Iic (-b) (L b v)).trans
        (congrArg (countSpatial S hbar (-b)) (hShift b))
    have hMiddle := broad_middle_cap S ha (wickVertexCubeColumns C l S)
      (relativeEntry_wickOccupation_band_support S e (fun _ => C.amplitude _)
        (wickVertexCubeModes_pair C l) ha heAnn)
      cap q (wickVertexCubeSlot l 1) F (sub_le_self _ zero_le_one) _ hSpace
    unfold countMiddleTranslate
    simp only [ContinuousLinearMap.comp_apply, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hMiddle]

theorem broad_windowForm_cap {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) {s ℓ : ℝ} (hs : 0 < s) (hℓ : 1 ≤ ℓ)
    (I : Finset (WickVertexShellCell N))
    (hI : ∀ t ∈ I, ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell s ℓ)
    {H : Hilbert} (S : Sectors H) (cap : ℕ) (F : ℕ → ℝ) (D : ℝ) (u v : H.E) (q : ℕ) :
    let N := (relativeEntry_countBandNumber (wickVertexDyadic_annulus s ℓ)
      (wickVertexDyadic_annulus_measurable s ℓ)).spectral S
    N.P (Iic (q : ℝ)) v = v →
      wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v =
        wickVertexDyadic_windowForm C c R ρ s ℓ I S (min cap q) F D u v := by
  intro N₀ hv
  let ann := wickVertexDyadic_annulus s ℓ
  let ha := wickVertexDyadic_annulus_measurable s ℓ
  let B := relativeEntry_countBandNumber ann ha
  let P := N₀.P (Iic (q : ℝ))
  let Q := (S.fock c.hbar).energy.P (Iic D)
  let τ := WickVertexShellIndex I
  let d (t : τ) (j : Fin 3) := (t.1 j).val.1
  let i (t : τ) (j : Fin 3) := (t.1 j).val.2
  let l (t : τ) := wickVertexCubeCoefficientLabels (d t) (i t) t.2.1
  have hQP : Q (P v) = P (Q v) :=
    DFunLike.congr_fun (wickVertexDyadic_observable_event_comp S (ShellObservable.charge c.hbar)
      B (measurable_fst measurableSet_Iic) measurableSet_Iic) v
  have hFixed : P (Q v) = Q v := hQP.symm.trans (congrArg Q hv)
  unfold wickVertexDyadic_windowForm
  refine Finset.sum_congr rfl fun t _ => tsum_congr fun n => tsum_congr fun m => ?_
  have hCube (j : Fin 3) : wickVertexHalfOpenCube ((2 : ℝ)^(l t n j).ring * (1 / (N : ℝ)))
      (l t n j).cell.val ⊆ ann := by
    obtain ⟨k, hk, hk'⟩ := hI (t.1 j).val (t.1 j).property
    exact wickVertexPlateauPhysical_enlargedBand C.positive (zero_lt_one.trans_le hℓ)
      hs (d t j) (i t j) hk hk'
  unfold wickVertexDyadic_shellContact
  exact congrArg (_ * ·) (broad_cube_cap C (l t n) S c.quantum.ne' m cap q F ha hCube (Q u) (Q v) hFixed)

end QG.Scalar.Dynamics.Radiation
