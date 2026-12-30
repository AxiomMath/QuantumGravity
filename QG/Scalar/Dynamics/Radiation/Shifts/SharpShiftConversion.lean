import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionStep

/-! The outside-energy price for the installed final species conversion. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped Classical Topology

namespace QG.Scalar.Dynamics.Radiation

open QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral Scattering
open QG.Scalar.Integration.RegisteredSpeciesBlocks QG.Scalar.Integration.RegisteredSpeciesCompression QG.Scalar.Integration.RegisteredSpeciesConversion
open QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open BoundedInteraction.Group (exponentialGroup exponentialGroup_apply)
open private Installed.readback from QG.Scalar.Integration.Splitting.RegisteredSpeciesEnds
open private conversionBoundaryCells conversionBoundaryCells_laws conversion_patch_estimate
  conversion_patch_inverse conversion_commute_inverse conversion_spectral_commute
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionPatch
open private conversion_cut_comp conversion_cut_enlarge conversion_cut_complement from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftConversionStep
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

private theorem conversion_exp_symm {H : Hilbert} (K : Op H) (hK : IsSelfAdjoint K) (t : ℝ) :
    ((exponentialGroup K hK).U t).symm = (exponentialGroup K hK).U (-t) := by
  apply LinearIsometryEquiv.ext
  intro v
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    ((exponentialGroup K hK).neg_apply t (((exponentialGroup K hK).U t).symm v)).symm

private theorem conversion_cell_empty {H : Hilbert} (E : Spectrum H) {A : Set ℝ}
    (hA : MeasurableSet A) {f : ℝ} (h : ¬ (A ∩ Iic f).Nonempty) (v : H.E)
    (h₁ : E.P A v = v) (h₂ : E.P (Iic f) v = v) : v = 0 := by
  have he : E.P (A ∩ Iic f) v = v := by
    rw [E.inter _ _ hA measurableSet_Iic, mul_apply_eq_comp, h₂, h₁]
  rw [Set.not_nonempty_iff_eq_empty.mp h] at he
  exact he.symm.trans ((lawZero E MeasurableSet.empty v).mp measure_empty)

variable {D : PairDyads} {c : Constants} {s : Schedule} {stage : ℕ → ℕ} {a : ℝ}
    {ha : 0 < a} {L : ℕ → Op completedHilbert} {B : ℝ} {first : ℕ}
    {V : Unitary completedHilbert completedHilbert}

/-- The norm and transfer suppliers are required on the actual compressed
generators. At a given input scale only slabs and windows meeting the
expanded total-energy ceiling are charged. -/
theorem sharp_conversion_installed_outside
    (h : Installed D c s stage ha L B first V) (hB : 0 < B)
    (hL : ∀ j, IsSelfAdjoint (L j)) (X : Spectrum completedHilbert)
    (hX : ∀ I J, MeasurableSet I → MeasurableSet J →
      Function.Commute ((base c).F.energy.P I) (X.P J))
    {b C₀ M : ℝ} (hb : 0 ≤ b) (hC₀ : 0 ≤ C₀) (hM : 0 < M)
    (hTransfer : ∀ j,
      SharpConversionTransfer X b (Kslab D c s stage ha L B first j) ∧
      SharpConversionTransfer X b (Kfull D c s stage ha L B first j) ∧
      SharpConversionTransfer X b (Kdiag D c s stage ha L B first j))
    (hNorm : ∀ᶠ d : ℝ in atTop, ∀ j,
      ((rareReturn_outerDyadicSlab B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kslab D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ)) ∧
      ((rareReturn_outerDyadicBoundaryWindow B j ∩ Iic (2 * (M*d))).Nonempty →
        ‖Kfull D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ) ∧
        ‖Kdiag D c s stage ha L B first j‖ ≤ C₀ * d ^ (1 / 16 : ℝ)))
    {α β : ℝ} (hα : 1 / 3 < α) (hαβ : α < β) (m : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ v, (base c).F.energy.P (Iic (M*d)) v = v →
      X.P (Iic (d^α)) v = v →
      ‖V v - X.P (Iic (d^β)) (V v)‖ ≤ (1 / d^m) * ‖v‖ ∧
      ‖V.symm v - X.P (Iic (d^β)) (V.symm v)‖ ≤ (1 / d^m) * ‖v‖ := by
  let E : Spectrum completedHilbert := (base c).F.energy
  let t := -1 / c.hbar
  let KI := Kslab D c s stage ha L B first
  let KF := Kfull D c s stage ha L B first
  let KD := Kdiag D c s stage ha L B first
  let AI j := (exponentialGroup _ (slab_laws D c s stage ha L B first hL hB j).1).U t
  let AF j := (exponentialGroup _ (full_laws D c s stage ha L B first hL hB j).1).U t
  let AD j := (exponentialGroup _ (diag_laws D c s stage ha L B first hL hB j).1).U (-t)
  let W : ℕ → Unitary completedHilbert completedHilbert
    | 0 => LinearIsometryEquiv.refl ℂ completedHilbert.E
    | j+1 => (AF j).trans (AD j)
  obtain ⟨U, C, rfl, hU, hOff, hOn, hRedU, hRedC⟩ := Installed.readback h hB hL
  have hW : ∀ j v, C (E.P (conversionBoundaryCells B j) v) =
      W j (E.P (conversionBoundaryCells B j) v) := by
    rintro (_ | j)
    · exact hOff
    · exact hOn j
  have hWRed (j : ℕ) : Function.Commute (E.P (conversionBoundaryCells B j)) (W j) := by
    cases j with
    | zero => exact fun _ => rfl
    | succ j => exact hRedC j
  obtain ⟨hIM, hIA, hIC, hIR⟩ := rareReturn_outerDyadicSlab_laws hB
  obtain ⟨hJM, hJA, hJC⟩ := conversionBoundaryCells_laws hB
  have hJR := (rareReturn_outerDyadicBoundaryWindow_laws hB).2.2.2
  have hLarge : ∀ᶠ d : ℝ in atTop, B ≤ M*d := by
    filter_upwards [eventually_ge_atTop (B/M)] with d hd
    exact (div_le_iff₀ hM).mp hd |>.trans_eq (mul_comm d M)
  let C₁ := |t| * C₀
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  filter_upwards [hNorm, hLarge, sharp_conversion_large_cut hα hαβ hC₁ hb m] with d hn hdB hd
  obtain ⟨hd, hceil, he⟩ := hd
  let n := ⌊d ^ (1 / 3 : ℝ)⌋₊
  let δ : ℝ := b * n
  let ε : ℝ := (1 / d^m) / 3
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hStep (K : Op completedHilbert) (self : IsSelfAdjoint K) {τ : ℝ} (ht : |τ| = |t|)
      (hK : SharpConversionTransfer X b K) (hN : ‖K‖ ≤ C₀ * d ^ (1 / 16 : ℝ))
      (z : ℝ) (v : completedHilbert.E) (hv : X.P (Iic z) v = v) :
      ‖X.P (Ioi (z+δ)) ((exponentialGroup K self).U τ v)‖ ≤ ε * ‖v‖ := by
    rw [exponentialGroup_apply]
    have hTN : ‖τ • (Complex.I • K)‖ ≤ C₁ * d ^ (1 / 16 : ℝ) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, ht, Complex.norm_I, one_mul]
      exact (mul_le_mul_of_nonneg_left hN (abs_nonneg _)).trans_eq (by unfold C₁; ring)
    have hT : SharpConversionTransfer X b (τ • (Complex.I • K)) :=
      (hK.smul Complex.I).smul (τ : ℂ)
    exact (sharp_conversion_step hb hT n hv).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans he) (norm_nonneg _))
  have hUShell (sign : Bool) {f z : ℝ} (hf : M*d ≤ f) (hf' : f ≤ 2*(M*d))
      (v : completedHilbert.E) (hv : E.P (Iic f) v = v) (hx : X.P (Iic z) v = v) :
      let Q := if sign then U else U.symm
      E.P (Iic (2*f)) (Q v) = Q v ∧ ‖X.P (Ioi (z+δ)) (Q v)‖ ≤ ε * ‖v‖ := by
    intro Q
    let A (j : ℕ) := if sign then AI j else (AI j).symm
    have haOn : ∀ j v, Q (E.P (rareReturn_outerDyadicSlab B j) v) =
        A j (E.P (rareReturn_outerDyadicSlab B j) v) := by
      cases sign
      · exact conversion_patch_inverse hU hRedU
      · exact hU
    have haRed (j : ℕ) : Function.Commute (E.P (rareReturn_outerDyadicSlab B j)) (A j) := by
      cases sign
      · exact conversion_commute_inverse _ _ (hRedU j)
      · exact hRedU j
    refine conversion_patch_estimate E X _ hIM hIA hIC Q A haOn haRed hX hε v hv hx ?_
    intro j w hIw hFw hXw
    by_cases hHit : (rareReturn_outerDyadicSlab B j ∩ Iic f).Nonempty
    · have hSub : rareReturn_outerDyadicSlab B j ⊆ Iic (2*f) := by
        by_cases hj : j = 0
        · subst j
          intro r hr
          change r < B at hr
          exact hr.le.trans (by linarith)
        · exact hIR j hj hHit
      have hOut : E.P (rareReturn_outerDyadicSlab B j) (A j w) = A j w :=
        (haRed j w).trans (congrArg (A j) hIw)
      have hHit' := hHit.mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hf'))
      have hPrice := (hn j).1 hHit'
      refine ⟨?_, ?_⟩
      · have hh := outer_projection_of_subset E (hIM j) measurableSet_Iic hSub (A j w)
        rwa [hOut] at hh
      · cases sign
        · change ‖X.P (Ioi (z+δ)) ((AI j).symm w)‖ ≤ _
          rw [show (AI j).symm = (exponentialGroup _ (slab_laws D c s stage ha L B first hL hB j).1).U (-t)
            from conversion_exp_symm ..]
          exact hStep (KI j) _ (abs_neg _) (hTransfer j).1 hPrice z w hXw
        · exact hStep (KI j) _ rfl (hTransfer j).1 hPrice z w hXw
    · rw [conversion_cell_empty E (hIM j) hHit w hIw hFw]
      simp only [map_zero, norm_zero, mul_zero, le_rfl, and_self]
  have hCShell (sign : Bool) {f z : ℝ} (hf : M*d ≤ f) (hf' : f ≤ 2*(M*d))
      (v : completedHilbert.E) (hv : E.P (Iic f) v = v) (hx : X.P (Iic z) v = v) :
      let Q := if sign then C else C.symm
      E.P (Iic (2*f)) (Q v) = Q v ∧ ‖X.P (Ioi (z+2*δ)) (Q v)‖ ≤ (ε+ε) * ‖v‖ := by
    intro Q
    let A (j : ℕ) := if sign then W j else (W j).symm
    have haOn : ∀ j v, Q (E.P (conversionBoundaryCells B j) v) =
        A j (E.P (conversionBoundaryCells B j) v) := by
      cases sign
      · exact conversion_patch_inverse hW hWRed
      · exact hW
    have haRed (j : ℕ) : Function.Commute (E.P (conversionBoundaryCells B j)) (A j) := by
      cases sign
      · exact conversion_commute_inverse _ _ (hWRed j)
      · exact hWRed j
    refine conversion_patch_estimate E X _ hJM hJA hJC Q A haOn haRed hX (by positivity) v hv hx ?_
    intro j w hIw hFw hXw
    cases j with
    | zero =>
      have hA0 : A 0 w = w := by cases sign <;> rfl
      rw [hA0]
      have hEf : E.P (Iic (2*f)) w = w := by
        simpa only [hFw] using outer_projection_of_subset E measurableSet_Iic measurableSet_Iic
          (Iic_subset_Iic.mpr (show f ≤ 2*f by linarith)) w
      have hXs : X.P (Iic (z+2*δ)) w = w := by
        simpa only [hXw] using outer_projection_of_subset X measurableSet_Iic measurableSet_Iic
          (Iic_subset_Iic.mpr (show z ≤ z+2*δ by linarith)) w
      exact ⟨hEf, by rw [← conversion_cut_complement, hXs, sub_self, norm_zero]; positivity⟩
    | succ j =>
      let J := rareReturn_outerDyadicBoundaryWindow B j
      by_cases hHit : (J ∩ Iic f).Nonempty
      · have hSub := (hJR j hHit).trans (Iic_subset_Iic.mpr (by linarith : 3/2*f ≤ 2*f))
        have hOut : E.P J (A (j+1) w) = A (j+1) w :=
          (haRed (j+1) w).trans (congrArg (A (j+1)) hIw)
        have hHit' := hHit.mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hf'))
        obtain ⟨hFNorm,hDNorm⟩ := (hn j).2 hHit'
        have hCut (u : completedHilbert.E) :
            X.P (Iic (z+δ)) (X.P (Iic (z+δ)) u) = X.P (Iic (z+δ)) u :=
          outer_projection_of_subset X measurableSet_Iic measurableSet_Iic Subset.rfl u
        refine ⟨?_, ?_⟩
        · have hh := outer_projection_of_subset E (hJM (j+1)) measurableSet_Iic hSub (A (j+1) w)
          change E.P (Iic (2*f)) (E.P J (A (j+1) w)) = E.P J (A (j+1) w) at hh
          rwa [hOut] at hh
        · have hZ : z+2*δ = z+δ+δ := by ring
          rw [hZ]
          cases sign
          · have hFirst : ‖X.P (Ioi (z+δ)) ((AD j).symm w)‖ ≤ ε * ‖w‖ := by
              rw [show (AD j).symm = (exponentialGroup _ (diag_laws D c s stage ha L B first hL hB j).1).U (-(-t))
                from conversion_exp_symm ..]
              exact hStep (KD j) _ (by simp) (hTransfer j).2.2 hDNorm z w hXw
            change ‖X.P (Ioi (z+δ+δ)) ((AF j).symm ((AD j).symm w))‖ ≤ _
            refine conversion_cut_comp (AD j).symm (AF j).symm hε hFirst ?_
            dsimp only
            rw [show (AF j).symm = (exponentialGroup _ (full_laws D c s stage ha L B first hL hB j).1).U (-t)
              from conversion_exp_symm ..]
            exact hStep (KF j) _ (abs_neg _) (hTransfer j).2.1 hFNorm _ _ (hCut _)
          · change ‖X.P (Ioi (z+δ+δ)) (AD j (AF j w))‖ ≤ _
            exact conversion_cut_comp (AF j) (AD j) hε
              (hStep (KF j) _ rfl (hTransfer j).2.1 hFNorm z w hXw)
              (hStep (KD j) _ (abs_neg _) (hTransfer j).2.2 hDNorm _ _ (hCut _))
      · rw [conversion_cell_empty E (hJM (j+1)) hHit w hIw hFw]
        simp only [map_zero, norm_zero, mul_zero, le_rfl, and_self]
  intro v hv hx
  let p := M*d
  let z := d^α
  have hPX {f u : ℝ} {w : completedHilbert.E} (hw : E.P (Iic f) w = w) :
      E.P (Iic f) (X.P (Iic u) w) = X.P (Iic u) w :=
    (hX _ _ measurableSet_Iic measurableSet_Iic w).trans (congrArg _ hw)
  have hXX (u : ℝ) (w : completedHilbert.E) :
      X.P (Iic u) (X.P (Iic u) w) = X.P (Iic u) w :=
    outer_projection_of_subset X measurableSet_Iic measurableSet_Iic Subset.rfl w
  have hp : 0 ≤ p := hB.le.trans hdB
  have hP' : p ≤ 2*p := by linarith
  have hUpper : z + 2*δ + δ ≤ d ^ β := by dsimp [z, δ, n]; linarith
  have heq : (ε+ε)+ε = 1 / d^m := by unfold ε; ring
  constructor
  · change ‖U (C v) - X.P (Iic (d^β)) (U (C v))‖ ≤ _
    rw [conversion_cut_complement, ← heq]
    have hc := hCShell true (z := z) (le_refl p) hP' v hv hx
    have hu := hUShell true (z := z+2*δ) hP' (le_refl (2*p))
      (X.P (Iic (z+2*δ)) (C v)) (hPX hc.1) (hXX _ _)
    exact (conversion_cut_enlarge X hUpper _).trans (conversion_cut_comp C U hε hc.2 hu.2)
  · change ‖C.symm (U.symm v) - X.P (Iic (d^β)) (C.symm (U.symm v))‖ ≤ _
    rw [conversion_cut_complement, ← heq, add_comm (ε+ε) ε]
    obtain ⟨huT, huE⟩ := hUShell false (z := z) (le_refl p) hP' v hv hx
    have hc := hCShell false (z := z+δ) hP' (le_refl (2*p))
      (X.P (Iic (z+δ)) (U.symm v)) (hPX huT) (hXX _ _)
    have hUpper' : z+δ+2*δ ≤ d^β := by linarith
    exact (conversion_cut_enlarge X hUpper' _).trans (conversion_cut_comp U.symm C.symm (by positivity) huE hc.2)

end QG.Scalar.Dynamics.Radiation
