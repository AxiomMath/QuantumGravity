import QG.Scalar.Scattering.Radial.FastRadialSupport
import QG.Scalar.Scattering.Clustering.FastTwoScalars
import QG.Scalar.Scattering.Radial.RadialMotionActive

/-! Scalar-to-tensor restriction of the active pair conversion kernel. -/

noncomputable section

open MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel hiding transform
open Canonical.LogMass

open private fastTransform_zero from QG.Scalar.Scattering.Radial.FastRadialSupport
open private spinTensorCount spinTensorCount_append spinTensorCount_eq_zero
  from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private ae_wave_append_dilate from QG.Scalar.Scattering.PhaseSpace.Spectator
open private cartesian_congr from QG.Scalar.Scattering.Radial.RadialTransformMotion
open private physical_eq_of_cartesian_eq from QG.Scalar.Scattering.Radial.RadialMotionActive
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid

variable {c : Constants} {x : Realized c}

private theorem fastConversion_transform_congr (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {f g : Sector 2} (hf : Ordered (cartesian c f)) (he : f =ᵐ[volume] g) :
    transform ϑ w f =ᵐ[volume] transform ϑ w g := by
  apply physical_eq_of_cartesian_eq
  exact occupationRadialTransform_congr c ϑ hw (n := 0) hf
    (ordered_of_ae_eq hf (cartesian_congr c he))
    (he.filter_mono (withDensity_absolutelyContinuous _ _).ae_le)

private theorem fastConversion_active_mask (p : Packets x) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) (K : KernelRS 2 2) {b : Prop} {u v : Sector 2}
    (huOrd : Ordered (cartesian c u)) (hvOrd : Ordered (cartesian c v))
    (hu : u =ᵐ[volume] fun q i => if b → allScalar i then u q i else 0)
    (hv : v =ᵐ[volume] fun q j => if b ∧ (∀ l, j l ≠ sc) then v q j else 0) :
    Canonical.RadialForms.active p ϑ w K u v =
      Canonical.RadialForms.active p ϑ w
        (fun q k i j => if allScalar i ∧ (∀ l, j l ≠ sc) then K q k i j else 0) u v := by
  let U : Sector 2 := fun q i => if b → allScalar i then u q i else 0
  let V : Sector 2 := fun q j => if b ∧ (∀ l, j l ≠ sc) then v q j else 0
  let M : KernelRS 2 2 := fun q k i j => if allScalar i ∧ (∀ l, j l ≠ sc) then K q k i j else 0
  let T := transform ϑ w (n := 2)
  change Canonical.RadialForms.active p ϑ w K u v = Canonical.RadialForms.active p ϑ w M u v
  have hU : ∀ q i, ¬(b → allScalar i) → U q i = 0 := fun q i h => ite_eq_right h
  have hV : ∀ q j, ¬(b ∧ (∀ l, j l ≠ sc)) → V q j = 0 := fun q j h => ite_eq_right h
  have hTU : ∀ q i, ¬(b → allScalar i) → T U q i = 0 :=
    fastTransform_zero ϑ w (fun _ i => b → allScalar i)
      (fun _ _ _ hs hi hb l => (hs l).mp (hi hb l)) (fun _ _ _ _ h => h) hU
  have hTV : ∀ q j, ¬(b ∧ (∀ l, j l ≠ sc)) → T V q j = 0 :=
    fastTransform_zero ϑ w (fun _ j => b ∧ (∀ l, j l ≠ sc))
      (fun _ _ _ hs hj => ⟨hj.1, fun l hl => hj.2 l ((hs l).mpr hl)⟩)
      (fun _ _ _ _ h => h) hV
  have hEntryMask {f g : Sector 2} (hf : ∀ q i, ¬(b → allScalar i) → f q i = 0)
      (hg : ∀ q j, ¬(b ∧ (∀ l, j l ≠ sc)) → g q j = 0) :
      Canonical.RadialForms.entry p K f g = Canonical.RadialForms.entry p M f g := by
    apply integral_congr_ae
    apply ae_of_all
    intro z
    unfold contraction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : allScalar i ∧ (∀ l, j l ≠ sc)
    · simp only [M, ite_eq_left h]
    · by_cases hi : b → allScalar i
      · have hj : ¬(b ∧ (∀ l, j l ≠ sc)) := fun hj => h ⟨hi hj.1, hj.2⟩
        simp [hg _ _ hj]
      · simp [hf _ _ hi]
  have hLaw := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hL, hR⟩ := ae_shell_projections hLaw (local_marginals hLaw)
  have hEntryCongr (L : KernelRS 2 2) {f f' g g' : Sector 2}
      (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
      Canonical.RadialForms.entry p L f g = Canonical.RadialForms.entry p L f' g' := by
    apply integral_congr_ae
    filter_upwards [hL.ae hf, hR.ae hg] with z hfz hgz
    simp only [contraction, hfz, hgz]
  have hUEq : T u =ᵐ[volume] T U := fastConversion_transform_congr ϑ hw huOrd hu
  have hVEq : T v =ᵐ[volume] T V := fastConversion_transform_congr ϑ hw hvOrd hv
  have hActiveCongr (L : KernelRS 2 2) : Canonical.RadialForms.active p ϑ w L u v =
      Canonical.RadialForms.active p ϑ w L U V := by
    unfold Canonical.RadialForms.active
    rw [hEntryCongr L hu hVEq, hEntryCongr L hUEq hv]
  rw [hActiveCongr K, hActiveCongr M]
  unfold Canonical.RadialForms.active
  rw [hEntryMask hU hTV, hEntryMask hTU hV]

/-- On a column with exactly two scalar spins and a column with only tensor
spins, the lifted active pairing uses only scalar-to-tensor pair entries. -/
theorem fastConversion_species (p : Packets x) (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    (n : ℕ) (K : KernelRS 2 2) {u v : x.H.E} (hu : fastTwoScalars x u = u)
    (hv : ∀ᵐ k ∂volume, ∀ i, x.F.wave (2+n) v k i ≠ 0 → ∀ l, i l ≠ sc) :
    Canonical.RadialForms.lifted x (Canonical.RadialForms.active p ϑ w K) n u v =
      Canonical.RadialForms.lifted x
        (Canonical.RadialForms.active p ϑ w
          (fun p q i j => if allScalar i ∧ (∀ l, j l ≠ sc) then K p q i j else 0)) n u v := by
  have huWave := fastTwoScalars_wave x (2+n) u
  rw [hu] at huWave
  have hvWave : x.F.wave (2+n) v =ᵐ[volume] fun k i =>
      if ∀ l, i l ≠ sc then x.F.wave (2+n) v k i else 0 := hv.mono fun k hk => by
    funext i
    change _ = if ∀ l, i l ≠ sc then _ else 0
    by_cases hi : ∀ l, i l ≠ sc
    · exact (ite_eq_left hi).symm
    · rw [ite_eq_right hi]
      by_contra h
      exact hi (hk i h)
  have huSlices := ae_wave_append_dilate c huWave
  have hvSlices := ae_wave_append_dilate c hvWave
  unfold Canonical.RadialForms.lifted
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [huSlices, hvSlices, spectator_cartesian_ordered 2 n u a,
    spectator_cartesian_ordered 2 n v a] with k hkU hkV hOrdU hOrdV
  apply fastConversion_active_mask p ϑ hw K (b := ∀ l, a l ≠ sc) hOrdU hOrdV
  · by_cases ha : ∀ l, a l ≠ sc
    · have hCount : spinTensorCount a = n := by simp [spinTensorCount, ha]
      have hMatch (i : Spins 2) : spinTensorCount (Fin.append i a) + 2 = 2+n ↔ allScalar i := by
        rw [spinTensorCount_append, hCount, ← spinTensorCount_eq_zero]
        omega
      filter_upwards [hkU] with q hq
      funext i
      by_cases hi : allScalar i
      · simp [hi]
      · have hMask : ¬((∀ l, a l ≠ sc) → allScalar i) := fun h => hi (h ha)
        have hValue := congrArg (fun z : ℂ => (jac c q : ℂ) * z) (congrFun hq (Fin.append i a))
        simpa only [spectator, invariant, hMatch i, ite_eq_right hi, ite_eq_right hMask, mul_zero]
          using hValue
    · exact ae_of_all _ fun q => funext fun i => (ite_eq_left (fun h => (ha h).elim)).symm
  · filter_upwards [hkV] with q hq
    funext j
    have hMatch : (∀ l, Fin.append j a l ≠ sc) ↔ (∀ l, a l ≠ sc) ∧ (∀ l, j l ≠ sc) := by
      simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right, and_comm]
    by_cases hj : (∀ l, a l ≠ sc) ∧ (∀ l, j l ≠ sc)
    · simp only [ite_eq_left hj]
    · have hNo : ¬∀ l, Fin.append j a l ≠ sc := fun h => hj (hMatch.mp h)
      have hValue := congrArg (fun z : ℂ => (jac c q : ℂ) * z) (congrFun hq (Fin.append j a))
      simpa only [spectator, invariant, ite_eq_right hNo, ite_eq_right hj, mul_zero] using hValue

end QG.Scalar.Scattering
