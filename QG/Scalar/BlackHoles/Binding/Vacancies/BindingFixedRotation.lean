import QG.Scalar.BlackHoles.Binding.Vacancies.BindingHeadBins
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

/-! Rest-Lorentz symmetry of the canonical fixed rows and compressed price.
The moving reserve is supplied with its own physical commutation law. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Recognition QG.Spectral
open scoped Classical CompactlySupported InnerProductSpace Topology

namespace QG.Scalar.Binding.BindingFixedRotation

open QG.Canonical.BindingRanges (rowSpan scale)
open BindingSourceRotation (spinMix wave_boost_rest)
open private vacancyInverse_rest vacancyFock_boost_inverse_coherent
  from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
open private rowSpace rowSpace_coe from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections

private theorem inverse_boost {H : Hilbert} {hbar : ℝ} (F : Fock H hbar) (A : Lorentz)
    (v : H.E) : (F.boost A).symm v = F.boost (QG.Boson.inverseBoost A) v := by
  have h : unitaryOp (F.boost A).symm = unitaryOp (F.boost (QG.Boson.inverseBoost A)) := by
    apply ContinuousLinearMap.ext_on F.total
    rintro _ ⟨a, ha, rfl⟩
    change (F.boost A).symm (F.expVec a) = F.boost (QG.Boson.inverseBoost A) (F.expVec a)
    apply (F.boost A).injective
    rw [LinearIsometryEquiv.apply_symm_apply, F.helicity _ a ha,
      vacancyFock_boost_inverse_coherent F A a ha]
  exact DFunLike.congr_fun h v

variable {c : Constants} {b : Radius} (p : Body.Calibration b) (x : Realized c)
  (A : Lorentz) (hA : A.L (1, 0) = (1, 0))

include hA in
/-- The physical rest-Lorentz unitary commutes with each canonical copy row. -/
theorem row_commutes (first m : ℕ) (copy : Bool) :
    Commute (RowProjections.row x p first m copy) (unitaryOp (x.F.boost A)) := by
  by_cases hm : first ≤ m
  · let L := rowSpace x p first m copy
    let J : Unitary x.H x.H := x.F.boost A
    have hspan : (L : Set x.H.E) = rowSpan x p m copy univ := rowSpace_coe x p first m copy hm
    have hforward (v : x.H.E) (hv : v ∈ L) : J v ∈ L := by
      change v ∈ (L : Set x.H.E) at hv
      change J v ∈ (L : Set x.H.E)
      rw [hspan] at hv ⊢
      exact RowRotation.rowSpan_mapsTo p x A hA m copy univ hv
    have hback (v : x.H.E) (hv : v ∈ L) : J.symm v ∈ L := by
      change v ∈ (L : Set x.H.E) at hv
      change J.symm v ∈ (L : Set x.H.E)
      rw [hspan] at hv ⊢
      rw [show J.symm v = x.F.boost (QG.Boson.inverseBoost A) v from inverse_boost x.F A v]
      exact RowRotation.rowSpan_mapsTo p x _ (vacancyInverse_rest A hA) m copy univ hv
    apply ContinuousLinearMap.ext
    intro v
    change L.starProjection (J v) = J (L.starProjection v)
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hforward _ (L.starProjection_apply_mem v))
    intro w hw
    rw [← J.apply_symm_apply w, ← map_sub, J.inner_map_map]
    exact L.starProjection_inner_eq_zero v _ (hback w hw)
  · rw [RowProjections.rowBeforeStart x p first m (Nat.lt_of_not_ge hm) copy]
    exact Commute.zero_left _

open private frequency_rotation num_rotation from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
open private witnessCarrier admitted admitted_pairwise value_eq_of_admitted
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableCarrier
open RowTableCarrier (carrier tableObservable value)

private theorem carrier_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (m : ℕ) (copy : Bool)
    (n : ℕ) (w : Shell n) :
    vacancyShellIsometry R n w ∈ carrier p c m copy n ↔ w ∈ carrier p c m copy n := by
  match n with
  | 0 | 1 | 2 => rfl
  | n+3 =>
    change (∃ hard τ, witnessCarrier p c m copy hard τ (vacancyShellIsometry R (n+3) w)) ↔
      (∃ hard τ, witnessCarrier p c m copy hard τ w)
    have hw (hard : Bool) (τ : Equiv.Perm (Fin (n+3))) :
        witnessCarrier p c m copy hard τ (vacancyShellIsometry R (n+3) w) ↔
        witnessCarrier p c m copy hard τ w := by
      unfold witnessCarrier
      dsimp only
      let y (i : Fin 3) := τ (Fin.natAdd n i)
      let z (i : Fin n) := τ (Fin.castAdd 3 i)
      have hq : c.length • (∑ i, vacancyShellIsometry R (n+3) w (y i)) =
          R (c.length • ∑ i, w (y i)) := by
        simp only [vacancyShellIsometry_apply, map_smul, map_sum]
      have hk : vacancyShellIsometry R (n+3) w ∘ z = vacancyShellIsometry R n (w ∘ z) := rfl
      change (∀ i, Body.marker (scale m) copy (frequency c (vacancyShellIsometry R (n+3) w (y i))) ≠ 0) ∧
          Body.row p c (scale m) copy hard _ (vacancyShellIsometry R (n+3) w ∘ z) _ ↔ _
      rw [hq, hk, RowRotation.row_rotation]
      simp only [vacancyShellIsometry_apply, frequency_rotation, y, z]
    simp only [hw]

private theorem admitted_rotation (R : Space3 ≃ₗᵢ[ℝ] Space3) (first n : ℕ)
    (i : ℕ × Bool) (w : Shell n) :
    vacancyShellIsometry R n w ∈ admitted p c first n i ↔ w ∈ admitted p c first n i := by
  unfold admitted
  split
  · exact carrier_rotation p R i.1 i.2 n w
  · rfl

private theorem value_rotation {first : ℕ}
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (n : ℕ) (w : Shell n) :
    value p c first n (vacancyShellIsometry R n w) = value p c first n w := by
  by_cases h : ∃ i, w ∈ admitted p c first n i
  · obtain ⟨i, hi⟩ := h
    have hj := (admitted_rotation p R first n i w).mpr hi
    rw [value_eq_of_admitted p c (admitted_pairwise p c x enclosure n) hi,
      value_eq_of_admitted p c (admitted_pairwise p c x enclosure n) hj]
    rw [RowTablePrice.tablePrice, RowTablePrice.tablePrice, num_rotation, RowRotation.price_rotation]
  · have hn : ¬ ∃ i, vacancyShellIsometry R n w ∈ admitted p c first n i := by
      simpa only [admitted_rotation] using h
    rw [value, dite_eq_right hn, value, dite_eq_right h]

include hA in
/-- Every bounded table multiplier commutes with the physical rest-Lorentz unitary. -/
theorem bounded_table_commutes {first : ℕ}
    (enclosure : GlobalRowSpans.SectionEnergyEnclosure p x (p.κ ^ (-8/3:ℝ)) first)
    {f : ℝ → ℂ} (hf : IsBoundedBorel f) :
    Commute ((GlobalTableSpectrum.spectrum p x enclosure).bounded f) (unitaryOp (x.F.boost A)) := by
  let M := tableObservable p c x enclosure
  let S := RowTableSpectrum.sectors x
  let B := (M.spectral S).bounded f
  let J := x.F.boost A
  let R := (vacancyLorentzRotation A hA).val
  apply ContinuousLinearMap.ext
  intro v
  change B (J v) = J (B v)
  apply S.ext
  intro n
  let pull := vacancyShellIsometry R.symm n
  filter_upwards [M.spectral_bounded S hf n (J v), wave_boost_rest x.F A hA n v,
    wave_boost_rest x.F A hA n (B v),
    (vacancyShellIsometry_measurePreserving R.symm n).quasiMeasurePreserving.ae
      (M.spectral_bounded S hf n v)] with w hleft hv hright hp
  change x.F.wave n (B (J v)) w = x.F.wave n (J (B v)) w
  change x.F.wave n (B (J v)) w = f (M.value n w) • x.F.wave n (J v) w at hleft
  change x.F.wave n (B v) (pull w) = f (M.value n (pull w)) • x.F.wave n v (pull w) at hp
  have hval : M.value n (pull w) = M.value n w := value_rotation p x enclosure R.symm n w
  rw [hleft]
  funext σ
  change f (M.value n w) * x.F.wave n (J v) w σ = _
  rw [hv σ, hright σ, hp, hval, spinMix, spinMix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  change _ = _ * (f (M.value n w) * _)
  ring

open BoundedBlockSpectrum (boundedSpectrum continuousCalculus continuousSpectrum continuousSpectrum_law
  continuousLaw)
open private embedReal from QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum

private theorem continuous_cut_commutes {H : Hilbert} {X : Type}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (φ : C(X, ℂ) →⋆ₐ[ℂ] Op H) (J : Op H)
    (hinner : ∀ v w, ⟪J v, J w⟫_ℂ = ⟪v, w⟫_ℂ) (hsurj : Function.Surjective J)
    (hφ : ∀ f : C(X, ℂ), Commute (φ f) J) {U : Set X} (hU : MeasurableSet U) :
    Commute ((continuousSpectrum φ).P U) J := by
  have hlaw (v : H.E) : (continuousSpectrum φ).law (J v) = (continuousSpectrum φ).law v := by
    simp only [continuousSpectrum_law, continuousLaw]
    congr 1
    ext f
    change (⟪J v, φ (embedReal f) (J v)⟫_ℂ).re = (⟪v, φ (embedReal f) v⟫_ℂ).re
    have h := congrArg (fun T : Op H => T v) (hφ (embedReal f)).eq
    change φ (embedReal f) (J v) = J (φ (embedReal f) v) at h
    rw [h, hinner]
  let P := (continuousSpectrum φ).P U
  have hconj : J.adjoint * P * J = P := by
    apply operatorDiag
    intro v
    change ⟪v, J.adjoint (P (J v))⟫_ℂ = ⟪v, P v⟫_ℂ
    rw [J.adjoint_inner_right]
    change ⟪J v, (continuousSpectrum φ).P U (J v)⟫_ℂ =
      ⟪v, (continuousSpectrum φ).P U v⟫_ℂ
    rw [← boundedInd _ hU, boundedDiag _ (indBB hU), boundedDiag _ (indBB hU), hlaw]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  rintro u
  obtain ⟨w, rfl⟩ := hsurj u
  change ⟪J w, P (J v)⟫_ℂ = ⟪J w, J (P v)⟫_ℂ
  rw [hinner, ← J.adjoint_inner_right]
  exact congrArg (fun T : Op H => ⟪w, T v⟫_ℂ) hconj

private theorem bounded_cut_commutes {H : Hilbert} (T : Op H) (hT : IsSelfAdjoint T)
    (J : Op H) (hinner : ∀ v w, ⟪J v, J w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hsurj : Function.Surjective J) (hTJ : Commute T J)
    {U : Set ℝ} (hU : MeasurableSet U) : Commute ((boundedSpectrum T hT).P U) J := by
  have hCalc (f : C(spectrum ℝ T, ℂ)) : Commute (continuousCalculus T hT f) J := by
    unfold continuousCalculus
    rw [StarAlgHom.comp_apply]
    exact Commute.cfcHom hT.isStarNormal hTJ (by rwa [hT.star_eq]) _
  exact continuous_cut_commutes (continuousCalculus T hT) J hinner hsurj hCalc
    (hU.preimage measurable_subtype_coe)

section Fixed

open GlobalTableSpectrum (floor)
open FixedSpectrumAssembly (restrictOp coordinate_cut coordinates_restrictOp)
open private coordinatesData admittedOp localOp local_adjoint from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedCompression
open private op adjoint from QG.Scalar.BlackHoles.Binding.PrivateRegisters.FixedSpectrumAssembly

variable {p x} {j : ℕ} (G : FixedCompression.Inputs p x j)
  (hmoving : Commute G.moving (unitaryOp (x.F.boost A)))

include hA hmoving in
/-- The physical rest-Lorentz unitary commutes with every fixed row. -/
theorem fixedRow_commutes (m : ℕ) :
    Commute (G.fixedRow m) (unitaryOp (x.F.boost A)) :=
  FixedRowProjections.fixed_commutes p x (floor j) G.moving m _
    (row_commutes p x A hA (floor j) m) hmoving

include hA hmoving in
/-- The physical rest-Lorentz unitary commutes with the full fixed projection. -/
theorem fixed_commutes : Commute G.fixed (unitaryOp (x.F.boost A)) := by
  let J : Op x.H := unitaryOp (x.F.boost A)
  apply ContinuousLinearMap.ext
  intro v
  apply ((coordinatesData G).rowSum (J v)).unique
  apply (((coordinatesData G).rowSum v).mapL J).congr_fun
  intro i
  exact DFunLike.congr_fun (fixedRow_commutes A hA G hmoving i).eq v

include hA hmoving in
/-- Every measurable compressed-price projection commutes with the physical
rest-Lorentz unitary, including the block on the orthogonal complement. -/
theorem cut_commutes {U : Set ℝ} (hU : MeasurableSet U) :
    Commute ((FixedCompression.spectrum G).P U) (unitaryOp (x.F.boost A)) := by
  let D := coordinatesData G
  let J : Op x.H := unitaryOp (x.F.boost A)
  have hr := fixedRow_commutes A hA G hmoving
  have hp (i : Option ℕ) : Commute (D.projection i) J := by
    cases i with
    | none => exact (Commute.one_left J).sub_left (fixed_commutes A hA G hmoving)
    | some m => exact hr m
  have hlocal (m : ℕ) : Commute (localOp G m) (restrictOp D J (some m) (hp (some m))) := by
    by_cases hm : floor j ≤ m
    · rw [localOp, ite_eq_left hm]
      let B := G.table.bounded (RowTableBlocks.blockSymbol m)
      have hb : Commute B J :=
        bounded_table_commutes p x A hA G.enclosure
          (RowTableBlocks.blockSymbol_bb ((le_max_left 1024 j).trans hm))
      apply ContinuousLinearMap.ext
      intro v
      apply Subtype.ext
      change G.fixedRow m (B (J v.val)) = J (G.fixedRow m (B v.val))
      exact (congrArg (G.fixedRow m) (DFunLike.congr_fun hb.eq v.val)).trans
        (DFunLike.congr_fun (hr m).eq (B v.val))
    · rw [localOp, ite_eq_right hm]
      exact Commute.zero_left _
  apply ContinuousLinearMap.ext
  intro v
  apply D.coordinates.injective
  apply lp.ext
  funext i
  let Ji := restrictOp D J i (hp i)
  change D.coordinates ((FixedSpectrumAssembly.spectrum D (localOp G) (local_adjoint G)).P U (J v)) i =
    D.coordinates (J ((FixedSpectrumAssembly.spectrum D (localOp G) (local_adjoint G)).P U v)) i
  rw [coordinate_cut _ _ _ hU, coordinates_restrictOp _ _ _ (hp i),
    coordinates_restrictOp _ _ _ (hp i), coordinate_cut _ _ _ hU]
  have hi (w z : (D.block i).E) : ⟪Ji w, Ji z⟫_ℂ = ⟪w, z⟫_ℂ :=
    (x.F.boost A).inner_map_map w.val z.val
  have hs : Function.Surjective Ji := by
    intro w
    obtain ⟨z, hz⟩ := w.property
    obtain ⟨u, hu⟩ := (x.F.boost A).surjective z
    refine ⟨⟨D.projection i u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
    change J (D.projection i u) = w.val
    rw [← show D.projection i (J u) = J (D.projection i u) from DFunLike.congr_fun (hp i).eq u,
      show J u = z from hu]
    exact hz
  have hc : Commute (op D (localOp G) i) Ji := by
    cases i with
    | none => exact Commute.zero_left _
    | some m => exact hlocal m
  exact DFunLike.congr_fun
    (bounded_cut_commutes (op D (localOp G) i) (adjoint D (localOp G) (local_adjoint G) i)
      Ji hi hs hc hU).eq (D.coordinates v i)

include hA hmoving in
/-- Each refined price-bin projection commutes with the physical rest-Lorentz unitary. -/
theorem bin_commutes (a : BindingHeadBins.Index) :
    Commute (BindingHeadBins.projection G a) (unitaryOp (x.F.boost A)) :=
  (cut_commutes A hA G hmoving (U := BindingHeadBins.window a.2) measurableSet_Ico).mul_left
    (fixedRow_commutes A hA G hmoving a.1)

end Fixed

end QG.Scalar.Binding.BindingFixedRotation
