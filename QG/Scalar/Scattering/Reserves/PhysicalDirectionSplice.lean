import QG.Scalar.Scattering.Reserves.PhysicalDirectionSpliceData
import QG.Scalar.Scattering.Reserves.MeasurableCellSplice
import QG.Scalar.Scattering.Transport.FieldSpliceRange

/-! The measurable physical splice with the exact Cartesian polar and both
proper-rotation covariance and pointwise returning conjugation. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre)
open BindingInternalRotation (representation spatial)
open RadialDelay CellReserve UpperClock
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile
open private measurable_operatorFamily_apply from QG.Scalar.Scattering.Reserves.MeasurableReserveSplice
open private measurable_adjoint_fixed from QG.Scalar.Scattering.Reserves.MeasurableCellSplice
open private normalizedReserve_commutes from QG.Scalar.Scattering.Reserves.PhysicalDirectionSpliceReserve
open private directionSplice_class_support from QG.Scalar.Scattering.Reserves.PhysicalDirectionSpliceData

local notation "IH" => internalFibreHilbert

private def directionSpliceExtension (E : Set Space3) (S : E → Op IH) (P : Space3) : Op IH :=
  if hp : P ∈ E then S ⟨P, hp⟩ else 0

private theorem measurable_directionSplice_extension [MeasurableSpace InternalFibre]
    {E : Set Space3} (hE : MeasurableSet E) (S : E → Op IH) (u : InternalFibre)
    (hS : Measurable (fun p => S p u)) :
    Measurable (fun P => directionSpliceExtension E S P u) := by
  have hm := (MeasurableEmbedding.subtype_coe hE).measurable_extend hS
    (measurable_const (a := (0 : InternalFibre)))
  have he : (fun P => directionSpliceExtension E S P u) =
      Function.extend Subtype.val (fun p => S p u) (fun _ => 0) := by
    funext P
    by_cases hp : P ∈ E
    · rw [directionSpliceExtension, dite_eq_left hp]
      exact (Function.Injective.extend_apply Subtype.val_injective (fun p : E => S p u)
        (fun _ : Space3 => (0 : InternalFibre)) ⟨P, hp⟩).symm
    · have hr : P ∉ Set.range ((↑) : E → Space3) := by simpa using hp
      rw [directionSpliceExtension, dite_eq_right hp, Function.extend_apply' _ _ _ hr]
      rfl
  rw [he]
  exact hm

set_option maxHeartbeats 1800000 in
/-- Complete the actual reserve-excluded polar on each physical class.
For fixed cell and count, the normalized splice is the same at all points
of equal radius on a measurable set of full measure within eligibility. -/
theorem exists_measurable_physicalDirectionSplice [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    {c : Constants} {M : UpperMesh} (C : Blocks M) (ϑ : LogMass.Cutoff)
    (j : ℕ) (m : Option ℕ) (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8)
    (s : ℤ) (odd : Bool) {a : ℝ} (ha : 0 < a)
    (X Z Q F : Space3 → Op IH)
    (hX : ∀ u, Measurable (fun P => X P u)) (hZ : ∀ u, Measurable (fun P => Z P u))
    (hQ : ∀ u, Measurable (fun P => Q P u)) (hF : ∀ u, Measurable (fun P => F P u))
    (hZero : ∀ P : Space3, ¬eligible c M j P → X P = 0 ∧ Z P = 0 ∧ F P = 0)
    (hCell : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      FourReserveCellPolar (X P) (Z P) (fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P)
        (Q P) (F P) a)
    (hXRot : ∀ g : VacancySO3, ∀ᵐ P : Space3 ∂volume, ∀ u,
      X (spatial g P) (representation g u) = representation g (X P u))
    (hZRot : ∀ g : VacancySO3, ∀ᵐ P : Space3 ∂volume, ∀ u,
      Z (spatial g P) (representation g u) = representation g (Z P u))
    (hMate : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      conjugateInternal (X (-P)) = X P ∧ conjugateInternal (Z (-P)) = Z P)
    (hClass : ∀ᵐ P : Space3 ∂volume, eligible c M j P →
      let Cp := (physicalAxialAction P).classProjection (-s) odd
      Cp * X P = X P ∧ Cp * Z P = Z P) :
    ∃ L : Space3 → Op IH,
      (∀ w : Space3 → InternalFibre, Measurable w →
        Measurable (fun P => L P (w P)) ∧ Measurable (fun P => (L P).adjoint (w P))) ∧
      (∀ g : VacancySO3, ∀ᵐ P : Space3 ∂volume, ∀ u,
        L (spatial g P) (representation g u) = representation g (L P u)) ∧
      (∀ P : Space3, P ≠ 0 → ∀ u, L (-P) (internalFibreMate u) = internalFibreMate (L P u)) ∧
      (∀ P : Space3, ¬eligible c M j P → L P = 0) ∧
      (∀ᵐ P : Space3 ∂volume,
        let Cp := (physicalAxialAction P).classProjection (-s) odd
        let R := fittedReserveClassSpanProjection (c := c) C ϑ j m s odd P
        (L P).adjoint * L P = X P ∧ L P * (L P).adjoint = Z P ∧
        L P * Q P = F P ∧ L P * Cp = L P ∧ Cp * L P = L P ∧
        (eligible c M j P → FourReserveCellPolar (X P) (Z P) R (Q P) (F P) a) ∧
        R * (L P * (X P - R - Q P)) = L P * (X P - R - Q P)) := by
  let : TopologicalSpace.SeparableSpace InternalFibre := internalFibreHilbert.separable
  let R := fittedReserveClassSpanProjection (c := c) C ϑ j m s odd
  let Xn := physicalDirectionNormalize X
  let Zn := physicalDirectionNormalize Z
  let Rn := physicalDirectionNormalize R
  let Qn := physicalDirectionNormalize Q
  let Fn := physicalDirectionNormalize F
  let v (P : Space3) (b : Bool) (k : ℕ) :=
    normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k P
  let Cp (P : Space3) := (physicalAxialAction P).classProjection (-s) odd
  let Cn := standardDirectionAxialAction.classProjection (-s) odd
  let B := {P | eligible c M j P}
  have hB : MeasurableSet B := measurableSet_eligible c M j
  have hEligNeg (P : Space3) : eligible c M j (-P) ↔ eligible c M j P := by
    simp only [eligible, neg_ne_zero, norm_neg]
  have hEligRot (g : VacancySO3) (P : Space3) : eligible c M j (spatial g P) ↔ eligible c M j P := by
    have hNe : spatial g P ≠ 0 ↔ P ≠ 0 := by
      have he : spatial g P = spatial g 0 ↔ P = 0 := (spatial g).injective.eq_iff
      rw [map_zero] at he
      exact not_congr he
    simp only [eligible, hNe, (spatial g).norm_map P]
  have hXM : ∀ᵐ P : Space3 ∂volume, conjugateInternal (X (-P)) = X P := by
    filter_upwards [hMate] with P hm
    by_cases he : eligible c M j P
    · exact (hm he).1
    · rw [(hZero (-P) (fun hn => he ((hEligNeg P).mp hn))).1, (hZero P he).1]
      apply ContinuousLinearMap.ext
      intro u
      change internalFibreMate 0 = 0
      exact map_zero internalFibreMate
  have hZM : ∀ᵐ P : Space3 ∂volume, conjugateInternal (Z (-P)) = Z P := by
    filter_upwards [hMate] with P hm
    by_cases he : eligible c M j P
    · exact (hm he).2
    · rw [(hZero (-P) (fun hn => he ((hEligNeg P).mp hn))).2.1, (hZero P he).2.1]
      apply ContinuousLinearMap.ext
      intro u
      change internalFibreMate 0 = 0
      exact map_zero internalFibreMate
  obtain ⟨EX, hEXm, hEX, hXOn, hXRadius⟩ :=
    exists_physicalDirectionNormalize_conull X (fun u => (hX u).stronglyMeasurable) hXRot hXM
  obtain ⟨EZ, hEZm, hEZ, hZOn, hZRadius⟩ :=
    exists_physicalDirectionNormalize_conull Z (fun u => (hZ u).stronglyMeasurable) hZRot hZM
  obtain ⟨EV, hEVm, hEVsub, hEV, hVOn, hVRadius⟩ :=
    exists_normalizedFittedReserveClassInternalColumn_conull (c := c) C ϑ j m hfloor
  have hGood : ∀ᵐ P : Space3 ∂volume.restrict B,
      P ∈ EX ∧ P ∈ EZ ∧ P ∈ EV ∧
      FourReserveCellPolar (X P) (Z P) (R P) (Q P) (F P) a ∧
      (Cp P * X P = X P ∧ Cp P * Z P = Z P) ∧
      ((∀ b, Orthonormal ℂ (v P b)) ∧ (∀ k l, ⟪v P false k, v P true l⟫_ℂ = 0)) ∧
      (∀ x : InternalFibre, Rn P x = ∑' i : Bool × ℕ, ⟪v P i.1 i.2, x⟫_ℂ • v P i.1 i.2) := by
    apply (ae_restrict_iff' hB).mpr
    filter_upwards [hEX, hEZ, hEV, hCell, hClass,
      ae_physicalDirectionNormalizedReserve_orthonormal (c := c) C ϑ j m s odd hfloor,
      ae_physicalDirectionNormalizedReserve_apply (c := c) C ϑ j m s odd hfloor]
      with P hx hz hv hc hp ho hr he
    exact ⟨hx, hz, hv he, hc he, hp he, ho he, hr he⟩
  obtain ⟨G, hGfull, hGm, hG⟩ := hGood.exists_measurable_mem
  let E := G ∩ (fun P : Space3 => -P) ⁻¹' G
  have hEm : MeasurableSet E := hGm.inter (measurable_neg hGm)
  have hEneg (P : Space3) : -P ∈ E ↔ P ∈ E := by
    change (-P ∈ G ∧ -(-P) ∈ G) ↔ (P ∈ G ∧ -P ∈ G)
    rw [neg_neg, and_comm]
  have hGae : ∀ᵐ P ∂volume, eligible c M j P → P ∈ G := (ae_restrict_iff' hB).mp hGfull
  have hEae : ∀ᵐ P ∂volume, eligible c M j P → P ∈ E := by
    filter_upwards [hGae, (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae hGae]
      with P hp hn he
    exact ⟨hp he, hn ((hEligNeg P).mpr he)⟩
  have hEelig (P : E) : eligible c M j P := hEVsub (hG P P.property.1).2.2.1
  have hCellAt (P : E) : FourReserveCellPolar (X P) (Z P) (R P) (Q P) (F P) a :=
    (hG P P.property.1).2.2.2.1
  have hClassAt (P : E) : Cp P * X P = X P ∧ Cp P * Z P = Z P :=
    (hG P P.property.1).2.2.2.2.1
  have hOrthoAt (P : E) : (∀ b, Orthonormal ℂ (v P b)) ∧ (∀ k l, ⟪v P false k, v P true l⟫_ℂ = 0) :=
    (hG P P.property.1).2.2.2.2.2.1
  have hApplyAt (P : E) (x : InternalFibre) :
      Rn P x = ∑' i : Bool × ℕ, ⟪v P i.1 i.2, x⟫_ℂ • v P i.1 i.2 :=
    (hG P P.property.1).2.2.2.2.2.2 x
  have hFixedAt (P : E) (b : Bool) (k : ℕ) : physicalDirectionMate (v P b k) = v P b k :=
    (hVOn P (hG P P.property.1).2.2.1 b s odd k).1
  have hNormCell (P : E) : FourReserveCellPolar (Xn P) (Zn P) (Rn P) (Qn P) (Fn P) a := by
    dsimp only [Xn, Zn, Rn, Qn, Fn]
    simp only [physicalDirectionNormalize_eq_conj]
    exact directionUnitaryConjugation_cellPolar (physicalDirectionRotation P).symm ha (hCellAt P)
  let D (P : E) : ReserveSpliceData ℂ InternalFibre :=
    directionRealCellData ha (hNormCell P) (v P) (hOrthoAt P).1 (hOrthoAt P).2
      (physicalDirectionNormalizedReserve_column (c := c) C ϑ j m s odd P)
  let I (P : E) : DirectionReal.SpliceInputs physicalDirectionMate (D P) :=
    directionRealCellData_inputs ha (hNormCell P) (v P) (hOrthoAt P).1 (hOrthoAt P).2
      (physicalDirectionNormalizedReserve_column (c := c) C ϑ j m s odd P)
      (hXOn P (hG P P.property.1).1).2.symm (hZOn P (hG P P.property.1).2.1).2.symm
      (normalizedReserve_commutes (hApplyAt P) (hFixedAt P)) (hFixedAt P)
  have hQeq (P : E) : (D P).retained = Qn P := (hNormCell P).retained.symm
  have hFeq (P : E) : (D P).polar = Fn P := (hNormCell P).polar.symm
  have hVm (b : Bool) (k : ℕ) : Measurable (fun P : E => v P b k) :=
    (stronglyMeasurable_normalizedFittedReserveClassInternalColumn (c := c) C ϑ j m b s odd k).measurable.comp
      measurable_subtype_coe
  have hD : ReserveSpliceData.MeasurableData D := by
    apply ReserveSpliceData.measurableData_of_fixedVectors (H := IH)
    · exact fun u => (stronglyMeasurable_physicalDirectionNormalize X
        (fun z => (hX z).stronglyMeasurable) u).measurable.comp measurable_subtype_coe
    · exact fun u => (stronglyMeasurable_physicalDirectionNormalize Z
        (fun z => (hZ z).stronglyMeasurable) u).measurable.comp measurable_subtype_coe
    · intro u
      change Measurable (fun P : E => Rn P u)
      simp_rw [hApplyAt]
      apply Measurable.tsum
      intro i
      have hi : Measurable (fun P : E => ⟪v P i.1 i.2, u⟫_ℂ) :=
        (hVm i.1 i.2).inner (measurable_const (a := u))
      exact hi.smul (hVm i.1 i.2)
    · intro u
      simp_rw [hQeq]
      exact (stronglyMeasurable_physicalDirectionNormalize Q
        (fun z => (hQ z).stronglyMeasurable) u).measurable.comp measurable_subtype_coe
    · intro u
      simp_rw [hFeq]
      exact (stronglyMeasurable_physicalDirectionNormalize F
        (fun z => (hF z).stronglyMeasurable) u).measurable.comp measurable_subtype_coe
    · exact hVm false
  let S (P : E) : Op IH := DirectionReal.splice physicalDirectionMate physicalDirectionMate_involutive (D P) (I P)
  let L₀ := directionSpliceExtension E S
  let L := physicalDirectionLift L₀
  have hL₀At (P : Space3) (hp : P ∈ E) : L₀ P = S ⟨P,hp⟩ := by
    simp only [L₀, directionSpliceExtension, dite_eq_left hp]
  have hL₀Out (P : Space3) (hp : P ∉ E) : L₀ P = 0 := by
    simp only [L₀, directionSpliceExtension, dite_eq_right hp]
  have hL₀ (u : InternalFibre) : Measurable (fun P => L₀ P u) :=
    measurable_directionSplice_extension hEm S u
      (DirectionReal.measurable_splice_apply physicalDirectionMate physicalDirectionMate_involutive I hD
        (measurable_const (a := u)))
  have hL (u : InternalFibre) : Measurable (fun P => L P u) :=
    (stronglyMeasurable_physicalDirectionLift L₀ (fun z => (hL₀ z).stronglyMeasurable) u).measurable
  have hSi (P : E) : (S P).adjoint * S P = Xn P :=
    DirectionReal.splice_initial physicalDirectionMate physicalDirectionMate_involutive (D P) (I P)
  have hSf (P : E) : S P * (S P).adjoint = Zn P :=
    DirectionReal.splice_final physicalDirectionMate physicalDirectionMate_involutive (D P) (I P)
  have hSr (P : E) : S P * Qn P = Fn P := by
    rw [← hQeq P, ← hFeq P]
    exact DirectionReal.splice_retained physicalDirectionMate physicalDirectionMate_involutive (D P) (I P)
  have hSd (P : E) : Rn P * (S P * (Xn P - Rn P - Qn P)) = S P * (Xn P - Rn P - Qn P) := by
    rw [← hQeq P]
    exact DirectionReal.splice_initialDefect_range physicalDirectionMate
      physicalDirectionMate_involutive (D P) (I P)
  have hSc (P : E) : S P * Cn = S P ∧ Cn * S P = S P := by
    have hC : IsStarProjection Cn := standardDirectionAxialAction.classProjection_isStarProjection (-s) odd
    have hNormC (T : Space3 → Op IH) (hT : Cp P * T P = T P) :
        Cn * physicalDirectionNormalize T P = physicalDirectionNormalize T P := by
      have hMid : (physicalDirectionRotation P).symm.conjStarAlgEquiv (Cp P) = Cn :=
        physicalDirectionNormalize_class P (-s) odd
      rw [physicalDirectionNormalize_eq_conj, ← hMid]
      rw [← map_mul, hT]
    exact directionSplice_class_support (hNormCell P).trialProjection hC
      (hNormC X (hClassAt P).1) (hNormC Z (hClassAt P).2) (hSi P) (hSf P)
  have hRadius (P P' : E) (hN : ‖(P : Space3)‖ = ‖(P' : Space3)‖) : S P = S P' := by
    have hx : Xn P = Xn P' := hXRadius P (hG P P.property.1).1 P' (hG P' P'.property.1).1 hN
    have hz : Zn P = Zn P' := hZRadius P (hG P P.property.1).2.1 P' (hG P' P'.property.1).2.1 hN
    have hv (b : Bool) (k : ℕ) : v P b k = v P' b k :=
      hVRadius P (hG P P.property.1).2.2.1 P' (hG P' P'.property.1).2.2.1 hN b s odd k
    have hr : Rn P = Rn P' := by
      apply ContinuousLinearMap.ext
      intro u
      simp only [hApplyAt, hv]
    let p := hNormCell P
    let p' := hNormCell P'
    have hp := directionUnitaryConjugation_overlap (LinearIsometryEquiv.refl ℂ InternalFibre)
      (Xn P - Rn P) (Zn P - Rn P) (Xn P' - Rn P') (Zn P' - Rn P')
      (reserveExcludedProjection p.trialProjection p.reserveProjection p.trialReserve)
      (reserveExcludedProjection p.freeProjection p.reserveProjection p.freeReserve)
      (reserveExcludedProjection p'.trialProjection p'.reserveProjection p'.trialReserve)
      (reserveExcludedProjection p'.freeProjection p'.reserveProjection p'.freeReserve)
      (by change Xn P - Rn P = Xn P' - Rn P'; rw [hx, hr])
      (by change Zn P - Rn P = Zn P' - Rn P'; rw [hz, hr]) ha
    have hqf : (D P).retained = (D P').retained ∧ (D P).polar = (D P').polar := hp
    exact DirectionReal.splice_eq_of_fields physicalDirectionMate physicalDirectionMate_involutive
      (I P) (I P') hx hz hr hqf.1 hqf.2 (funext (hv false)) (funext (hv true))
  have hLout (P : Space3) (hp : P ∉ E) : L P = 0 := by
    change physicalDirectionLift L₀ P = 0
    rw [physicalDirectionLift_eq_conj, hL₀Out P hp, map_zero]
  refine ⟨L, fun w hw => ⟨measurable_operatorFamily_apply hL hw,
    measurable_operatorFamily_apply (measurable_adjoint_fixed hL) hw⟩, ?_, ?_, ?_, ?_⟩
  · intro g
    have hGrot := (spatial g).measurePreserving.quasiMeasurePreserving.ae hEae
    filter_upwards [hEae, hGrot] with P hP hP' u
    by_cases he : eligible c M j P
    · have hp := hP he
      have hq := hP' ((hEligRot g P).mpr he)
      apply physicalDirectionLift_rotation_at L₀ g he.1 (-s) odd
      · rw [hL₀At (spatial g P) hq, hL₀At P hp]
        exact hRadius ⟨spatial g P,hq⟩ ⟨P,hp⟩ ((spatial g).norm_map P)
      · rw [hL₀At P hp]
        exact (hSc ⟨P,hp⟩).2
      · rw [hL₀At P hp]
        exact (hSc ⟨P,hp⟩).1
    · rw [hLout P (fun hp => he (hEelig ⟨P,hp⟩)),
        hLout (spatial g P) (fun hp => he ((hEligRot g P).mp (hEelig ⟨spatial g P,hp⟩))), zero_apply, zero_apply, map_zero]
  · intro P hP u
    by_cases hp : P ∈ E
    · have hn := (hEneg P).mpr hp
      apply physicalDirectionLift_mate_at L₀ hP
      · rw [hL₀At (-P) hn, hL₀At P hp]
        exact hRadius ⟨-P,hn⟩ ⟨P,hp⟩ (norm_neg P)
      · rw [hL₀At P hp]
        exact (DirectionReal.splice_commutes physicalDirectionMate physicalDirectionMate_involutive _ (I ⟨P,hp⟩)).symm
    · have hn : -P ∉ E := fun hn => hp ((hEneg P).mp hn)
      rw [hLout P hp, hLout (-P) hn, zero_apply, zero_apply, map_zero]
  · exact fun P he => hLout P (fun hp => he (hEelig ⟨P,hp⟩))
  · filter_upwards [hEae] with P hp
    dsimp only
    by_cases he : eligible c M j P
    · let p : E := ⟨P,hp he⟩
      let W := (physicalDirectionRotation P).conjStarAlgEquiv
      have hUndo (T : Space3 → Op IH) : W (physicalDirectionNormalize T P) = T P := by
        change (physicalDirectionRotation P).conjStarAlgEquiv (physicalDirectionNormalize T P) = T P
        rw [← physicalDirectionLift_eq_conj, physicalDirectionLift_normalize]
      have hLP : L P = W (S p) := by
        change physicalDirectionLift L₀ P = W (S p)
        rw [physicalDirectionLift_eq_conj, hL₀At P (hp he)]
      have hAdj (T : Op IH) : W T.adjoint = (W T).adjoint := map_star W.toStarAlgHom T
      have hi : (L P).adjoint * L P = X P := by
        rw [hLP, ← hAdj, ← map_mul, hSi p]
        exact hUndo X
      have hf : L P * (L P).adjoint = Z P := by
        rw [hLP, ← hAdj, ← map_mul, hSf p]
        exact hUndo Z
      have hr : L P * Q P = F P := by
        rw [hLP, ← hUndo Q, ← map_mul, hSr p]
        exact hUndo F
      obtain ⟨hs, ht⟩ := directionSplice_class_support (hCellAt p).trialProjection
        ((physicalAxialAction P).classProjection_isStarProjection (-s) odd)
        (hClassAt p).1 (hClassAt p).2 hi hf
      have hd : R P * (L P * (X P - R P - Q P)) = L P * (X P - R P - Q P) := by
        have hx : W (Xn p) = X P := hUndo X
        have hRes : W (Rn p) = R P := hUndo R
        have hq : W (Qn p) = Q P := hUndo Q
        simpa only [map_mul, map_sub, ← hLP, hx, hRes, hq] using congrArg W (hSd p)
      exact ⟨hi, hf, hr, hs, ht, (fun _ => hCellAt p), hd⟩
    · obtain ⟨hx,hz,hf⟩ := hZero P he
      have hl := hLout P (fun hp => he (hEelig ⟨P,hp⟩))
      simp only [hl, hx, hz, hf, map_zero, mul_zero, zero_mul, he, false_implies, and_self]

end QG.Scalar.Scattering
