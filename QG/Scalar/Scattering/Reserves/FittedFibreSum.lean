import QG.Scalar.Scattering.Reserves.FittedFibreSumBundle
import QG.Scalar.Scattering.Reserves.PhysicalFibrePositiveActions

/-! The class sum on the physical Fock space. The vacuum is sent to zero,
and forward and adjoint actions are retained in the original bundle. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering

open BindingSourceBundle (InternalFibre MomentumBundle)
open BindingInternalRotation (spatial representation)
open BindingSourceFubini (indicatorL2 indicatorL2_ae)
open private extended_adjoint from QG.Scalar.Scattering.Reserves.FittedFibreSumBundle

local notation "K" => internalFibreHilbert

variable {c : Constants} (x : Realized c)

private abbrev positiveInclusion : trialPositive x →ₗᵢ[ℂ] x.H.E :=
  (trialPositive x).subtypeₗᵢ

private abbrev positiveDrop : x.H.E →L[ℂ] trialPositive x :=
  (positiveInclusion x).toContinuousLinearMap.adjoint

private theorem positiveDrop_inclusion (v : trialPositive x) :
    positiveDrop x (v : x.H.E) = v :=
  DFunLike.congr_fun (positiveInclusion x).adjoint_comp_self v

private theorem positiveProjection_eq (v : x.H.E) :
    ((positiveDrop x v : trialPositive x) : x.H.E) = v - x.F.number.P {(0 : ℝ)} v := by
  let N := x.F.number.P {(0 : ℝ)}
  have hN : IsSelfAdjoint N := x.F.number.symm _ (measurableSet_singleton _)
  have hI : N * N = N := by
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  let w : trialPositive x := ⟨v - N v, by
    change N (v - N v) = 0
    rw [map_sub, show N (N v) = N v from DFunLike.congr_fun hI v, sub_self]⟩
  suffices positiveDrop x v = w from congrArg Subtype.val this
  apply ext_inner_left ℂ
  intro u
  let I := (positiveInclusion x).toContinuousLinearMap
  rw [show ⟪u, positiveDrop x v⟫_ℂ = ⟪(u : x.H.E), v⟫_ℂ from I.adjoint_inner_right u v]
  change ⟪(u : x.H.E), v⟫_ℂ = ⟪(u : x.H.E), v - N v⟫_ℂ
  have hu : N (u : x.H.E) = 0 := u.property
  rw [inner_sub_right, ← N.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hN.star_eq,
    hu, inner_zero_left, sub_zero]

private theorem positiveDrop_preserves (S : x.H.E → x.H.E) (s : trialPositive x → trialPositive x)
    (hs : ∀ v, (s v : x.H.E) = S v) (hSurj : Function.Surjective s)
    (φ : ℂ → ℂ) (hInner : ∀ v w, ⟪S v, S w⟫_ℂ = φ ⟪v, w⟫_ℂ) (v : x.H.E) :
    positiveDrop x (S v) = s (positiveDrop x v) := by
  apply ext_inner_left ℂ
  intro u
  obtain ⟨w, rfl⟩ := hSurj u
  let I := (positiveInclusion x).toContinuousLinearMap
  calc
    _ = ⟪S (w : x.H.E), S v⟫_ℂ :=
      (I.adjoint_inner_right (s w) (S v)).trans (congrArg (fun a => ⟪a, S v⟫_ℂ) (hs w))
    _ = φ ⟪(w : x.H.E), v⟫_ℂ := hInner _ _
    _ = φ ⟪w, positiveDrop x v⟫_ℂ := congrArg φ (I.adjoint_inner_right w v).symm
    _ = ⟪s w, s (positiveDrop x v)⟫_ℂ := by
      rw [(trialPositive x).coe_inner (s w), hs w, hs (positiveDrop x v), hInner]
      rfl

private theorem positiveDrop_momentum (D : Set Space3) (hD : MeasurableSet D) (v : x.H.E) :
    positiveDrop x (x.F.charge.P (Prod.snd ⁻¹' D) v) = trialMomentumCut x D hD (positiveDrop x v) := by
  let P := x.F.charge.P (Prod.snd ⁻¹' D)
  let I := (positiveInclusion x).toContinuousLinearMap
  have hP : P.adjoint = P := (x.F.charge.symm _ (measurable_snd hD)).star_eq
  apply ext_inner_left ℂ
  intro u
  calc
    _ = ⟪(u : x.H.E), P v⟫_ℂ := I.adjoint_inner_right u (P v)
    _ = ⟪P (u : x.H.E), v⟫_ℂ := by rw [← P.adjoint_inner_left, hP]
    _ = ⟪trialMomentumCut x D hD u, positiveDrop x v⟫_ℂ :=
      (I.adjoint_inner_right (trialMomentumCut x D hD u) v).symm
    _ = _ := by
      change ⟪P (u : x.H.E), (positiveDrop x v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), P (positiveDrop x v : x.H.E)⟫_ℂ
      rw [← P.adjoint_inner_right, hP]

private theorem physicalRotationLorentz_of_rest (B : Lorentz) (hB : B.L (1, 0) = (1, 0)) :
    physicalRotationLorentz (vacancySpatialRotationMatrix (vacancyLorentzRotation B hB)) = B := by
  let g := vacancySpatialRotationMatrix (vacancyLorentzRotation B hB)
  have h : (physicalRotationLorentz g).L = B.L := by
    ext w : 1
    change (w.1, spatial g w.2) = B.L w
    rw [vacancyLorentzRotation_apply B hB, BindingInternalRotation.spatial_rotationMatrix]
  generalize physicalRotationLorentz g = A at h ⊢
  cases A
  cases B
  cases h
  rfl

section PositiveSymmetry

variable (A : Space3 → Op K) (R : trialPositive x →L[ℂ] trialPositive x)
  (hR : ∀ v, trialPositiveBundle x (R v) =ᵐ[volume] fun P => A P (trialPositiveBundle x v P))

include hR in
private theorem fittedPositive_momentum (D : Set Space3) (hD : MeasurableSet D) (v : trialPositive x) :
    R (trialMomentumCut x D hD v) = trialMomentumCut x D hD (R v) := by
  let C := trialMomentumCut x D hD
  let J := trialPositiveBundle x
  apply J.injective
  apply Lp.ext
  rw [trialPositiveBundle_momentumCut x D hD (R v)]
  have hCv : J (C v) = indicatorL2 hD (J v) := trialPositiveBundle_momentumCut x D hD v
  have h := hR (C v)
  change J (R (C v)) =ᵐ[volume] fun P => A P (J (C v) P) at h
  rw [hCv] at h
  filter_upwards [h, hR v, indicatorL2_ae hD (J v), indicatorL2_ae hD (J (R v))] with P h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₄]
  by_cases hp : P ∈ D
  · simp only [indicator_of_mem hp]
    exact h₂.symm
  · simp only [indicator_of_notMem hp, map_zero]

include hR in
private theorem fittedPositive_sign
    (hSign : ∀ᵐ P ∂volume, ∀ v, A P (internalScalarSign v) = internalScalarSign (A P v))
    (v : trialPositive x) : R (trialPositiveSign x v) = trialPositiveSign x (R v) := by
  let S := trialPositiveSign x
  let J := trialPositiveBundle x
  apply J.injective
  apply Lp.ext
  filter_upwards [hR (S v), hR v, trialPositiveBundle_sign x v, trialPositiveBundle_sign x (R v), hSign]
    with P h₁ h₂ h₃ h₄ h₅
  change J (R (S v)) P = J (S (R v)) P
  rw [h₁, h₄, h₃, h₂, h₅]

include hR in
private theorem fittedPositive_mate
    (hMate : ∀ᵐ P ∂volume, ∀ v, A (-P) (internalFibreMate v) = internalFibreMate (A P v))
    (v : trialPositive x) : R (trialPositiveMate x v) = trialPositiveMate x (R v) := by
  let S := trialPositiveMate x
  let J := trialPositiveBundle x
  let n := (Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving
  apply J.injective
  apply Lp.ext
  filter_upwards [hR (S v), n.ae (hR v), trialPositiveBundle_mate x v,
    trialPositiveBundle_mate x (R v), n.ae hMate] with P h₁ h₂ h₃ h₄ h₅
  change J (R (S v)) P = J (S (R v)) P
  rw [h₁, h₄, h₃]
  change J (R v) (-P) = A (-P) (J v (-P)) at h₂
  rw [h₂]
  simpa only [Function.comp_apply, neg_neg] using h₅ (J v (-P))

include hR in
private theorem fittedPositive_rotation
    (g : VacancySO3)
    (hRot : ∀ᵐ P ∂volume, ∀ v, A (spatial g P) (representation g v) = representation g (A P v))
    (v : trialPositive x) : R (trialPositiveRotation x g v) = trialPositiveRotation x g (R v) := by
  let S := trialPositiveRotation x g
  let J := trialPositiveBundle x
  let q := (spatial g).symm.measurePreserving.quasiMeasurePreserving
  apply J.injective
  apply Lp.ext
  filter_upwards [hR (S v), q.ae (hR v), trialPositiveBundle_rotation x g v,
    trialPositiveBundle_rotation x g (R v), q.ae hRot] with P h₁ h₂ h₃ h₄ h₅
  change J (R (S v)) P = J (S (R v)) P
  rw [h₁, h₄, h₃]
  change J (R v) ((spatial g).symm P) = A ((spatial g).symm P) (J v ((spatial g).symm P)) at h₂
  rw [h₂]
  simpa only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] using h₅ (J v ((spatial g).symm P))

end PositiveSymmetry

set_option maxHeartbeats 1000000 in
/-- Extend the positive Fock operator by zero on the vacuum sector.
The original source and target are recovered as ambient operators. -/
theorem exists_fittedFibreMap_of_field
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    (T U : Op x.H)
    (hTVac : Commute T (x.F.number.P {(0 : ℝ)})) (hUVac : Commute U (x.F.number.P {(0 : ℝ)}))
    (hT0 : T * x.F.number.P {(0 : ℝ)} = 0) (hU0 : U * x.F.number.P {(0 : ℝ)} = 0)
    (X Z A : Space3 → Op K)
    (hT : ∀ w, trialBundleLift x (trialPositiveRestrict x T hTVac) w =ᵐ[volume] fun P => X P (w P))
    (hU : ∀ w, trialBundleLift x (trialPositiveRestrict x U hUVac) w =ᵐ[volume] fun P => Z P (w P))
    (hMeas : ∀ w : Space3 → InternalFibre, Measurable w →
      Measurable (fun P => A P (w P)) ∧ Measurable (fun P => (A P).adjoint (w P)))
    (hNorm : ∀ P v, ‖A P v‖ ≤ ‖v‖ ∧ ‖(A P).adjoint v‖ ≤ ‖v‖)
    (hSpec : ∀ᵐ P ∂volume, (A P).adjoint * A P = X P ∧ A P * (A P).adjoint = Z P)
    (hSign : ∀ᵐ P ∂volume, ∀ v, A P (internalScalarSign v) = internalScalarSign (A P v))
    (hMate : ∀ᵐ P ∂volume, ∀ v, A (-P) (internalFibreMate v) = internalFibreMate (A P v))
    (hRot : ∀ g : VacancySO3, ∀ᵐ P ∂volume, ∀ v,
      A (spatial g P) (representation g v) = representation g (A P v)) :
    ∃ F : Op x.H, F.adjoint * F = T ∧ F * F.adjoint = U ∧
      CellFrame.spatiallyEquivariant x F ∧ F * x.F.number.P {(0 : ℝ)} = 0 ∧
      ∃ (hF : Commute F (x.F.number.P {(0 : ℝ)}))
        (hAdj : Commute F.adjoint (x.F.number.P {(0 : ℝ)})),
        (∀ v, trialPositiveBundle x (trialPositiveRestrict x F hF v) =ᵐ[volume]
          fun P => A P (trialPositiveBundle x v P)) ∧
        (∀ v, trialPositiveBundle x (trialPositiveRestrict x F.adjoint hAdj v) =ᵐ[volume]
          fun P => (A P).adjoint (trialPositiveBundle x v P)) := by
  let Tp := trialPositiveRestrict x T hTVac
  let Up := trialPositiveRestrict x U hUVac
  obtain ⟨R, hRi, hRf, hR, hRadj⟩ := exists_fittedFibrePositiveMap x Tp Up X Z A hT hU hMeas hNorm hSpec
  let I := (positiveInclusion x).toContinuousLinearMap
  let F := I ∘L R ∘L I.adjoint
  have hFadj : F.adjoint = I ∘L R.adjoint ∘L I.adjoint := extended_adjoint (positiveInclusion x) R
  have hTact (v : x.H.E) : T (((positiveDrop x v : trialPositive x) : x.H.E)) = T v := by
    rw [positiveProjection_eq, map_sub, show T (x.F.number.P {(0 : ℝ)} v) = 0 from DFunLike.congr_fun hT0 v, sub_zero]
  have hUact (v : x.H.E) : U (((positiveDrop x v : trialPositive x) : x.H.E)) = U v := by
    rw [positiveProjection_eq, map_sub, show U (x.F.number.P {(0 : ℝ)} v) = 0 from DFunLike.congr_fun hU0 v, sub_zero]
  have hFinit : F.adjoint * F = T := by
    rw [hFadj]
    ext v : 1
    change (R.adjoint (positiveDrop x (R (positiveDrop x v) : x.H.E)) : x.H.E) = T v
    rw [positiveDrop_inclusion]
    exact (congrArg (fun y : trialPositive x => (y : x.H.E)) (DFunLike.congr_fun hRi (positiveDrop x v))).trans (hTact v)
  have hFfinal : F * F.adjoint = U := by
    rw [hFadj]
    ext v : 1
    change (R (positiveDrop x (R.adjoint (positiveDrop x v) : x.H.E)) : x.H.E) = U v
    rw [positiveDrop_inclusion]
    exact (congrArg (fun y : trialPositive x => (y : x.H.E)) (DFunLike.congr_fun hRf (positiveDrop x v))).trans (hUact v)
  let N := x.F.number.P {(0 : ℝ)}
  have hNi : N * N = N := by
    rw [← x.F.number.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
  have hDropN (v : x.H.E) : positiveDrop x (N v) = 0 := by
    apply Subtype.ext
    rw [positiveProjection_eq]
    change N v - N (N v) = 0
    rw [show N (N v) = N v from DFunLike.congr_fun hNi v, sub_self]
  have hFVac (B : trialPositive x →L[ℂ] trialPositive x) :
      (I ∘L B ∘L I.adjoint) * N = 0 ∧ N * (I ∘L B ∘L I.adjoint) = 0 := by
    constructor
    · ext v : 1
      change (B (positiveDrop x (N v)) : x.H.E) = 0
      rw [hDropN, map_zero]
      rfl
    · ext v : 1
      exact (B (positiveDrop x v)).property
  have hFV : Commute F N := (hFVac R).1.trans (hFVac R).2.symm
  have hFAdjV : Commute F.adjoint N := by
    rw [hFadj]
    exact (hFVac R.adjoint).1.trans (hFVac R.adjoint).2.symm
  have hFPos (v : trialPositive x) : trialPositiveRestrict x F hFV v = R v := by
    apply Subtype.ext
    change (R (positiveDrop x (v : x.H.E)) : x.H.E) = (R v : x.H.E)
    rw [positiveDrop_inclusion]
  have hFAdjPos (v : trialPositive x) : trialPositiveRestrict x F.adjoint hFAdjV v = R.adjoint v := by
    apply Subtype.ext
    have hv := DFunLike.congr_fun hFadj (v : x.H.E)
    exact hv.trans (congrArg (fun w => (R.adjoint w : x.H.E)) (positiveDrop_inclusion x v))
  refine ⟨F, hFinit, hFfinal, ?_, (hFVac R).1, hFV, hFAdjV,
    fun v => by rw [hFPos]; exact hR v, fun v => by rw [hFAdjPos]; exact hRadj v⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    ext v : 1
    change (R (positiveDrop x (x.F.charge.P (Prod.snd ⁻¹' D) v)) : x.H.E) =
      (trialMomentumCut x D hD (R (positiveDrop x v)) : x.H.E)
    rw [positiveDrop_momentum x D hD, fittedPositive_momentum x A R hR]
  · intro B hB
    let g := vacancySpatialRotationMatrix (vacancyLorentzRotation B hB)
    rw [← physicalRotationLorentz_of_rest B hB]
    ext v : 1
    let S := x.F.boost (physicalRotationLorentz g)
    have hd := positiveDrop_preserves x S (trialPositiveRotation x g) (fun _ => rfl)
      (trialPositiveRotation_surjective x g) id (fun a b => S.inner_map_map a b) v
    change (R (positiveDrop x (S v)) : x.H.E) =
      (trialPositiveRotation x g (R (positiveDrop x v)) : x.H.E)
    rw [hd, fittedPositive_rotation x A R hR g (hRot g)]
  · ext v : 1
    let S := x.θ.boundary.symmetry.sign
    have hd := positiveDrop_preserves x S (trialPositiveSign x) (fun _ => rfl)
      (trialPositiveSign_surjective x) id (fun a b => S.inner_map_map a b) v
    change (R (positiveDrop x (S v)) : x.H.E) =
      (trialPositiveSign x (R (positiveDrop x v)) : x.H.E)
    rw [hd, fittedPositive_sign x A R hR hSign]
  · intro v
    let S := x.θ.boundary.symmetry
    have hd := positiveDrop_preserves x S.mate (trialPositiveMate x) (fun _ => rfl)
      (trialPositiveMate_surjective x) (starRingEnd ℂ) S.anti v
    change (R (positiveDrop x (S.mate v)) : x.H.E) =
      (trialPositiveMate x (R (positiveDrop x v)) : x.H.E)
    rw [hd, fittedPositive_mate x A R hR hMate]

set_option maxHeartbeats 1000000 in
/-- Assemble the physical classwise partial isometries into one ambient
map and retain its forward and adjoint representatives. -/
theorem exists_fittedFibreMap
    [MeasurableSpace InternalFibre] [BorelSpace InternalFibre]
    (T U : Op x.H)
    (hTVac : Commute T (x.F.number.P {(0 : ℝ)})) (hUVac : Commute U (x.F.number.P {(0 : ℝ)}))
    (hT0 : T * x.F.number.P {(0 : ℝ)} = 0) (hU0 : U * x.F.number.P {(0 : ℝ)} = 0)
    (X Z : Space3 → Op K) (L : ℤ → Bool → Space3 → Op K)
    (hProj : ∀ᵐ P ∂volume, IsStarProjection (X P) ∧ IsStarProjection (Z P))
    (hT : ∀ w, trialBundleLift x (trialPositiveRestrict x T hTVac) w =ᵐ[volume] fun P => X P (w P))
    (hU : ∀ w, trialBundleLift x (trialPositiveRestrict x U hUVac) w =ᵐ[volume] fun P => Z P (w P))
    (hReduce : ∀ᵐ P ∂volume, ∀ s odd,
      let D := (physicalAxialAction P).classProjection (-s) odd
      Commute D (X P) ∧ Commute D (Z P))
    (hMeas : ∀ s odd (w : Space3 → InternalFibre), Measurable w →
      Measurable (fun P => L s odd P (w P)) ∧ Measurable (fun P => (L s odd P).adjoint (w P)))
    (hMate : ∀ s odd (P : Space3), P ≠ 0 → ∀ v : InternalFibre,
      L s odd (-P) (internalFibreMate v) = internalFibreMate (L s odd P v))
    (hRot : ∀ g : VacancySO3, ∀ s odd, ∀ᵐ P ∂volume, ∀ v : InternalFibre,
      L s odd (spatial g P) (representation g v) = representation g (L s odd P v))
    (hL : ∀ᵐ P ∂volume, ∀ s odd,
      let D := (physicalAxialAction P).classProjection (-s) odd
      (L s odd P).adjoint * L s odd P = D * X P ∧
      L s odd P * (L s odd P).adjoint = D * Z P ∧
      L s odd P * D = L s odd P ∧ D * L s odd P = L s odd P) :
    ∃ (F : Op x.H) (A : Space3 → Op K),
      F.adjoint * F = T ∧ F * F.adjoint = U ∧ CellFrame.spatiallyEquivariant x F ∧
      F * x.F.number.P {(0 : ℝ)} = 0 ∧
      (∀ w : Space3 → InternalFibre, Measurable w →
        Measurable (fun P => A P (w P)) ∧ Measurable (fun P => (A P).adjoint (w P))) ∧
      (∀ P v, ‖A P v‖ ≤ ‖v‖ ∧ ‖(A P).adjoint v‖ ≤ ‖v‖) ∧
      (∀ᵐ P ∂volume,
        (∀ v, HasSum (fun i : ℤ × Bool => L i.1 i.2 P v) (A P v) ∧
          HasSum (fun i : ℤ × Bool => (L i.1 i.2 P).adjoint v) ((A P).adjoint v)) ∧
        (A P).adjoint * A P = X P ∧ A P * (A P).adjoint = Z P ∧
        (∀ s odd, let D := (physicalAxialAction P).classProjection (-s) odd
          A P * D = L s odd P ∧ D * A P = L s odd P)) ∧
      ∃ (hF : Commute F (x.F.number.P {(0 : ℝ)}))
        (hAdj : Commute F.adjoint (x.F.number.P {(0 : ℝ)})),
        (∀ v, trialPositiveBundle x (trialPositiveRestrict x F hF v) =ᵐ[volume]
          fun P => A P (trialPositiveBundle x v P)) ∧
        (∀ v, trialPositiveBundle x (trialPositiveRestrict x F.adjoint hAdj v) =ᵐ[volume]
          fun P => (A P).adjoint (trialPositiveBundle x v P)) := by
  obtain ⟨A, hA, hNorm, hSpec, hSign, hMate', hRot'⟩ :=
    exists_measurable_physicalFibrePartialSum X Z L hProj hReduce hMeas hMate hRot hL
  obtain ⟨F, hI, hFinal, hSym, hVac, hF, hAdj, hFrep, hAdjrep⟩ :=
    exists_fittedFibreMap_of_field x T U hTVac hUVac hT0 hU0 X Z A hT hU hA hNorm
      (hSpec.mono fun _ h => ⟨h.2.1, h.2.2.1⟩) hSign hMate' hRot'
  exact ⟨F, A, hI, hFinal, hSym, hVac, hA, hNorm, hSpec, hF, hAdj, hFrep, hAdjrep⟩

end QG.Scalar.Scattering
