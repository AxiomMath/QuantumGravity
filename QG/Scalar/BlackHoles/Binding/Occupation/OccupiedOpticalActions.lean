import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOpticalBand
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation
import QG.Scalar.Geometry.Normalization.Blocks

/-! Physical symmetries of the travelling Fock band and its regrouping. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.OccupiedOpticalActions

open ScalarModel ScalarModel.BH Boson Recognition QG.Canonical.ReleasedColumn
open QG.Scalar.Fields OccupiedOpticalBand
open QG.Witness (pairWith pairTotal)
open QG.Scalar.Records (swapLegs)
open QG.Scalar.Binding (vacancyLorentzRotation vacancyLorentzRotation_inverse_apply)

open private housingSectors housingSectors_expVec
  from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit
open private amplitude_offBand sharpOffBand_projection_expVec
  from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private indicator_amp from QG.Scalar.Fields.Returns.Sharp.SharpReturnOutsideLaw
open private mateLinear mateLinear_continuous from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

variable {c : Constants} (x : Realized c) (j : ℕ)

local notation "mate" => x.θ.boundary.symmetry.mate
local notation "sign" => x.θ.boundary.symmetry.sign

private theorem chart_neg (k : Space3) :
    -k ∈ travelChart c j ↔ k ∈ travelChart c j := by
  simp [travelChart, frequency]

private theorem mate_mask (V : Set Space3) (hV : ∀ k, -k ∈ V ↔ k ∈ V) (f : Amp) :
    realMate (V.indicator f) = V.indicator (realMate f) := by
  funext k a
  by_cases hk : k ∈ V
  · rw [indicator_of_mem hk]
    exact congrArg (fun g : Component → ℂ => conj (g a)) (indicator_of_mem ((hV k).mpr hk) f)
  · rw [indicator_of_notMem hk]
    change conj (V.indicator f (-k) a) = 0
    rw [indicator_of_notMem (fun h => hk ((hV k).mp h)), Pi.zero_apply, map_zero]

private theorem projector_coherent (f : ValidAmp) :
    projector (insert x j) (x.F.expVec f) = x.F.expVec ((travelChart c j).indicator (f : Amp)) := by
  let V := travelChart c j
  let K := sharpOffBand (housingSectors x) Vᶜ
  have hV : MeasurableSet V := chart_measurable j
  let : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  have hP : projector (insert x j) = K.starProjection := by
    change K.subtypeL.comp K.subtypeL.adjoint = K.starProjection
    rw [K.adjoint_subtypeL]
    rfl
  rw [hP, ← housingSectors_expVec x f.property]
  change (sharpOffBand (housingSectors x) Vᶜ).starProjection ((housingSectors x).expVec f) = _
  rw [sharpOffBand_projection_expVec (housingSectors x) hV.compl f.property, compl_compl]
  exact housingSectors_expVec x (indicator_amp hV f.property)

theorem projector_mate (v : x.H.E) :
    mate (projector (insert x j) v) = projector (insert x j) (mate v) := by
  let P := projector (insert x j)
  let M : x.H.E →SL[starRingEnd ℂ] x.H.E :=
    ⟨mateLinear x.θ.boundary.symmetry, mateLinear_continuous x.θ.boundary.symmetry⟩
  have h : M.comp P = P.comp M := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    change mate (projector (insert x j) (x.F.expVec f)) =
      projector (insert x j) (mate (x.F.expVec f))
    rw [projector_coherent x j (⟨f, hf⟩ : ValidAmp),
      x.θ.boundary.symmetry.onMate _ (indicator_amp (chart_measurable j) hf),
      x.θ.boundary.symmetry.onMate f hf,
      projector_coherent x j (⟨realMate f, mate_valid hf⟩ : ValidAmp)]
    exact congrArg x.F.expVec (mate_mask _ (chart_neg (c := c) j) f)
  exact DFunLike.congr_fun h v

theorem mateBand (S : Split x.H x.H x.H)
    (hmate : ∀ u v, mate (S.pair u v) = S.pair (mate u) (mate v)) (v : x.H.E) :
    mate (S.right.pull (projector (insert x j)) v) =
      S.right.pull (projector (insert x j)) (mate v) := by
  let P := S.right.pull (projector (insert x j))
  let M : x.H.E →SL[starRingEnd ℂ] x.H.E :=
    ⟨mateLinear x.θ.boundary.symmetry, mateLinear_continuous x.θ.boundary.symmetry⟩
  have h : M.comp P = P.comp M := by
    apply ContinuousLinearMap.ext_on ((totalSpan _).mp (pairTotal S))
    rintro _ ⟨⟨u, w⟩, rfl⟩
    change mate (S.right.pull (projector (insert x j)) (S.pair u w)) =
      S.right.pull (projector (insert x j)) (mate (S.pair u w))
    rw [S.second, hmate, hmate, S.second, projector_mate x j]
  exact DFunLike.congr_fun h v

def travel (S : Split x.H x.H x.H)
    (hmate : ∀ u v, mate (S.pair u v) = S.pair (mate u) (mate v))
    (E : Split x.H (other x j) x.H) : TravelSplit x j S where
  other := other x j
  band := band x j
  optical := optical x j
  enlarged := E
  insert := insert x j
  bandRange := bandRange x j
  vacuum := vacuum x j
  weyl := weyl x j
  mateBand := mateBand x j S hmate

private theorem regroup_transform (S : Split x.H x.H x.H)
    (hmate : ∀ u v, mate (S.pair u v) = S.pair (mate u) (mate v))
    (E : Split x.H (other x j) x.H)
    (U : Op x.H) (T : Amp →ₗ[ℂ] Amp)
    (hS : ∀ u v, U (S.pair u v) = S.pair (U u) (U v))
    (hE : ∀ u v v', otherInsert x j v' = U (otherInsert x j v) →
      U (E.pair u v) = E.pair (U u) v')
    (hValid : ∀ f, Amplitude f → Amplitude (T f))
    (hAction : ∀ f, Amplitude f → U (x.F.expVec f) = x.F.expVec (T f))
    (hOther : ∀ f, T ((travelChart c j)ᶜ.indicator f) = (travelChart c j)ᶜ.indicator (T f))
    (hBand : ∀ f, T ((travelChart c j).indicator f) = (travelChart c j).indicator (T f))
    (v : x.H.E) :
    (travel x j S hmate E).regroup (U v) = U ((travel x j S hmate E).regroup v) := by
  let R := travel x j S hmate E
  let V := travelChart c j
  have hV : MeasurableSet V := chart_measurable j
  have hprobe (a : x.H.E) (f g : ValidAmp) :
      R.regroup (U (S.pair a ((optical x j).pair (otherCoherent x j f) (bandCoherent x j g)))) =
        U (R.regroup (S.pair a ((optical x j).pair (otherCoherent x j f) (bandCoherent x j g)))) := by
    let f' : ValidAmp := ⟨T f, hValid f f.property⟩
    let g' : ValidAmp := ⟨T g, hValid g g.property⟩
    have hf : Amplitude (Vᶜ.indicator (f : Amp)) := amplitude_offBand hV f.property
    have hg : Amplitude (V.indicator (g : Amp)) := indicator_amp hV g.property
    have hleft : otherInsert x j (otherCoherent x j f') = U (otherInsert x j (otherCoherent x j f)) := by
      rw [otherInsert_coherent, otherInsert_coherent, hAction _ hf, hOther]
    have hright : insert x j (bandCoherent x j g') = U (insert x j (bandCoherent x j g)) := by
      rw [insert_coherent, insert_coherent, hAction _ hg, hBand]
    have hpair : U ((optical x j).pair (otherCoherent x j f) (bandCoherent x j g)) =
        (optical x j).pair (otherCoherent x j f') (bandCoherent x j g') := by
      rw [optical_coherent, optical_coherent, hAction _ (amplitude_add hf hg), map_add, hOther, hBand]
    rw [hS a _, hpair]
    calc
      _ = S.pair (E.pair (U a) (otherCoherent x j f')) (insert x j (bandCoherent x j g')) :=
        R.onPair (U a) (otherCoherent x j f') (bandCoherent x j g')
      _ = S.pair (U (E.pair a (otherCoherent x j f))) (U (insert x j (bandCoherent x j g))) := by
        rw [hE _ _ _ hleft, hright]
      _ = U (S.pair (E.pair a (otherCoherent x j f)) (insert x j (bandCoherent x j g))) :=
        (hS _ _).symm
      _ = _ := congrArg U (R.onPair a (otherCoherent x j f) (bandCoherent x j g)).symm
  let L := R.regroup.toContinuousLinearMap.comp U
  let K := U.comp R.regroup.toContinuousLinearMap
  have hpart (a : x.H.E) : L.comp (pairWith (swapLegs S) a) =
      K.comp (pairWith (swapLegs S) a) := by
    apply onTotal (pairCoherent_total x j)
    rintro ⟨f, g⟩
    exact hprobe a f g
  have h : L = K := onTotal (pairTotal S) fun p => DFunLike.congr_fun (hpart p.1) p.2
  exact DFunLike.congr_fun h v

private theorem sign_mask (V : Set Space3) (f : Amp) :
    signAmp (V.indicator f) = V.indicator (signAmp f) := by
  funext k a
  by_cases hk : k ∈ V <;> simp [hk, signAmp]

theorem regroup_sign (S : Split x.H x.H x.H)
    (hmate : ∀ u v, mate (S.pair u v) = S.pair (mate u) (mate v))
    (E : Split x.H (other x j) x.H)
    (hS : ∀ u v, sign (S.pair u v) = S.pair (sign u) (sign v))
    (hE : ∀ u v v', otherInsert x j v' = sign (otherInsert x j v) →
      sign (E.pair u v) = E.pair (sign u) v') (v : x.H.E) :
    (travel x j S hmate E).regroup (sign v) = sign ((travel x j S hmate E).regroup v) :=
  regroup_transform x j S hmate E (unitaryOp sign) Geometry.signAmpLinear hS hE
    (fun _ => sign_valid) x.θ.boundary.symmetry.onSign (sign_mask _) (sign_mask _) v

private theorem rotation_mask (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (V : Set Space3) (hV : ∀ k, (vacancyLorentzRotation A hA).val.symm k ∈ V ↔ k ∈ V)
    (f : Amp) :
    transformAmp A (V.indicator f) = V.indicator (transformAmp A f) := by
  funext k a
  have hk : (A.L.symm (nullVec k)).2 ∈ V ↔ k ∈ V := by
    rw [vacancyLorentzRotation_inverse_apply A hA]
    exact hV k
  by_cases h : k ∈ V
  · have h' := hk.mpr h
    rcases a with ⟨i, j⟩ | ⟨⟩ <;> simp [transformAmp, h, h']
  · have h' : (A.L.symm (nullVec k)).2 ∉ V := fun h' => h (hk.mp h')
    rcases a with ⟨i, j⟩ | ⟨⟩ <;> simp [transformAmp, h, h']

private theorem rotation_chart (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (k : Space3) :
    (vacancyLorentzRotation A hA).val.symm k ∈ travelChart c j ↔ k ∈ travelChart c j := by
  simp [travelChart, frequency]

theorem regroup_rotation (S : Split x.H x.H x.H)
    (hmate : ∀ u v, mate (S.pair u v) = S.pair (mate u) (mate v))
    (E : Split x.H (other x j) x.H)
    (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hS : ∀ u v, x.F.boost A (S.pair u v) = S.pair (x.F.boost A u) (x.F.boost A v))
    (hE : ∀ u v v', otherInsert x j v' = x.F.boost A (otherInsert x j v) →
      x.F.boost A (E.pair u v) = E.pair (x.F.boost A u) v') (v : x.H.E) :
    (travel x j S hmate E).regroup (x.F.boost A v) =
      x.F.boost A ((travel x j S hmate E).regroup v) :=
  regroup_transform x j S hmate E (unitaryOp (x.F.boost A)) (Geometry.transformAmpLinear A) hS hE
    (fun _ => transform_valid A) (x.F.helicity A)
    (rotation_mask A hA _ (fun k => not_congr (rotation_chart j A hA k)))
    (rotation_mask A hA _ (rotation_chart j A hA)) v

end QG.Scalar.Binding.OccupiedOpticalActions
