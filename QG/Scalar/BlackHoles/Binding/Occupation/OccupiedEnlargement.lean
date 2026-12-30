import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOpticalActions
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedResidualSplit
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedChartTiles

/-! The spatial Fock factor absorbs the full optical complement.
The travelling field remains on its actual momenta. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition QG.Witness
open QG.Canonical.ReleasedColumn (TravelSplit travelChart)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.OccupiedEnlargement

open OccupiedOpticalBand (other otherInsert otherCoherent otherInsert_coherent
  otherCoherent_total chart_measurable)
open OccupiedResidualSplit (residual)
open OccupiedChartTiles (tiles)
open QG.Scalar.Records (transportSplit)
open private coherent_inner coherent_ext coherent_total from QG.Scalar.BlackHoles.Binding.Receipts.ReservedRegister
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

set_option maxHeartbeats 1000000

variable {c : Constants} (x : Realized c) (j : ℕ)

local notation "D" => (tiles c j)
local notation "I" => (otherInsert x j)
local notation "S" => (residual x)

private def column (f : ValidAmp) : (other x j).E :=
  otherCoherent x j ⟨(D).move f, (D).valid f.property⟩

private theorem column_insert (f : ValidAmp) : I (column x j f) = x.F.expVec ((D).move f) := by
  rw [column, otherInsert_coherent]
  have h := (D).valid f.property
  apply coherent_ext x (amplitude_offBand (chart_measurable j) h) h
  filter_upwards [(D).supported f] with k hk
  by_cases he : k ∈ (travelChart c j)ᶜ
  · exact indicator_of_mem he _
  · exact (indicator_of_notMem he _).trans (hk he).symm

private theorem total : Total (column x j) := by
  rw [totalSpan]
  apply ((totalSpan _).mp (otherCoherent_total x j)).mono
  apply Submodule.span_mono
  rintro _ ⟨f,rfl⟩
  let g : ValidAmp := ⟨(D).back f, (D).back_valid f.property⟩
  refine ⟨g, (I).injective ?_⟩
  rw [column_insert, otherInsert_coherent]
  exact coherent_ext x ((D).valid g.property) (amplitude_offBand (chart_measurable j) f.property)
    ((D).move_back f)

private theorem onto :
    ∃ U : Unitary x.H (other x j), ∀ f : ValidAmp, U (x.F.expVec f) = column x j f := by
  let _ : CompleteSpace (other x j).E := (other x j).complete
  refine totalEquiv (coherent_total x) (total x j) (Matrix.ext fun f g => ?_)
  rw [Matrix.gram_apply, Matrix.gram_apply, ← (I).inner_map_map (column x j f) (column x j g),
    column_insert, column_insert, coherent_inner x f.property g.property,
    coherent_inner x ((D).valid f.property) ((D).valid g.property), (D).pair f.property g.property]

/-- The full Fock space onto the physical complement by shifting only
the forward dilation orbit of the chart. -/
def complement : Unitary x.H (other x j) := (onto x j).choose

local notation "U" => (complement x j)

theorem complement_coherent {f : Amp} (hf : Amplitude f) :
    I (U (x.F.expVec f)) = x.F.expVec ((D).move f) := by
  exact (congrArg (otherInsert x j) ((onto x j).choose_spec ⟨f,hf⟩)).trans
    (column_insert x j ⟨f,hf⟩)

private theorem complement_action (A : Unitary x.H x.H) (T : Amp → Amp)
    (hT : ∀ f, Amplitude f → Amplitude (T f))
    (hA : ∀ f, Amplitude f → A (x.F.expVec f) = x.F.expVec (T f))
    (hmove : ∀ f, T ((D).move f) = (D).move (T f)) (v : x.H.E) :
    I (U (A v)) = A (I (U v)) := by
  let Z := (I).toContinuousLinearMap.comp (U).toLinearIsometry.toContinuousLinearMap
  have h : Z.comp (unitaryOp A) = (unitaryOp A).comp Z := by
    apply onTotal (coherent_total x)
    intro f
    change I (U (A (x.F.expVec f))) = A (I (U (x.F.expVec f)))
    rw [hA _ f.property, complement_coherent x j (hT _ f.property),
      complement_coherent x j f.property, hA _ ((D).valid f.property), hmove]
  exact DFunLike.congr_fun h v

private theorem exists_enlarged :
    ∃ E : Split x.H (other x j) x.H, ∀ u v, E.pair u (U v) = (S).pair u v := by
  obtain ⟨K, ⟨J⟩⟩ := hasSplit x.H (other x j)
  have ht : Total (fun p : x.H.E × x.H.E => J.pair p.1 (U p.2)) := by
    rw [totalSpan]
    apply ((totalSpan _).mp (pairTotal J)).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨u,v⟩,rfl⟩
    exact ⟨(u,(U).symm v), congrArg (J.pair u) ((U).apply_symm_apply v)⟩
  obtain ⟨Z,hZ⟩ := totalEquiv (pairTotal S) ht (Matrix.ext fun p q => by
    rw [Matrix.gram_apply, Matrix.gram_apply, (S).inner, J.inner, (U).inner_map_map])
  exact ⟨transportSplit J Z, fun u v => Z.symm_apply_eq.mpr (hZ (u,v)).symm⟩

def enlarged : Split x.H (other x j) x.H := (exists_enlarged x j).choose

theorem enlarged_pair (u v : x.H.E) :
    (enlarged x j).pair u (U v) = (S).pair u v :=
  (exists_enlarged x j).choose_spec u v

private theorem enlarged_action (A : Unitary x.H x.H)
    (hS : ∀ u v, A ((S).pair u v) = (S).pair (A u) (A v))
    (hU : ∀ y, I (U (A y)) = A (I (U y))) (u : x.H.E) (v v' : (other x j).E)
    (h : I v' = A (I v)) :
    A ((enlarged x j).pair u v) = (enlarged x j).pair (A u) v' := by
  obtain ⟨w,rfl⟩ := (U).surjective v
  rw [show v' = U (A w) from (I).injective (h.trans (hU w).symm),
    enlarged_pair, enlarged_pair, hS]

/-- The canonical change of coordinates, with both tensor splits and
the chart-band insertion constructed on the original field. -/
def travel : TravelSplit x j S :=
  OccupiedOpticalActions.travel x j S (OccupiedResidualSplit.mate x) (enlarged x j)

theorem regroup_sign (v : x.H.E) :
    (travel x j).regroup (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign ((travel x j).regroup v) :=
  OccupiedOpticalActions.regroup_sign x j S (OccupiedResidualSplit.mate x) (enlarged x j)
    (OccupiedResidualSplit.sign x)
    (enlarged_action x j _ (OccupiedResidualSplit.sign x)
      (complement_action x j _ signAmp (fun _ => sign_valid) x.θ.boundary.symmetry.onSign (D).sign)) v

theorem regroup_rotation (A : Lorentz) (hA : A.L (1,0) = (1,0)) (v : x.H.E) :
    (travel x j).regroup (x.F.boost A v) = x.F.boost A ((travel x j).regroup v) :=
  OccupiedOpticalActions.regroup_rotation x j S (OccupiedResidualSplit.mate x) (enlarged x j)
    A hA (OccupiedResidualSplit.rotate x A hA)
    (enlarged_action x j _ (OccupiedResidualSplit.rotate x A hA)
      (complement_action x j _ (transformAmp A) (fun _ => transform_valid A)
        (x.F.helicity A) (fun f => (D).rotate f A hA))) v

end QG.Scalar.Binding.OccupiedEnlargement
