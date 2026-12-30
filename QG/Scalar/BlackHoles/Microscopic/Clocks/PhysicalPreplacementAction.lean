import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedRead
import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFeedBeforePlacement

/-! Assemble the original polygon placements on the released spectrum
before choosing the emission factor and its installed placement. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalPreplacementAction

set_option maxHeartbeats 1000000

open QG.Canonical.BH.IdleLaw (Live Table Feed PolygonRead Placement Chart activeKey activated places)
open OpeningInactiveStore (ReleasedRead)
open PhysicalFrozenChart (frozenInputProjection frozenInputProjection_project)
open PhysicalEmissionAction (keyEvent)
open private keyEvent_measurable keyEvents_disjoint spectral_empty spectral_hasSum
  spectral_projection live_countable orthogonalFixedRanges projection_norm_le
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalEmissionAction
open private resolution_positive from QG.Scalar.BlackHoles.Microscopic.Clocks.ReleasedOpeningInstallation
open private clockProjection_mul from QG.Scalar.BlackHoles.Microscopic.Clocks.ClockHalves
open private positive_eq from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalFrozenFeedLaws

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {a : QG.Canonical.BH.Inputs B}
  (reads : ∀ j (hj : B.clock.s.floor ≤ j), ReleasedRead a hj)

private abbrev σ (j : ℕ) := OpeningInstallation.resolution reads j
local notation "P₊" => signedLateProjection B true

/-- The physical slice defined by the released spectrum alone. -/
def keyProjection (j : ℕ) (s : Live B) : Op x.H := (σ reads j).P (keyEvent s) * P₊ j

theorem keyProjection_self (s : Live B) :
    keyProjection reads s.val.1 s = frozenInputProjection reads s := rfl

theorem keyProjection_zero {j : ℕ} (s : Live B) (hne : j ≠ s.val.1) :
    keyProjection reads j s = 0 := by
  ext v
  change (σ reads j).P (keyEvent s) (P₊ j v) = 0
  let law := (σ reads j).law (P₊ j v)
  have hmeas : ∀ᵐ q ∂law, q ∉ keyEvent s := by
    filter_upwards [OpeningInstallation.resolution_labels reads j (P₊ j v)] with q hq
    rintro ⟨hq', _⟩
    exact hne (hq.symm.trans (congrArg Prod.fst (Set.mem_singleton_iff.mp hq')))
  have hnull : law (keyEvent s) = 0 := by
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hmeas
  have hmass := (σ reads j).mass (P₊ j v) (keyEvent s) (keyEvent_measurable s)
  rw [measureReal_def, hnull, ENNReal.toReal_zero, eq_comm,
    pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0), norm_eq_zero] at hmass
  exact hmass

private theorem keyProjection_project (j : ℕ) (s : Live B) :
    Body.project (keyProjection reads j s) :=
  clockProjection_mul (spectral_projection _ (keyEvent_measurable s))
    (signedLateProjection_project B true j)
    (resolution_positive reads j (keyEvent_measurable s)).symm

private theorem keyProjection_apart (j : ℕ) :
    Pairwise (fun (s t : Live B) => keyProjection reads j s * keyProjection reads j t = 0) := by
  intro s t h
  let E := (σ reads j).P (keyEvent s)
  let G := (σ reads j).P (keyEvent t)
  have hEG : E * G = 0 := by
    change (σ reads j).P (keyEvent s) * (σ reads j).P (keyEvent t) = _
    rw [← (σ reads j).inter _ _ (keyEvent_measurable s) (keyEvent_measurable t),
      Set.disjoint_iff_inter_eq_empty.mp (keyEvents_disjoint h), spectral_empty]
  change (E * P₊ j) * (G * P₊ j) = 0
  calc
    _ = (E * G) * (P₊ j * P₊ j) := by
      rw [mul_assoc E, ← mul_assoc (P₊ j),
        (resolution_positive reads j (keyEvent_measurable t)).eq, mul_assoc G, ← mul_assoc E]
    _ = 0 := by rw [hEG, zero_mul]

private def liveProjection (j : ℕ) : Op x.H :=
  (σ reads j).P (⋃ s : Live B, keyEvent s) * P₊ j

private theorem key_norm_sq_hasSum (j : ℕ) (v : x.H.E) :
    HasSum (fun s : Live B => ‖keyProjection reads j s v‖ ^ 2)
      (‖liveProjection reads j v‖ ^ 2) := by
  let : Countable (Live B) := live_countable
  let u (s : Live B) : (keyProjection reads j s).range :=
    ⟨keyProjection reads j s v, ⟨v, rfl⟩⟩
  have hF := orthogonalFixedRanges (keyProjection reads j) (keyProjection_project reads j)
    (keyProjection_apart reads j)
  have h : HasSum (fun s => keyProjection reads j s v) (liveProjection reads j v) :=
    spectral_hasSum (σ reads j) keyEvent keyEvent_measurable keyEvents_disjoint (P₊ j v)
  have hs := (hF.summable_iff_norm_sq_summable u).mp h.summable
  change HasSum (fun s => ‖u s‖ ^ 2) _
  rw [tendsto_nhds_unique_of_forall (h.norm.pow 2) hs.hasSum (fun I => hF.norm_sum u I)]
  exact hs.hasSum

private theorem liveProjection_norm_le (j : ℕ) (v : x.H.E) :
    ‖liveProjection reads j v‖ ≤ ‖v‖ := by
  let : Countable (Live B) := live_countable
  exact (projection_norm_le ((σ reads j).P _) (spectral_projection _
    (MeasurableSet.iUnion (fun s : Live B => keyEvent_measurable s))) (P₊ j v)).trans
    (projection_norm_le _ (signedLateProjection_project B true j) v)

variable {b : Radius} {p : Body.Calibration b} {T : Table B}
  {feed : ∀ s : Live B, Feed p (T.atKey s)} {IZ : Iso x.H x.H}
  (copies : ∀ s : Live B, QG.Canonical.EmissionSpace.Copies p (T.atKey s).initial
    (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ)
  (image : ∀ s : Live B, PolygonRead (T.atKey s))

/-- A physical slot placement needs to read only its own original key.
The contraction bound includes the entire positive multiplicity there. -/
structure SlicePlacements where
  put : Live B → Op x.H
  contract : ∀ s u, frozenInputProjection reads s u = u → ‖put s u‖ ≤ ‖u‖
  read : ∀ s u, frozenInputProjection reads s u = u →
    places (feed s) (image s) u (put s u)
  admitted : ∀ s u, frozenInputProjection reads s u = u →
    put s u ∈ PhysicalAdmittedDepths.space copies 0 s.val.1

variable {reads copies image} (K : SlicePlacements reads copies image)
  (apart : Pairwise fun s t => (image s).focus * (image t).focus = 0)

private theorem projected_on_own_slice (j : ℕ) (s : Live B) (v : x.H.E) :
    frozenInputProjection reads s (keyProjection reads j s v) = keyProjection reads j s v := by
  by_cases hj : j = s.val.1
  · rw [hj, keyProjection_self]
    exact DFunLike.congr_fun (frozenInputProjection_project reads s).isIdempotentElem.eq v
  · rw [keyProjection_zero reads s hj, zero_apply, map_zero]

def output (j : ℕ) (s : Live B) : Op x.H := K.put s * keyProjection reads j s

theorem output_places (j : ℕ) (s : Live B) (v : x.H.E) :
    places (feed s) (image s) (keyProjection reads j s v) (output K j s v) :=
  K.read s _ (projected_on_own_slice j s v)

private theorem output_mem (j : ℕ) (s : Live B) (v : x.H.E) :
    output K j s v ∈ PhysicalAdmittedDepths.space copies 0 j := by
  by_cases hj : j = s.val.1
  · rw [hj]
    exact K.admitted s _ (projected_on_own_slice s.val.1 s v)
  · rw [output, keyProjection_zero reads s hj, mul_zero, zero_apply]
    exact (PhysicalAdmittedDepths.space copies 0 j).zero_mem

private theorem output_norm_le (j : ℕ) (s : Live B) (v : x.H.E) :
    ‖output K j s v‖ ≤ ‖keyProjection reads j s v‖ :=
  K.contract s _ (projected_on_own_slice j s v)

include apart in
theorem output_hasSum (j : ℕ) (v : x.H.E) :
    HasSum (fun s => output K j s v) (∑' s, output K j s v) ∧
      ‖∑' s, output K j s v‖ ^ 2 = ∑' s, ‖output K j s v‖ ^ 2 := by
  let y (s : Live B) : (image s).focus.range :=
    ⟨output K j s v, ⟨output K j s v, (output_places K j s v).1⟩⟩
  have hF := orthogonalFixedRanges (fun s => (image s).focus)
    (fun s => (image s).projection) apart
  have hs : Summable (fun s => ‖output K j s v‖ ^ 2) :=
    (key_norm_sq_hasSum reads j v).summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun s => pow_le_pow_left₀ (norm_nonneg _) (output_norm_le K j s v) 2)
  have hU : Summable (fun s => output K j s v) :=
    (hF.summable_iff_norm_sq_summable y).mpr hs
  exact ⟨hU.hasSum, tendsto_nhds_unique_of_forall (hU.hasSum.norm.pow 2) hs.hasSum
    (fun I => hF.norm_sum y I)⟩

include apart in
private theorem output_sum_norm_le (j : ℕ) (v : x.H.E) :
    ‖∑' s, output K j s v‖ ≤ ‖v‖ := by
  have hs := output_hasSum K apart j v
  have hi := key_norm_sq_hasSum reads j v
  have hterm (s : Live B) : ‖output K j s v‖ ^ 2 ≤ ‖keyProjection reads j s v‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (output_norm_le K j s v) 2
  have ho := hi.summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_).trans
    (liveProjection_norm_le reads j v)
  rw [hs.2, ← hi.tsum_eq]
  exact ho.tsum_le_tsum hterm hi.summable

/-- The sum of the actual physical placements supplies the positive half
of the admitted read on the full original late projection. -/
def positiveRead : PhysicalAdmittedRead.PositiveRead copies where
  operator j :=
    LinearMap.mkContinuous
      { toFun := fun v => ∑' s, output K j s v
        map_add' := fun v w => by
          have h := ((output_hasSum K apart j v).1.add (output_hasSum K apart j w).1).congr_fun
            (fun s => (output K j s).map_add v w)
          exact (output_hasSum K apart j (v + w)).1.unique h
        map_smul' := fun a v => by
          have h := ((output_hasSum K apart j v).1.const_smul a).congr_fun
            (fun s => (output K j s).map_smul a v)
          exact (output_hasSum K apart j (a • v)).1.unique h }
      1 (fun v => by rw [one_mul]; exact output_sum_norm_le K apart j v)
  contract j v _ := output_sum_norm_le K apart j v
  read j v := ⟨fun s => output K j s (P₊ j v), (output_hasSum K apart j (P₊ j v)).1,
    fun s => output_mem K j s (P₊ j v)⟩

/-- An installation using the released spectrum and the same signed
operator has the canonical action on every original live key, with
zero output on keys of other dyads. -/
theorem actionLaw_of_signed {Y : Body.Assignment f p} {D : Placement Y T} {L : Chart D}
    (A : QG.Canonical.OpeningAngle.Data a (activeKey B) (activated B T)
      L.positive D.cosine D.sine D.sigma)
    (sameSpectrum : D.sigma = OpeningInstallation.resolution reads)
    (sameAction : D.A = PhysicalAdmittedRead.signed (positiveRead K apart)) :
    PhysicalEmissionAction.ActionLaw D L feed image := by
  intro j v hv
  have hpos : P₊ j v = v := by rw [← positive_eq A]; exact hv
  refine ⟨fun s => output K j s v, ?_, fun s => ?_⟩
  · rw [sameAction, PhysicalAdmittedRead.signed_on_positive _ j v hpos]
    exact (output_hasSum K apart j v).1
  · have hQ : (D.sigma j).P (keyEvent s) v = keyProjection reads j s v := by
      rw [sameSpectrum]
      change _ = (σ reads j).P (keyEvent s) (P₊ j v)
      rw [hpos]
    rw [hQ]
    exact output_places K j s v

end QG.Scalar.Microscopic.PhysicalPreplacementAction
