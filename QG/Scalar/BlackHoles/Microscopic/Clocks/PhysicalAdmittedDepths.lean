import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalEmissionHeads

/-! Exact admitted projections from the original polygon generators,
paired with the physical 8r depth chain. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Scalar.Binding QG.Canonical QG.Canonical.BindingRanges
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalAdmittedDepths

open QG.Canonical.BH.IdleLaw (Live Table Feed)
open RadialEmissionBank (PhysicalSources FactorInputs physicalLevels physicalLevel_reads)
open private closure_span_pairing_left supported_pairing_zero from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private lowNumber_eq_zero_of_waves level_annihilates_lowNumber from QG.Scalar.BlackHoles.Binding.Vacancies.BindingChainAssembly
open private lowNumber_vacuum from QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalLevels

variable {c : Constants} {x : Realized c} {f : Factors x} {w : Field x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  {T : Table B} {feed : ∀ s : Live B, Feed p (T.atKey s)} {IZ : Iso x.H x.H}
  (copies : ∀ s : Live B, EmissionSpace.Copies p (T.atKey s).initial
    (feed s).bodies.τ (feed s).bodies.C (T.atKey s).d (T.atKey s).polygonShapes IZ)

/-- Use precisely the union of original copy generators at this dyad. -/
def generators (d j : ℕ) : Set x.H.E :=
  {u | ∃ s : Live B, s.val.1 = j ∧ u ∈ (copies s).generators d}

def space (d j : ℕ) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ (generators copies d j)).topologicalClosure

private instance spaceProjection (d j : ℕ) : (space copies d j).HasOrthogonalProjection := by
  let : CompleteSpace (space copies d j) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

def level (d j : ℕ) : Op x.H := (space copies d j).starProjection

theorem level_project (d j : ℕ) : Body.project (level copies d j) :=
  ⟨isSelfAdjoint_starProjection _, Submodule.isIdempotentElem_starProjection _⟩

theorem level_range (d j : ℕ) : (level copies d j).range = space copies d j :=
  Submodule.range_starProjection _

theorem level_fixed_iff (d j : ℕ) (v : x.H.E) :
    level copies d j v = v ↔ v ∈ closure (Submodule.span ℂ (generators copies d j) : Set x.H.E) :=
  Submodule.starProjection_eq_self_iff

theorem level_zero_iff (d j : ℕ) (v : x.H.E) :
    level copies d j v = 0 ↔ ∀ u ∈ generators copies d j, ⟪u, v⟫_ℂ = 0 := by
  rw [level, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  exact ⟨fun h u hu => h u (subset_closure (Submodule.subset_span hu)),
    fun h _ hu => closure_span_pairing_left hu h⟩

private theorem generator_count {d j : ℕ} {u : x.H.E} (hu : u ∈ generators copies d j) :
    QG.Canonical.BodyPlacement.Supported x u (fun n _ _ => 16 ≤ n) := by
  obtain ⟨s, _, _, _, _, _, _, places⟩ := hu
  intro n
  filter_upwards [places.1 n] with k hk σ hσ
  obtain ⟨tt, _, _, _, _, _, _⟩ := hk σ hσ
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective tt tt.injective

theorem level_lowNumber (d j : ℕ) (v : x.H.E) :
    BindingChainAssembly.lowNumber x (level copies d j v) = 0 := by
  have hw : space copies d j ≤ (BindingChainAssembly.lowNumber x).toLinearMap.ker := by
    apply Submodule.topologicalClosure_minimal _ _ (BindingChainAssembly.lowNumber x).isClosed_ker
    apply Submodule.span_le.mpr
    intro u hu
    apply lowNumber_eq_zero_of_waves
    intro n hn
    filter_upwards [generator_count copies hu n] with k hk
    funext σ
    exact not_ne_iff.mp (fun h => (show ¬ 16 ≤ n by omega) (hk σ h))
  exact hw (Submodule.starProjection_apply_mem _ v)

theorem level_vacuum (d j : ℕ) : level copies d j x.F.o = 0 := by
  rw [← lowNumber_vacuum (x := x)]
  exact level_annihilates_lowNumber (level_project copies d j) (level_lowNumber copies d j) _

/-- Both radial banks have only five- and six-particle sectors, whereas
the admitted generators carry their sixteen original clock legs. -/
theorem apart_radial (S : PhysicalSources x) (out : Bool) (d j e k : ℕ) :
    level copies d j * (physicalLevels S out).level e k = 0 := by
  ext v
  change level copies d j ((physicalLevels S out).level e k v) = 0
  apply (level_zero_iff copies d j _).mpr
  intro u hu
  have reads := physicalLevel_reads S out e k v
  have hradial : QG.Canonical.BodyPlacement.Supported x ((physicalLevels S out).level e k v)
      (fun n _ _ => n = 5 ∨ n = 6) := by
    intro n
    by_cases hn : n = 5 ∨ n = 6
    · exact Filter.Eventually.of_forall fun _ _ _ => hn
    · filter_upwards [reads.1 n (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))] with q hq σ hσ
      exact (hσ (congrFun hq σ)).elim
  exact supported_pairing_zero (generator_count copies hu) hradial (fun n _ _ h₁ h₂ => by omega)

private theorem apart_radial_reverse (S : PhysicalSources x) (d j e k : ℕ) :
    (physicalLevels S false).level e k * level copies d j = 0 := by
  simpa only [star_mul, (level_project copies d j).1.star_eq,
    ((physicalLevels S false).projection e k).1.star_eq, star_zero] using
    congrArg star (apart_radial copies S false d j e k)

/-- The supplier tests different dyads and depths on their actual generators. -/
def Apart : Prop := Pairwise (fun a b : ℕ × ℕ =>
  ∀ u ∈ generators copies a.1 a.2, ∀ v ∈ generators copies b.1 b.2, ⟪u, v⟫_ℂ = 0)

theorem level_apart (apart : Apart copies) :
    Pairwise (fun a b : ℕ × ℕ => level copies a.1 a.2 * level copies b.1 b.2 = 0) := by
  intro a b hab
  ext v
  change level copies a.1 a.2 (level copies b.1 b.2 v) = 0
  apply (level_zero_iff copies a.1 a.2 _).mpr
  intro u hu
  have hv : level copies b.1 b.2 v ∈ space copies b.1 b.2 :=
    Submodule.starProjection_apply_mem _ _
  rw [inner_eq_zero_symm]
  exact closure_span_pairing_left hv (fun w hw => inner_eq_zero_symm.mp (apart hab u hu w hw))

/-- The literal depth shift must fill each next admitted closed span. -/
def Transport : Prop := ∀ d j,
  IZ '' (space copies d j : Set x.H.E) = (space copies (d + 1) j : Set x.H.E)

theorem transport_of_spans
    (move : ∀ d j, Submodule.span ℂ (IZ '' generators copies d j) =
      Submodule.span ℂ (generators copies (d + 1) j)) : Transport copies := by
  intro d j
  change _ = closure (Submodule.span ℂ (generators copies (d + 1) j) : Set x.H.E)
  rw [show (space copies d j : Set x.H.E) =
      closure (Submodule.span ℂ (generators copies d j) : Set x.H.E) from rfl,
    ← IZ.isometry.isClosedEmbedding.closure_image_eq]
  apply congrArg closure
  change ((Submodule.span ℂ (generators copies d j)).map IZ.toLinearMap : Set x.H.E) = _
  rw [Submodule.map_span]
  exact congrArg (fun s : Submodule ℂ x.H.E => (s : Set x.H.E)) (move d j)

private def successor (transport : Transport copies) (d j : ℕ) :
    (level copies d j).range ≃ₗᵢ[ℂ] (level copies (d + 1) j).range := by
  let U := IZ.comp (level copies d j).range.subtypeₗᵢ
  let V : (level copies d j).range →ₗᵢ[ℂ] (level copies (d + 1) j).range :=
    { toLinearMap := U.toLinearMap.codRestrict _ fun v => by
        rw [level_range]
        change U v ∈ (space copies (d + 1) j : Set x.H.E)
        rw [← transport]
        exact ⟨v.val, level_range copies d j ▸ v.property, rfl⟩
      norm_map' := U.norm_map }
  apply LinearIsometryEquiv.ofSurjective V
  intro v
  have hv : v.val ∈ IZ '' (space copies d j : Set x.H.E) :=
    (transport d j).symm ▸ (level_range copies (d + 1) j ▸ v.property)
  obtain ⟨u, hu, he⟩ := hv
  exact ⟨⟨u, (level_range copies d j).symm ▸ hu⟩, Subtype.ext he⟩

def admittedLevels (apart : Apart copies) (transport : Transport copies) : ShiftLevels x.H ℕ where
  level := level copies
  projection := level_project copies
  apart := level_apart copies apart
  successor := successor copies transport

variable (S : PhysicalSources x) (apart : Apart copies) (transport : Transport copies)

/-- Keep the original successors on the admitted side and the actual
fixed-radial successors on the defect side. -/
def mixedLevels : ShiftLevels x.H (ℕ × Bool) where
  level d := fun
    | (j, false) => (physicalLevels S false).level d j
    | (j, true) => level copies d j
  projection d := fun
    | (j, false) => (physicalLevels S false).projection d j
    | (j, true) => level_project copies d j
  apart := by
    rintro ⟨d, j, s⟩ ⟨e, k, t⟩ hne
    cases s <;> cases t
    · exact (physicalLevels S false).apart (i := (d, j)) (j := (e, k))
        (fun h => hne (congrArg (fun a : ℕ × ℕ => (a.1, (a.2, false))) h))
    · exact apart_radial_reverse copies S e k d j
    · exact apart_radial copies S false d j e k
    · exact level_apart copies apart (i := (d, j)) (j := (e, k))
        (fun h => hne (congrArg (fun a : ℕ × ℕ => (a.1, (a.2, true))) h))
  successor d := fun
    | (j, false) => (physicalLevels S false).successor d j
    | (j, true) => successor copies transport d j

theorem mixed_shift_on_admitted (d j : ℕ) {v : x.H.E} (hv : v ∈ space copies d j) :
    (mixedLevels copies S apart transport).shift v = IZ v := by
  let u : (level copies d j).range := ⟨v, (level_range copies d j).symm ▸ hv⟩
  exact (mixedLevels copies S apart transport).shift_successor d (j, true) u

private theorem signed_mem_radialRange (s : Live B) (d : ℕ) (z : ScalarModel.BH.IdleLaw.Slot)
    (e : PartnerFrame.Signs) (k : Fin (T.atKey s).packed.n) (reverse : Bool) :
    EmissionRadial.InRange ((copies s).shapes d) (T.atKey s).d z
      (EmissionSpace.signed ((copies s).shapes d) (T.atKey s).d z e k reverse) := by
  let coeff (i : PartnerFrame.Signs × Fin (T.atKey s).packed.n) : ℂ :=
    if i = (e, k) then 1 else 0
  have oneTerm (wave : PartnerFrame.Signs × Fin (T.atKey s).packed.n → ℂ) :
      (∑ i, coeff i * wave i) = wave (e, k) := by
    rw [Finset.sum_eq_single (e, k)]
    · simp [coeff]
    · intro i _ hi
      simp [coeff, hi]
    · simp
  cases reverse
  · refine ⟨coeff, 0, Filter.Eventually.of_forall fun ζ =>
      Filter.Eventually.of_forall fun y => ?_⟩
    simp only [EmissionSpace.signed, Bool.false_eq_true, ite_false, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    exact (oneTerm (fun i => EmissionRadial.slotWave ((copies s).shapes d)
      (T.atKey s).d z i.1 i.2 ζ y)).symm
  · refine ⟨0, coeff, Filter.Eventually.of_forall fun ζ =>
      Filter.Eventually.of_forall fun y => ?_⟩
    simp only [EmissionSpace.signed, ite_true, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    exact (oneTerm (fun i => (T.atKey s).polygonChart.timeReverse (EmissionRadial.slotWave
      ((copies s).shapes d) (T.atKey s).d z i.1 i.2 ζ) y)).symm

/-- The assembled mixed shift acts as the original polygon step on every
elementary placed signed wave, so the same copies supply the eventual link. -/
def copiesForMixedShift (s : Live B) :
    EmissionSpace.Copies p (T.atKey s).initial (feed s).bodies.τ (feed s).bodies.C
      (T.atKey s).d (T.atKey s).polygonShapes (mixedLevels copies S apart transport).shift where
  shapes := (copies s).shapes
  original := (copies s).original
  colours := (copies s).colours
  disjoint := (copies s).disjoint
  support := (copies s).support
  complete := (copies s).complete
  step F hF d z e k reverse v placed := by
    have member : v ∈ space copies d s.val.1 := subset_closure (Submodule.subset_span
      ⟨s, rfl, F, hF, z, _, signed_mem_radialRange copies s d z e k reverse, placed⟩)
    rw [mixed_shift_on_admitted copies S apart transport d s.val.1 member]
    exact (copies s).step F hF d z e k reverse v placed

theorem copiesForMixedShift_generators (s : Live B) (d : ℕ) :
    (copiesForMixedShift copies S apart transport s).generators d = (copies s).generators d := rfl

/-- Test each physical action on the exact projector and on the original
successor restricted to that projector's range. -/
theorem admitted_local (A : x.H.E → x.H.E)
    (commute : ∀ d j, Function.Commute (level copies d j) A)
    (step : ∀ d j u, u ∈ space copies d j → IZ (A u) = A (IZ u)) :
    (admittedLevels copies apart transport).LocalIntertwining A := by
  intro d j v
  refine ⟨commute d j v, ?_⟩
  change IZ (level copies d j (A v)) = A (IZ (level copies d j v))
  rw [commute d j v]
  exact step d j _ (Submodule.starProjection_apply_mem _ _)

private theorem mixed_local (A : x.H.E → x.H.E)
    (admitted : (admittedLevels copies apart transport).LocalIntertwining A)
    (radial : (physicalLevels S false).LocalIntertwining A) :
    (mixedLevels copies S apart transport).LocalIntertwining A := by
  rintro d ⟨j, side⟩ v
  cases side
  · exact radial d j v
  · exact admitted d j v

/-- The radial side already has its physical action laws. Only the
admitted projected successors and their own projectors need them. -/
theorem mixed_actions
    (momentum : ∀ U : Set Space3, MeasurableSet U → (admittedLevels copies apart transport).LocalIntertwining
      (x.F.charge.P (Prod.snd ⁻¹' U)))
    (sign : (admittedLevels copies apart transport).LocalIntertwining x.θ.boundary.symmetry.sign)
    (mate : (admittedLevels copies apart transport).LocalIntertwining x.θ.boundary.symmetry.mate)
    (rotation : ∀ L : Lorentz, L.L (1, 0) = (1, 0) →
      (admittedLevels copies apart transport).LocalIntertwining (x.F.boost L)) :
    (mixedLevels copies S apart transport).PhysicalIntertwining where
  vacuum d := fun
    | (j, false) => (RadialEmissionBank.physicalIntertwining S false).vacuum d j
    | (j, true) => level_vacuum copies d j
  momentum U hU := mixed_local copies S apart transport _ (momentum U hU)
    ((RadialEmissionBank.physicalIntertwining S false).momentum U hU)
  sign := mixed_local copies S apart transport _ sign (RadialEmissionBank.physicalIntertwining S false).sign
  mate := mixed_local copies S apart transport _ mate (RadialEmissionBank.physicalIntertwining S false).mate
  rotation L hL := mixed_local copies S apart transport _ (rotation L hL)
    ((RadialEmissionBank.physicalIntertwining S false).rotation L hL)

/-- The constructed admitted side supplies the exact enclosure required
by the second-column geometry, before building the eventual link. -/
def admittedEnclosure {E : FactorInputs S}
    (source : E.source = mixedLevels copies S apart transport) :
    OpeningOccupiedRestrictions.AdmittedEnclosure E :=
  OpeningOccupiedRestrictions.admittedEnclosureOfCopies T feed IZ copies fun d j v => by
    rw [source]
    exact level_fixed_iff copies d j v

end QG.Scalar.Microscopic.PhysicalAdmittedDepths
