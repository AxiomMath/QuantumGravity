import QG.Scalar.BlackHoles.Evaporation.Observations.SlotNumberRead
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Boson.Irreducible

/-! The normal Weyl algebra of a literal slot on the original Fock carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace Topology ComplexConjugate
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Mesh Bin wave spacing)
open QG.Boson QG.Recognition QG.Witness QG.Scalar.Records QG.Scalar.Microscopic

namespace QG.Scalar.Evaporation.SortedSlotAlgebra

open private visitRemainder remainderCoherent remainderCoherent_total pairAmp_portSum_left
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private ray_positive_coeff_zero from QG.Boson.Irreducible

section Tensor

variable {H K L : Hilbert} (J : Split H K L)

private theorem coherentPair_total {ι κ : Type} {u : ι → H.E} {v : κ → K.E}
    (hu : Total u) (hv : Total v) : Total (fun p : ι × κ => J.pair (u p.1) (v p.2)) := by
  rw [totalSpan]
  let S := Submodule.span ℂ (Set.range fun p : ι × κ => J.pair (u p.1) (v p.2))
  have extend {A : Hilbert} {α : Type} {d : α → A.E} (hd : Total d)
      (T : Between A L) (h : ∀ i, T (d i) ∈ S.topologicalClosure) (a : A.E) :
      T a ∈ S.topologicalClosure := by
    have hm : Submodule.span ℂ (Set.range d) ≤ S.topologicalClosure.comap T.toLinearMap :=
      Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    exact closure_minimal hm (S.isClosed_topologicalClosure.preimage T.continuous)
      ((totalSpan _).mp hd a)
  apply Dense.of_closure
  apply J.full.mono
  change Submodule.span ℂ {w | ∃ x y, w = J.pair x y} ≤ S.topologicalClosure
  apply Submodule.span_le.mpr
  rintro _ ⟨a, b, rfl⟩
  refine extend hv (pairWith (swapLegs J) a) (fun j => ?_) b
  exact extend hu (pairWith J (v j))
    (fun i => S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (i, j)))) a

private def slice (T : Op L) (u v : K.E) : Op H :=
  (pairWith J u).adjoint.comp (T.comp (pairWith J v))

private theorem pairWith_left_adjoint (U : Op H) (u : K.E) (w : L.E) :
    (pairWith J u).adjoint (J.left.pull U w) = U ((pairWith J u).adjoint w) := by
  have he : (pairWith J u).adjoint.comp (J.left.pull U) = U.comp (pairWith J u).adjoint := by
    apply onTotal (pairTotal J)
    rintro ⟨a, b⟩
    simp only [ContinuousLinearMap.comp_apply, J.first, pairWith_adjoint, map_smul]
  exact DFunLike.congr_fun he w

private theorem slice_left (T : Op L) (U : Op H) (u v : K.E) :
    slice J (J.left.pull U * T) u v = U * slice J T u v := by
  apply ContinuousLinearMap.ext
  intro w
  exact pairWith_left_adjoint J U u (T (J.pair w v))

private theorem slice_right (T : Op L) (U : Op H) (u v : K.E) :
    slice J (T * J.left.pull U) u v = slice J T u v * U := by
  apply ContinuousLinearMap.ext
  intro w
  change (pairWith J u).adjoint (T (J.left.pull U (J.pair w v))) =
    (pairWith J u).adjoint (T (J.pair (U w) v))
  rw [J.first]

private theorem eq_of_slices {A B : Op L} (h : ∀ u v, slice J A u v = slice J B u v) : A = B := by
  apply onTotal (pairTotal J)
  rintro ⟨a, v⟩
  apply eqByTotal (pairTotal J)
  rintro ⟨b, u⟩
  calc
    _ = ⟪b, slice J A u v a⟫_ℂ := ((pairWith J u).adjoint_inner_right b _).symm
    _ = ⟪b, slice J B u v a⟫_ℂ := by rw [h]
    _ = _ := (pairWith J u).adjoint_inner_right b _

private theorem generated_split {ι : Type} (V : ι → Op H) (η : K.E) (hη : ‖η‖ = 1)
    (hirred : ∀ A : Op H, (∀ i, Commute A (V i)) → ∃ a : ℂ, ∀ x, A x = a • x) :
    generated (Set.range fun i => J.left.pull (V i)) = Set.range J.left.pull := by
  ext T
  constructor
  · intro hT
    refine ⟨_, left_of_commute J η hη T ?_⟩
    intro U
    apply hT
    rintro _ (⟨j, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
    · exact (split_commute J _ _).symm
    · dsimp only
      rw [← pullAdjoint]
      exact (split_commute J _ _).symm
  · rintro ⟨U, rfl⟩ T hT
    have hc (j : ι) : Commute T (J.left.pull (V j)) :=
      hT _ (Or.inl (Set.mem_range_self j))
    apply eq_of_slices J
    intro u v
    rw [slice_left, slice_right]
    have hh (j : ι) : Commute (slice J T u v) (V j) := by
      change slice J T u v * V j = V j * slice J T u v
      rw [← slice_right, ← slice_left, (hc j).eq]
    obtain ⟨a, ha⟩ := hirred _ hh
    apply ContinuousLinearMap.ext
    intro x
    change U (slice J T u v x) = slice J T u v (U x)
    rw [ha, map_smul, ha]

end Tensor

section Modes

variable {H : Hilbert} {ι : Type} (S : Sectors H) (e : ι → Amp)

private def slotSpan : Submodule ℂ H.E :=
  (Submodule.span ℂ (Set.range fun z : ι →₀ ℂ => S.expVec (portSum e z))).topologicalClosure

private instance slotSpan_complete : CompleteSpace (slotSpan S e) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The Fock factor of the selected physical one-particle slot modes. -/
abbrev slotFock : Hilbert where
  E := slotSpan S e
  complete := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The Fock factor of one-particle amplitudes orthogonal to all selected modes. -/
abbrev complementFock : Hilbert := visitRemainder e S

private def slotCoherent (z : ι →₀ ℂ) : (slotFock S e).E :=
  ⟨S.expVec (portSum e z), Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self z))⟩

private theorem slotCoherent_total : Total (slotCoherent S e) := by
  rw [totalSpan]
  intro v
  rw [closure_subtype]
  change (v : H.E) ∈ closure ((slotSpan S e).subtype ''
    (Submodule.span ℂ (Set.range (slotCoherent S e)) : Set (slotSpan S e)))
  rw [← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
  exact v.2

variable (he : ∀ i, Amplitude (e i))

include he in
private theorem orthogonal_portSum (z : ι →₀ ℂ) (r : RemainderAmplitude e) :
    pairAmp (portSum e z) r.val.val = 0 := by
  rw [pairAmp_portSum_left e he z r.val.property]
  simp only [r.property, mul_zero, Finset.sum_const_zero]

include he in
private theorem slotSplit_exists :
    ∃ J : Split (slotFock S e) (complementFock S e) H,
      ∀ z r, J.pair (slotCoherent S e z) (remainderCoherent e S r) =
        physicalCoherent e S (z, r) := by
  obtain ⟨K, ⟨D⟩⟩ := hasSplit (slotFock S e) (complementFock S e)
  have hD := coherentPair_total D (slotCoherent_total S e) (remainderCoherent_total e S)
  have hphys := physicalCoherent_total e he S
  obtain ⟨U, hU⟩ := totalEquiv hphys hD (by
    ext ⟨z, r⟩ ⟨w, t⟩
    rw [Matrix.gram_apply, Matrix.gram_apply, D.inner]
    change ⟪S.expVec (portSum e z + r.val.val), S.expVec (portSum e w + t.val.val)⟫_ℂ =
      ⟪S.expVec (portSum e z), S.expVec (portSum e w)⟫_ℂ *
        ⟪S.expVec r.val.val, S.expVec t.val.val⟫_ℂ
    have hz := portSum_valid e he z
    have hw := portSum_valid e he w
    have hrw : pairAmp r.val.val (portSum e w) = 0 := by
      rw [← pair_conj, orthogonal_portSum e he w r, map_zero]
    rw [S.coherent_pair (amplitude_add hz r.val.property) (amplitude_add hw t.val.property),
      pair_add_left hz r.val.property (amplitude_add hw t.val.property),
      pair_add_right hw t.val.property hz, pair_add_right hw t.val.property r.val.property,
      orthogonal_portSum e he z t, hrw, add_zero, zero_add, Complex.exp_add,
      S.coherent_pair hz hw, S.coherent_pair r.val.property t.val.property])
  exact ⟨transportSplit D U, fun z r => U.symm_apply_eq.mpr (hU (z, r)).symm⟩

/-- The slot and its orthogonal complement on the original Fock carrier. -/
def slotSplit : Split (slotFock S e) (complementFock S e) H :=
  (slotSplit_exists S e he).choose

private theorem slotSplit_coherent (z : ι →₀ ℂ) (r : RemainderAmplitude e) :
    (slotSplit S e he).pair (slotCoherent S e z) (remainderCoherent e S r) =
      physicalCoherent e S (z, r) :=
  (slotSplit_exists S e he).choose_spec z r

private def vacuumComplementLabel : RemainderAmplitude e :=
  ⟨⟨0, zero_amplitude⟩, fun _ => by simp [pairAmp]⟩

private theorem vacuumComplement_norm :
    ‖remainderCoherent e S (vacuumComplementLabel e)‖ = 1 := by
  change ‖S.expVec 0‖ = 1
  exact S.vac_norm

include he in
private theorem displacement_preserves_slot (z : ι →₀ ℂ) (u : (slotFock S e).E) :
    S.displacement (portSum e z) u.val ∈ slotSpan S e := by
  let U := unitaryOp (S.displacement (portSum e z))
  have hpre : Submodule.span ℂ (Set.range fun a : ι →₀ ℂ => S.expVec (portSum e a)) ≤
      (slotSpan S e).comap U.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    change S.displacement (portSum e z) (S.expVec (portSum e w)) ∈ slotSpan S e
    rw [S.ordinary (portSum_valid e he z) (portSum_valid e he w), ← map_add]
    exact (slotSpan S e).smul_mem _ (slotCoherent S e (z + w)).property
  exact closure_minimal hpre
    ((Submodule.isClosed_topologicalClosure _).preimage U.continuous) u.property

/-- The displacement restricted to the slot Fock factor. -/
def slotWeyl (z : ι →₀ ℂ) : Op (slotFock S e) :=
  (unitaryOp (S.displacement (portSum e z))).restrict
    (fun u hu => displacement_preserves_slot S e he z ⟨u, hu⟩)

private theorem slotWeyl_coherent (z w : ι →₀ ℂ) :
    slotWeyl S e he z (slotCoherent S e w) =
      shiftCoeff (portSum e z) (portSum e w) • slotCoherent S e (z + w) := by
  apply Subtype.ext
  change S.displacement (portSum e z) (S.expVec (portSum e w)) =
    shiftCoeff (portSum e z) (portSum e w) • S.expVec (portSum e (z + w))
  rw [S.ordinary (portSum_valid e he z) (portSum_valid e he w), map_add]

/-- The actual displacement acts on the slot and as the identity on its complement. -/
theorem displacement_slot_factor (z : ι →₀ ℂ) :
    unitaryOp (S.displacement (portSum e z)) = (slotSplit S e he).left.pull (slotWeyl S e he z) := by
  apply onTotal (physicalCoherent_total e he S)
  rintro ⟨w, r⟩
  rw [← slotSplit_coherent S e he, (slotSplit S e he).first, slotWeyl_coherent,
    slotSplit_coherent S e he w r]
  change S.displacement (portSum e z) (physicalCoherent e S (w, r)) =
    pairWith (slotSplit S e he) (remainderCoherent e S r)
      (shiftCoeff (portSum e z) (portSum e w) • slotCoherent S e (z + w))
  rw [map_smul]
  change _ = shiftCoeff (portSum e z) (portSum e w) •
    (slotSplit S e he).pair (slotCoherent S e (z + w)) (remainderCoherent e S r)
  rw [slotSplit_coherent, physicalCoherent, physicalCoherent, map_add,
    S.ordinary (portSum_valid e he z) (amplitude_add (portSum_valid e he w) r.val.property),
    ← add_assoc]
  unfold shiftCoeff
  rw [pair_add_right (portSum_valid e he w) r.val.property (portSum_valid e he z),
    orthogonal_portSum e he z r, add_zero]

private theorem slotWeyl_zero (u : (slotFock S e).E) :
    slotWeyl S e he 0 u = u := by
  apply Subtype.ext
  change S.displacement (portSum e 0) u.val = u.val
  rw [map_zero, S.displacement_zero]

private theorem slotWeyl_mul (z w : ι →₀ ℂ) (u : (slotFock S e).E) :
    slotWeyl S e he z (slotWeyl S e he w u) =
      ordinaryPhase (portSum e z) (portSum e w) • slotWeyl S e he (z + w) u := by
  apply Subtype.ext
  change S.displacement (portSum e z) (S.displacement (portSum e w) u.val) =
    ordinaryPhase (portSum e z) (portSum e w) • S.displacement (portSum e (z + w)) u.val
  rw [S.displacement_mul (portSum_valid e he z) (portSum_valid e he w), map_add]

private theorem commute_slotWeyl (T : Op (slotFock S e))
    (hT : ∀ i a, Commute T (slotWeyl S e he (Finsupp.single i a))) (z : ι →₀ ℂ)
    (u : (slotFock S e).E) : T (slotWeyl S e he z u) = slotWeyl S e he z (T u) := by
  induction z using Finsupp.induction_linear generalizing u with
  | zero => exact (congrArg T (slotWeyl_zero S e he u)).trans (slotWeyl_zero S e he (T u)).symm
  | add z w hz hw =>
    have h := congrArg T (slotWeyl_mul S e he z w u)
    rw [hz, hw, slotWeyl_mul, map_smul] at h
    exact smul_right_injective (slotFock S e).E (Complex.exp_ne_zero _) h.symm
  | single i a => exact DFunLike.congr_fun (hT i a).eq u

private theorem slotCoherent_zero : (slotCoherent S e 0).val = S.expVec 0 := by
  simp only [slotCoherent, map_zero]

private theorem slot_commutant_pair (T : Op (slotFock S e))
    (hT : ∀ z u, T (slotWeyl S e he z u) = slotWeyl S e he z (T u)) (z : ι →₀ ℂ) :
    ⟪(T.adjoint (slotCoherent S e 0)).val, S.expVec (portSum e z)⟫_ℂ =
      ⟪S.expVec (-(portSum e z)), (T (slotCoherent S e 0)).val⟫_ℂ := by
  let o := slotCoherent S e 0
  let f := portSum e z
  have hf : Amplitude f := portSum_valid e he z
  have h : ⟪T.adjoint o, slotWeyl S e he z o⟫_ℂ =
      ⟪(S.displacement f).symm (S.expVec 0), (T o).val⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hT]
    change ⟪o.val, S.displacement f (T o).val⟫_ℂ = _
    rw [show o.val = S.expVec 0 from slotCoherent_zero S e]
    conv_lhs => rw [← (S.displacement f).apply_symm_apply (S.expVec 0)]
    exact (S.displacement f).inner_map_map _ _
  change ⟪T.adjoint o, slotWeyl S e he z (slotCoherent S e 0)⟫_ℂ = _ at h
  rw [slotWeyl_coherent, add_zero, map_zero, inner_smul_right] at h
  rw [S.displacement_symm hf, S.displacement_vac (amplitude_neg hf), inner_smul_left] at h
  have hneg : pairAmp (-f) (-f) = pairAmp f f := by simp [pairAmp]
  have hc : conj (Complex.exp (-pairAmp (-f) (-f) / 2)) = shiftCoeff f 0 := by
    rw [hneg, ← Complex.exp_conj]
    simp only [map_div₀, map_neg, pair_conj f f, map_ofNat]
    simp [shiftCoeff, pairAmp]
  rw [hc] at h
  exact mul_left_cancel₀ (Complex.exp_ne_zero _) h

private theorem vacuum_pair_of_ray {f : Amp} (hf : Amplitude f) {u v : H.E}
    (h : ∀ a : ℂ, ⟪u, S.expVec (a • f)⟫_ℂ = ⟪S.expVec (-(a • f)), v⟫_ℂ) :
    ⟪S.expVec f, v⟫_ℂ = ⟪S.expVec 0, v⟫_ℂ := by
  rw [← (S.inner (S.expVec f) v).tsum_eq, ← (S.inner (S.expVec 0) v).tsum_eq]
  apply tsum_congr
  intro n
  rw [sectorInner_congr (S.exponential hf n) EventuallyEq.rfl,
    sectorInner_congr (S.exponential zero_amplitude n) EventuallyEq.rfl]
  cases n with
  | zero => rfl
  | succ n =>
    rw [ray_positive_coeff_zero S hf h (Nat.succ_ne_zero _)]
    have hz : exponentialSector (0 : Amp) (n + 1) = 0 := by
      funext k a
      rw [exponentialSector, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1)))]
      · rw [zero_div, Pi.zero_apply, Pi.zero_apply]
      · rfl
    rw [hz]
    simp [sectorInner]

/-- The single-mode displacements have scalar commutant on the slot factor. -/
theorem slotWeyl_scalar_commutant (T : Op (slotFock S e))
    (hT : ∀ i a, Commute T (slotWeyl S e he (Finsupp.single i a))) :
    ∃ a : ℂ, ∀ u, T u = a • u := by
  let o := slotCoherent S e 0
  let a := ⟪o, T o⟫_ℂ
  have ht := commute_slotWeyl S e he T hT
  have hvac : T o = a • o := by
    apply eqByTotal (slotCoherent_total S e)
    intro z
    rw [inner_smul_right]
    change ⟪S.expVec (portSum e z), (T o).val⟫_ℂ =
      a * ⟪S.expVec (portSum e z), o.val⟫_ℂ
    have hray (b : ℂ) :
        ⟪(T.adjoint o).val, S.expVec (b • portSum e z)⟫_ℂ =
          ⟪S.expVec (-(b • portSum e z)), (T o).val⟫_ℂ := by
      simpa only [map_smul] using slot_commutant_pair S e he T ht (b • z)
    rw [vacuum_pair_of_ray S (portSum_valid e he z) hray, slotCoherent_zero S e,
      S.coherent_pair (portSum_valid e he z) zero_amplitude]
    have ha : ⟪S.expVec 0, (T o).val⟫_ℂ = a := by
      change ⟪S.expVec 0, (T o).val⟫_ℂ = ⟪o.val, (T o).val⟫_ℂ
      rw [slotCoherent_zero S e]
    rw [ha]
    simp [pairAmp]
  have hall : T = a • ContinuousLinearMap.id ℂ (slotFock S e).E := by
    apply onTotal (slotCoherent_total S e)
    intro z
    have hw := ht z o
    rw [hvac, map_smul] at hw
    change T (slotWeyl S e he z (slotCoherent S e 0)) =
      a • slotWeyl S e he z (slotCoherent S e 0) at hw
    rw [slotWeyl_coherent, add_zero, map_smul, smul_comm a] at hw
    exact smul_right_injective (slotFock S e).E (Complex.exp_ne_zero _) hw
  exact ⟨a, fun u => DFunLike.congr_fun hall u⟩

/-- The single-mode Weyls generate the whole normal algebra of the slot
and act on the orthogonal complement by its identity. -/
theorem generated_slot :
    generated (Set.range fun p : ι × ℂ => unitaryOp (S.displacement (p.2 • e p.1))) =
      Set.range (slotSplit S e he).left.pull := by
  have h (p : ι × ℂ) :
      unitaryOp (S.displacement (p.2 • e p.1)) =
        (slotSplit S e he).left.pull (slotWeyl S e he (Finsupp.single p.1 p.2)) := by
    simpa only [Finsupp.linearCombination_single] using
      displacement_slot_factor S e he (Finsupp.single p.1 p.2)
  simp_rw [h]
  refine generated_split _ _ _ (vacuumComplement_norm S e) ?_
  intro T hT
  exact slotWeyl_scalar_commutant S e he T (fun i a => hT (i, a))

end Modes

section CanonicalSlot

variable {s : QG.ScalarModel.BH.IdleLaw.Setting} {c : Constants}
  (x : Realized c) (H : Harmonics) (d : Mesh s) (k : ℕ) (test : Set VisitPositiveBin)

/-- The literal canonical mode at the negative outgoing slot index. -/
abbrev canonicalMode (j : test) : Amp :=
  wave c H d j.val.val (-(k : ℤ))

theorem canonicalMode_valid (hs : 0 < spacing s) (j : test) :
    Amplitude (canonicalMode (c := c) H d k test j) :=
  visitWave_valid d hs c H j.val.val j.val.property (-(k : ℤ))

theorem canonicalMode_gram (hs : 0 < spacing s) (j l : test) :
    pairAmp (canonicalMode (c := c) H d k test j) (canonicalMode (c := c) H d k test l) =
      if j = l then 1 else 0 := by
  rw [canonicalMode, canonicalMode, visitWave_orthonormal d hs c H _ _ j.val.property l.val.property]
  have h : j.val.val = l.val.val ↔ j = l :=
    ⟨fun h => Subtype.ext (Subtype.ext h), fun h => congrArg (fun a : test => a.val.val) h⟩
  simp only [and_true, h]

private theorem canonical_displacement {f : Amp} (hf : Amplitude f) :
    (visitSectors x).displacement f = x.F.D f := by
  apply unitaryOnTotal (visitSectors x).total
  rintro ⟨g, hg⟩
  change (visitSectors x).displacement f ((visitSectors x).expVec g) =
    x.F.D f ((visitSectors x).expVec g)
  rw [(visitSectors x).ordinary hf hg, visitSectors_expVec x g hg, x.F.ordinary f g hf hg,
    visitSectors_expVec x (f + g) (amplitude_add hf hg)]
  rfl

/-- The physical split for any selected subset of the positive bins in this slot. -/
def canonicalSlotSplit (hs : 0 < spacing s) :=
  slotSplit (visitSectors x) (canonicalMode (c := c) H d k test)
    (canonicalMode_valid H d k test hs)

/-- Actual canonical generators, with all complex displacements of each selected bin. -/
def canonicalSlotGenerators : Algebra x.H :=
  {U | ∃ (j : test) (a : ℂ), U = unitaryOp (x.F.D (a • canonicalMode (c := c) H d k test j))}

theorem canonicalSlot_generated (hs : 0 < spacing s) :
    generated (canonicalSlotGenerators x H d k test) =
      Set.range (canonicalSlotSplit x H d k test hs).left.pull := by
  have he : canonicalSlotGenerators x H d k test =
      Set.range (fun p : test × ℂ =>
        unitaryOp ((visitSectors x).displacement (p.2 • canonicalMode (c := c) H d k test p.1))) := by
    ext U
    constructor
    · rintro ⟨j, a, rfl⟩
      exact ⟨(j, a), congrArg unitaryOp
        (canonical_displacement x (amplitude_smul a (canonicalMode_valid H d k test hs j)))⟩
    · rintro ⟨⟨j, a⟩, rfl⟩
      exact ⟨j, a, congrArg unitaryOp
        (canonical_displacement x (amplitude_smul a (canonicalMode_valid H d k test hs j)))⟩
  rw [he]
  exact generated_slot (visitSectors x) (canonicalMode (c := c) H d k test)
    (canonicalMode_valid H d k test hs)

/-- The physical operator acts on the first vector of every split pair. -/
theorem canonicalSlot_pair (hs : 0 < spacing s) (j : test) (a : ℂ)
    (u : (slotFock (visitSectors x) (canonicalMode (c := c) H d k test)).E)
    (v : (complementFock (visitSectors x) (canonicalMode (c := c) H d k test)).E) :
    let D := canonicalSlotSplit x H d k test hs
    x.F.D (a • canonicalMode (c := c) H d k test j) (D.pair u v) =
      D.pair (slotWeyl (visitSectors x) (canonicalMode (c := c) H d k test)
        (canonicalMode_valid H d k test hs) (Finsupp.single j a) u) v := by
  dsimp only
  rw [← canonical_displacement x (amplitude_smul a (canonicalMode_valid H d k test hs j))]
  have h := displacement_slot_factor (visitSectors x) (canonicalMode (c := c) H d k test)
    (canonicalMode_valid H d k test hs) (Finsupp.single j a)
  rw [Finsupp.linearCombination_single] at h
  change unitaryOp ((visitSectors x).displacement (a • canonicalMode (c := c) H d k test j))
    ((canonicalSlotSplit x H d k test hs).pair u v) = _
  rw [h]
  exact (canonicalSlotSplit x H d k test hs).first _ u v

/-- The field generators appearing in canonical `binAlgebra`. -/
theorem positiveBin_generated (hs : 0 < spacing s) :
    generated {U : Op x.H | ∃ (j : Bin) (a : ℂ), 0 < j.2 ∧
      U = unitaryOp (x.F.D (a • wave c H d j (-(k : ℤ))))} =
      Set.range (canonicalSlotSplit x H d k Set.univ hs).left.pull := by
  have he : {U : Op x.H | ∃ (j : Bin) (a : ℂ), 0 < j.2 ∧
      U = unitaryOp (x.F.D (a • wave c H d j (-(k : ℤ))))} =
      canonicalSlotGenerators x H d k Set.univ := by
    ext U
    constructor
    · rintro ⟨j, a, hj, rfl⟩
      exact ⟨⟨⟨j, hj⟩, Set.mem_univ _⟩, a, rfl⟩
    · rintro ⟨j, a, rfl⟩
      exact ⟨j.val.val, a, j.val.property, rfl⟩
  rw [he, canonicalSlot_generated]

end CanonicalSlot

section Opening

open QG.Canonical QG.Canonical.BH.IdleLaw

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} (s : Live B) (P : Opening B s.val)

def ordinaryBins : Set VisitPositiveBin := {j | j.val.2 ∉ P.ports.lines}

def partnerBins : Set VisitPositiveBin := {j | j.val.2 ∈ P.ports.lines}

/-- The ordinary normalized modes at the opening's actual slot generate
their full factor, leaving every partner mode in its complement. -/
theorem ordinarySlot_generated (k : ℕ) :
    generated (canonicalSlotGenerators x B.H P.d k (ordinaryBins s P)) =
      Set.range (canonicalSlotSplit x B.H P.d k (ordinaryBins s P) P.ports.spacingPositive).left.pull :=
  canonicalSlot_generated x B.H P.d k (ordinaryBins s P) P.ports.spacingPositive

/-- At the actual crossing slot the partner-line modes generate their
full factor, with every ordinary mode in the complement. -/
theorem partnerSlot_generated (crossingSlot : ℕ) :
    generated (canonicalSlotGenerators x B.H P.d crossingSlot (partnerBins s P)) =
      Set.range (canonicalSlotSplit x B.H P.d crossingSlot (partnerBins s P)
        P.ports.spacingPositive).left.pull :=
  canonicalSlot_generated x B.H P.d crossingSlot (partnerBins s P) P.ports.spacingPositive

/-- Every occupied bin of a reached ordinary transition belongs to the
ordinary factor at its literal slot. -/
theorem occupiedOrdinaryBin {m : ℕ} (hm : PartnerCode.Reached P.gates P.initial m)
    {a : QG.ScalarModel.BH.IdleLaw.Word} (ha : 0 < QG.ScalarModel.BH.IdleLaw.transition P.gates m a)
    {j : Bin} (hj : j ∈ a.support) :
    0 < j.2 ∧ j.2 ∉ P.ports.lines := by
  have hj' := P.crossing.ordinary m hm a ha j hj
  exact ⟨hj'.1, hj'.2.1⟩

/-- The bins occupied by the actual crossing packet are positive bins
on its partner lines. -/
theorem occupiedPartnerBin {a : QG.ScalarModel.BH.IdleLaw.Word} (ha : a ∈ P.ports.usedWords)
    {j : Bin} (hj : j ∈ a.support) :
    0 < j.2 ∧ j.2 ∈ P.ports.lines := by
  have hl := P.ports.usedLines a ha j hj
  refine ⟨?_, hl⟩
  by_contra h
  have hz : j.2 = 0 := Nat.eq_zero_of_le_zero (le_of_not_gt h)
  have hcenter : 0 ∈ PartnerPorts.portBand P.d j.2 := by
    change (0 - QG.ScalarModel.BH.IdleLaw.mass s.val j.2) / (2 * Real.pi / QG.ScalarModel.BH.IdleLaw.period P.d) ∈
      Set.Ioo (-(1 + P.d.ε) / 2) ((1 + P.d.ε) / 2)
    rw [hz, QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul, sub_zero, zero_div]
    have he := P.d.allowed.2.2.2.2.2.1.1
    exact ⟨by linarith, by linarith⟩
  have hb := (P.ports.bands j.2 hl hcenter).1
  have hpos : 0 < PartnerPorts.bandScale s.val / P.ports.C := by
    have hC : 0 < P.ports.C := zero_lt_one.trans P.ports.large
    unfold PartnerPorts.bandScale QG.ScalarModel.BH.r
    positivity
  exact (not_lt_of_ge hb) hpos

/-- Exactly the modes used in the canonical crossing-partner expansion. -/
def occupiedPartnerBins : Set VisitPositiveBin :=
  {j | ∃ a ∈ P.ports.usedWords, j.val ∈ a.support}

theorem occupiedPartnerBins_subset : occupiedPartnerBins s P ⊆ partnerBins s P := by
  rintro j ⟨a, ha, hj⟩
  exact (occupiedPartnerBin s P ha hj).2

theorem occupiedPartnerSlot_generated (crossingSlot : ℕ) :
    generated (canonicalSlotGenerators x B.H P.d crossingSlot (occupiedPartnerBins s P)) =
      Set.range (canonicalSlotSplit x B.H P.d crossingSlot (occupiedPartnerBins s P)
        P.ports.spacingPositive).left.pull :=
  canonicalSlot_generated x B.H P.d crossingSlot (occupiedPartnerBins s P) P.ports.spacingPositive

variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {A : QG.Canonical.BH.Occupation B}
  {i : Bool} {R : ℝ} {h : R ≥ A.first} {L : Chart D} {N : Link D L}

/-- In the canonical bin algebra the entire slot factor enters through
the same sorted leg and the same setting flag. -/
theorem binAlgebra_eq (Z : Sorted N A i h) (a : Live B) (k : ℕ) :
    binAlgebra Z a k =
      {U | ∃ V ∈ Set.range
        (canonicalSlotSplit x B.H (T.atKey a).d k Set.univ (T.atKey a).ports.spacingPositive).left.pull,
        U = Z.seen a * (Z.leg a true).pull V + ev x.o V • (1 - Z.seen a)} := by
  exact congrArg (fun M : Algebra x.H =>
    {U | ∃ V ∈ M, U = Z.seen a * (Z.leg a true).pull V + ev x.o V • (1 - Z.seen a)})
    (positiveBin_generated x B.H (T.atKey a).d k (T.atKey a).ports.spacingPositive)

end Opening

end QG.Scalar.Evaporation.SortedSlotAlgebra
