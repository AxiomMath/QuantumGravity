import QG.Scalar.Scattering.DatedPackets.FieldJoinWave
import QG.Scalar.Scattering.Products.FieldPhase

/-! Appending a fixed, dated sector adds one positive spatial group. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering

open ScalarModel Recognition
open private spectatorPhaseGroupEmbedding attachedPhaseGroup disjoint_spectator_changed
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSignedPhaseSector
open private fieldJoinAppend fieldJoinAppend_preserving
  from QG.Scalar.Scattering.DatedPackets.FieldJoinWave

/-- A fresh nonempty suffix extends a positive partition by one block. -/
theorem FieldBlocks.append {n g j : ℕ} {p : SignedPhasePartition n}
    (hp : FieldBlocks g p) (hj : 0 < j) :
    FieldBlocks (g+1) (signedPhaseAttachChanged p ∅ false j) := by
  classical
  let e := spectatorPhaseGroupEmbedding n j
  let a₀ := attachedPhaseGroup (∅ : Finset (Fin n)) false j
  change FieldBlocks (g+1) (insert a₀ (p.map e))
  obtain ⟨⟨hNonempty, hUnique, _⟩, hPos, hCard⟩ := hp
  have ha₀ : a₀.1 = (Finset.univ : Finset (Fin j)).map (Fin.natAddEmb n) := by
    change (∅ : Finset (Fin n)).map (Fin.castAddEmb j) ∪ _ = _
    rw [Finset.map_empty, Finset.empty_union]
  have hSuffix (i : Fin j) : Fin.natAdd n i ∈ a₀.1 := by
    rw [ha₀]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have hLeft (a : Finset (Fin n) × Bool) (i : Fin n) :
      Fin.castAdd j i ∈ (e a).1 ↔ i ∈ a.1 :=
    Finset.mem_map' (Fin.castAddEmb j)
  have hDisjoint (a : Finset (Fin n) × Bool) : Disjoint (e a).1 a₀.1 := by
    rw [ha₀]
    exact disjoint_spectator_changed a.1
  have hNo (a : Finset (Fin n) × Bool) : e a ≠ a₀ := by
    intro he
    let i : Fin j := ⟨0, hj⟩
    exact (Finset.disjoint_left.mp (hDisjoint a)) (he ▸ hSuffix i) (hSuffix i)
  have hFresh : a₀ ∉ p.map e := by
    intro ha
    obtain ⟨a, _, he⟩ := Finset.mem_map.mp ha
    exact hNo a he
  have hPositive (a) (ha : a ∈ insert a₀ (p.map e)) : a.2 = false := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rfl
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact hPos b hb
  refine ⟨⟨?_, ?_, ?_⟩, hPositive, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨_, hSuffix ⟨0, hj⟩⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨i, hi⟩ := hNonempty b hb
      exact ⟨_, (hLeft b i).2 hi⟩
  · intro i
    cases i using Fin.addCases with
    | left i =>
      obtain ⟨a, ⟨ha, hi⟩, hu⟩ := hUnique i
      refine ⟨e a, ⟨Finset.mem_insert_of_mem (Finset.mem_map_of_mem e ha), (hLeft a i).2 hi⟩, ?_⟩
      rintro b ⟨hb, hjb⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ((Finset.disjoint_left.mp (hDisjoint a)) ((hLeft a i).2 hi) hjb).elim
      · obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hb
        exact congrArg e (hu b ⟨hb', (hLeft b i).1 hjb⟩)
    | right i =>
      refine ⟨a₀, ⟨Finset.mem_insert_self _ _, hSuffix i⟩, ?_⟩
      rintro a ⟨ha, hi⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · rfl
      · obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
        exact ((Finset.disjoint_left.mp (hDisjoint b)) hi (hSuffix i)).elim
  · have hFilter : (insert a₀ (p.map e)).filter (fun a => a.2) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha, hsign⟩ := Finset.mem_filter.mp ha
      rw [hPositive a ha] at hsign
      exact Bool.noConfusion hsign
    rw [hFilter, Finset.card_empty]
    exact Nat.zero_le _
  · rw [Finset.card_insert_of_notMem hFresh, Finset.card_map, hCard]

private theorem field_append_factor (c : Constants) {n j : ℕ} (hj : 0 < j)
    (p : SignedPhasePartition n) (t : ℝ) (x : Shell n) (y : Shell j) :
    signedPhaseFactor c (signedPhaseAttachChanged p ∅ false j) t (Fin.append x y) =
      signedPhaseFactor c p t x * forward c.hbar t ‖(freeTotal c.hbar y).2‖ := by
  rw [signedPhaseFactor_attachChanged c hj]
  simp only [signedPhaseChangedEnergy, Finset.sum_empty, zero_add, Bool.false_eq_true,
    ite_false, one_mul, signedPhaseFactor, forwardWave, wave, cis, neg_div, mul_add,
    Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem field_append_memLp {n j : ℕ} {u : Sector n} {v : Sector j}
    (hu : ∀ i, MemLp (fun k => u k i) 2 volume)
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume) (i : Spins (n+j)) :
    MemLp (fun k => addSlot u v k i) 2 volume := by
  let U (k : Shell n) := u k (i ∘ Fin.castAdd j)
  let V (k : Shell j) := v k (i ∘ Fin.natAdd n)
  have hU : MemLp U 2 volume := hu _
  have hV : MemLp V 2 volume := hv _
  have hUV : MemLp (fun z : Shell n × Shell j => U z.1 * V z.2) 2
      ((volume : Measure (Shell n)).prod volume) := by
    apply (memLp_two_iff_integrable_sq_norm
      (hU.aestronglyMeasurable.comp_fst.mul hV.aestronglyMeasurable.comp_snd)).2
    change Integrable (fun z : Shell n × Shell j => ‖U z.1 * V z.2‖ ^ 2)
      ((volume : Measure (Shell n)).prod volume)
    simp only [norm_mul, mul_pow]
    exact (hU.integrable_norm_pow (by decide : 2 ≠ 0)).mul_prod
      (hV.integrable_norm_pow (by decide : 2 ≠ 0))
  exact hUV.comp_measurePreserving ((fieldJoinAppend_preserving n j).symm (fieldJoinAppend n j))

/-- Appending a dated coefficient adds the support prescribed by the suffix partition. -/
theorem FieldPhaseOn.append {c : Constants} {n j : ℕ} {u : ℝ → Sector n}
    {P : SignedPhasePartition n → Prop} {Q : SignedPhasePartition (n+j) → Prop}
    (hu : FieldPhaseOn c P u) (hj : 0 < j) {v : Sector j}
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume)
    (hAttach : ∀ p, P p → Q (signedPhaseAttachChanged p ∅ false j)) :
    FieldPhaseOn c Q (fun t => addSlot (u t)
      (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ • v k)) := by
  classical
  obtain ⟨f, hMem, hSupport, hWave⟩ := hu
  let attach (p : SignedPhasePartition n) := signedPhaseAttachChanged p ∅ false j
  let coeff (q : SignedPhasePartition (n+j)) : Sector (n+j) :=
    fun k i => ∑ p, if q = attach p then addSlot (f p) v k i else 0
  refine ⟨coeff, ?_, ?_, ?_⟩
  · intro q i
    apply memLp_finsetSum
    intro p _
    by_cases hp : q = attach p
    · simpa only [hp, ite_true] using field_append_memLp (hMem p) hv i
    · simp [hp]
  · intro q hq
    funext k i
    apply Finset.sum_eq_zero
    intro p _
    by_cases hEq : q = attach p
    · have hp : ¬ P p := fun hp => hq (hEq.symm ▸ hAttach p hp)
      simp only [hEq, ite_true, hSupport p hp, addSlot, Pi.zero_apply, zero_mul]
    · simp only [hEq, ite_false]
  · intro t
    let e := fieldJoinAppend n j
    have he := (fieldJoinAppend_preserving n j).symm e
    filter_upwards [(Measure.quasiMeasurePreserving_fst.comp he.quasiMeasurePreserving).ae (hWave t)]
      with k hk
    have hk' : u t (k ∘ Fin.castAdd j) = signedPhaseSector c t f (k ∘ Fin.castAdd j) := hk
    have hsplit : Fin.append (k ∘ Fin.castAdd j) (k ∘ Fin.natAdd n) = k := by
      funext i
      cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
    have hFactor (p : SignedPhasePartition n) :
        signedPhaseFactor c (attach p) t k =
          signedPhaseFactor c p t (k ∘ Fin.castAdd j) *
            forward c.hbar t ‖(freeTotal c.hbar (k ∘ Fin.natAdd n)).2‖ := by
      simpa only [hsplit] using field_append_factor c hj p t
        (k ∘ Fin.castAdd j) (k ∘ Fin.natAdd n)
    funext i
    change addSlot (u t) (fun y => forward c.hbar t ‖(freeTotal c.hbar y).2‖ • v y) k i =
      signedPhaseSector c t coeff k i
    change u t (k ∘ Fin.castAdd j) (i ∘ Fin.castAdd j) *
      (forward c.hbar t ‖(freeTotal c.hbar (k ∘ Fin.natAdd n)).2‖ *
        v (k ∘ Fin.natAdd n) (i ∘ Fin.natAdd n)) = _
    rw [hk']
    simp only [signedPhaseSector, coeff, Finset.sum_mul, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (SignedPhasePartition (n+j))))]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, hFactor, addSlot, Function.comp_def]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Appending a coefficient dated by its unsigned spatial norm increases
the number of positive incident groups by one. -/
theorem FieldPhase.append {c : Constants} {n g : ℕ} {u : ℝ → Sector n}
    (hu : FieldPhase c g u) {j : ℕ} (hj : 0 < j) {v : Sector j}
    (hv : ∀ i, MemLp (fun k => v k i) 2 volume) :
    FieldPhase c (g+1) (fun t => addSlot (u t)
      (fun k => forward c.hbar t ‖(freeTotal c.hbar k).2‖ • v k)) :=
  FieldPhaseOn.append hu hj hv fun _ hp => hp.append hj

end QG.Scalar.Scattering
