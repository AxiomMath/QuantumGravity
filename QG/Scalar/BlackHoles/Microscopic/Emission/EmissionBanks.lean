import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

/-! Use the labels reserved by binding for the emission vacancies at 8r and 16r. Each side
and dyad carries all depths and all coefficient slots, including their reflected patches.
-/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges

namespace QG.Scalar.Microscopic.EmissionBanks

open QG.Scalar.Binding (vacancyFramePatch vacancyRegion VacancyMomentumFrameL2)
open QG.Scalar.Binding.BindingFrameBankInsert (Plan)
open QG.Scalar.Binding.BindingVacancyBanks
open QG.Scalar.Binding.VacancyPatchBanks

abbrev Key := Bool × ℕ

/-- The physical lower endpoints are integer strips because r is dyadic. -/
def price (i : Key) : ℕ := (if i.1 then 16 else 8) * 2 ^ i.2

theorem window_eq (i : Key) :
    stripWindow (price i) = Ico (emissionPrice i.1 i.2) (emissionPrice i.1 i.2 + 1) := by
  rcases i with ⟨s, j⟩
  cases s <;> simp [stripWindow, price, emissionPrice, r]

/-- Allocate a distinct shape label for every reserve, level and coefficient. -/
def label : (Key × (ℕ × ℕ)) ↪ ℕ where
  toFun a := emissionLabel (Nat.pair (Nat.pair a.1.1.toNat a.1.2) (Nat.pair a.2.1 a.2.2))
  inj' := by
    rintro ⟨⟨s,j⟩,⟨m,k⟩⟩ ⟨⟨s',j'⟩,⟨m',k'⟩⟩ h
    obtain ⟨hleft, hright⟩ := Nat.pair_eq_pair.mp (emissionLabel.injective h)
    obtain ⟨hs, hj⟩ := Nat.pair_eq_pair.mp hleft
    obtain ⟨hm, hk⟩ := Nat.pair_eq_pair.mp hright
    have hb : s = s' := by cases s <;> cases s' <;> simp_all
    exact Prod.ext (Prod.ext hb hj) (Prod.ext hm hk)

private def depthLabel : ((Key × ℕ) × ℕ) ↪ ℕ where
  toFun a := label (a.1.1, (a.1.2, a.2))
  inj' a b h := by
    obtain ⟨hab, hslots⟩ := Prod.mk.inj (label.injective h)
    obtain ⟨hd, hk⟩ := Prod.mk.inj hslots
    exact Prod.ext (Prod.ext hab hd) hk

variable {c : Constants} (x : Realized c)

private def allBank (i : Key) : Vacancy x (stripWindow (price i)) :=
  bank x price label i

private def atDepth (i : Key) (d : ℕ) : Vacancy x (stripWindow (price i)) :=
  bank x (price ∘ Prod.fst) depthLabel (i, d)

/-- The canonical vacancy includes every depth of its copy chain. -/
def patch (i : Key) :
    Vacancy x (Ico (emissionPrice i.1 i.2) (emissionPrice i.1 i.2 + 1)) :=
  ⟨(allBank x i).five, (allBank x i).six⟩

/-- The separate marked vacancy for a chain depth. -/
def depthPatch (i : Key) (d : ℕ) :
    Vacancy x (Ico (emissionPrice i.1 i.2) (emissionPrice i.1 i.2 + 1)) :=
  ⟨(atDepth x i d).five, (atDepth x i d).six⟩

theorem apart : Pairwise (fun i j => (patch x i).apart (patch x j)) := by
  intro i j hij
  exact QG.Scalar.Binding.VacancyPatchBanks.apart x price label hij

theorem depthApart :
    Pairwise (fun i j : Key × ℕ => (depthPatch x i.1 i.2).apart (depthPatch x j.1 j.2)) := by
  intro i j hij
  exact QG.Scalar.Binding.VacancyPatchBanks.apart x (price ∘ Prod.fst) depthLabel hij

theorem depthWithin (i : Key) (d : ℕ) :
    (depthPatch x i d).five.shapes ⊆ (patch x i).five.shapes ∧
    (depthPatch x i d).six.shapes ⊆ (patch x i).six.shapes := by
  constructor
  · change (atDepth x i d).five.shapes ⊆ (allBank x i).five.shapes
    rw [atDepth, allBank, five_shapes, five_shapes]
    intro a ha
    obtain ⟨k, hk⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨(d,k), hk⟩
  · change (atDepth x i d).six.shapes ⊆ (allBank x i).six.shapes
    rw [atDepth, allBank, six_shapes, six_shapes]
    intro a ha
    obtain ⟨k, hk⟩ := mem_iUnion.mp ha
    exact mem_iUnion.mpr ⟨(d,k), hk⟩

private theorem wave_mono {c : Constants} {x : Realized c} {n : ℕ} {V W : Patch n}
    {I : Set ℝ} {v : x.H.E} (h : V.shapes ⊆ W.shapes) (hv : V.wave x I v) :
    W.wave x I v := by
  filter_upwards [hv] with z hz
  intro σ hσ
  obtain ⟨hE, hp, hshape, hlegs⟩ := hz σ hσ
  exact ⟨hE, hp, h hshape, hlegs⟩

theorem patch_reads_of_depth (i : Key) (d : ℕ) {v : x.H.E}
    (hv : (depthPatch x i d).reads v) : (patch x i).reads v :=
  ⟨hv.1, wave_mono (depthWithin x i d).1 hv.2.1, wave_mono (depthWithin x i d).2 hv.2.2⟩

/-- The depth-zero physical reads supply the two canonical later vacancies. -/
def laterVacancies (f : Factors x) (D₀ second : ℕ → Op x.H)
    (hD : ∀ j v, (depthPatch x (false,j) 0).reads (D₀ j v))
    (hY : ∀ j v, (depthPatch x (true,j) 0).reads (f.emission (second j v))) :
    LaterVacancies f D₀ second where
  patch output j := patch x (output,j)
  apart := apart x
  defect j v := patch_reads_of_depth x (false,j) 0 (hD j v)
  output j v := patch_reads_of_depth x (true,j) 0 (hY j v)

theorem firstApart (m j : ℕ) (i : Key) :
    (firstVacancy x m j).apart (patch x i) := by
  constructor
  · change Disjoint (firstVacancy x m j).five.shapes (allBank x i).five.shapes
    rw [allBank, five_shapes]
    refine Set.disjoint_left.mpr fun a ha h' => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp h'
    exact Set.disjoint_left.mp
      (firstEmissionApart x m j (stripWindow (price i))
        (Nat.pair (Nat.pair i.1.toNat i.2) (Nat.pair k.1 k.2))).1 ha hk
  · change Disjoint (firstVacancy x m j).six.shapes (allBank x i).six.shapes
    rw [allBank, six_shapes]
    refine Set.disjoint_left.mpr fun a ha h' => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp h'
    exact Set.disjoint_left.mp
      (firstEmissionApart x m j (stripWindow (price i))
        (Nat.pair (Nat.pair i.1.toNat i.2) (Nat.pair k.1 k.2))).2 ha hk

theorem assignedApart (e m j : ℕ) (i : Key) :
    (assignedVacancy x e m j).apart (patch x i) := by
  constructor
  · change Disjoint (assignedVacancy x e m j).five.shapes (allBank x i).five.shapes
    rw [allBank, five_shapes]
    refine Set.disjoint_left.mpr fun a ha h' => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp h'
    exact Set.disjoint_left.mp
      (assignedEmissionApart x e m j (stripWindow (price i))
        (Nat.pair (Nat.pair i.1.toNat i.2) (Nat.pair k.1 k.2))).1 ha hk
  · change Disjoint (assignedVacancy x e m j).six.shapes (allBank x i).six.shapes
    rw [allBank, six_shapes]
    refine Set.disjoint_left.mpr fun a ha h' => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp h'
    exact Set.disjoint_left.mp
      (assignedEmissionApart x e m j (stripWindow (price i))
        (Nat.pair (Nat.pair i.1.toNat i.2) (Nat.pair k.1 k.2))).2 ha hk

/-- Countably many supplied coefficient vectors in a depth bank retain
the same physical reads under strong summation. -/
theorem depth_reads_hasSum (i : Key) (d : ℕ) {f : ℕ → x.H.E} {v : x.H.E}
    (h : HasSum f v)
    (hf : ∀ k, (QG.Scalar.Binding.vacancyFramePatch x (stripWindow (price i)) (label (i,(d,k)))).reads (f k)) :
    (depthPatch x i d).reads v := by
  have hr := bank_reads_hasSum x (price ∘ Prod.fst) depthLabel (i,d) h hf
  change (atDepth x i d).reads v at hr
  simpa only [depthPatch, Vacancy.reads, Patch.wave, window_eq] using hr

/-- The open ball at the momentum ratio used in Volume V. -/
def radius (i : Key) : ℝ := emissionPrice i.1 i.2 / 30

private theorem positive_price (i : Key) : 0 < emissionPrice i.1 i.2 := by
  rcases i with ⟨s, j⟩
  cases s <;> unfold emissionPrice r <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    positivity

/-- The closed high-clock support, including its boundary, fits both reserves. -/
theorem closedClockBall_subset (i : Key) :
    Metric.closedBall (0 : Space3) (r i.2 / 50) ⊆ Metric.ball 0 (radius i) := by
  rcases i with ⟨s, j⟩
  have hj : 0 < r j := by unfold r; positivity
  have h : r j / 50 < radius (s, j) := by
    cases s <;> simp [radius, emissionPrice] <;> linarith
  exact Metric.closedBall_subset_ball h

theorem recoil (i : Key) :
    stripWindow (price i) ×ˢ Metric.ball (0 : Space3) (radius i) ⊆
      vacancyRegion (stripWindow (price i)) := by
  rintro ⟨d, q⟩ ⟨hd, hq⟩
  have hnorm : ‖q‖ < radius i := by
    simpa only [Metric.mem_ball, dist_zero_right] using hq
  have hprice : emissionPrice i.1 i.2 ≤ d := (window_eq i ▸ hd).1
  refine ⟨hd, ?_⟩
  change ‖q‖ < d / 10
  unfold radius at hnorm
  linarith [positive_price i]

/-- Use disjoint labels for both scalar signs within each chain depth. -/
def depthSlot {ι : Type*} (slots : ι ↪ ℕ) (i : Key) (d : ℕ) (even : Bool) : ι ↪ ℕ where
  toFun k := label (i, (d, Nat.pair even.toNat (slots k)))
  inj' _ _ h :=
    slots.injective (Nat.pair_eq_pair.mp (congrArg (fun a => a.2.2) (label.injective h))).2

theorem depthSlot_ne {ι κ : Type*} (slots : ι ↪ ℕ) (slots' : κ ↪ ℕ)
    {i i' : Key} {d d' : ℕ} {even even' : Bool} (h : (i, d, even) ≠ (i', d', even'))
    (k : ι) (l : κ) : depthSlot slots i d even k ≠ depthSlot slots' i' d' even' l := by
  intro heq
  obtain ⟨hi, ht⟩ := Prod.mk.inj (label.injective
    (show label (i, (d, Nat.pair even.toNat (slots k))) =
      label (i', (d', Nat.pair even'.toNat (slots' l))) from heq))
  obtain ⟨hd, hp⟩ := Prod.mk.inj ht
  have hh := (Nat.pair_eq_pair.mp hp).1
  have he : even = even' := by cases even <;> cases even' <;> simp_all
  exact h (Prod.ext hi (Prod.ext hd he))

/-- The normalized profile uses the whole positive-measure unit strip. -/
def plan {ι : Type*} (slots : ι ↪ ℕ) (i : Key) (d : ℕ) (even : Bool) : Plan ι where
  strip := price i
  label := depthSlot slots i d even
  even := even
  radius := radius i
  bin := stripWindow (price i)
  in_strip := subset_rfl
  measured := measurableSet_Ico
  bounded := isCompact_Icc.isBounded.subset Ico_subset_Icc_self
  positive := by
    rw [stripWindow, Real.volume_Ico, ENNReal.ofReal_pos]
    linarith
  recoil := recoil i

theorem plan_slot_reads {ι : Type*} (slots : ι ↪ ℕ) (i : Key) (d : ℕ) (even : Bool)
    (k : ι) {v : x.H.E}
    (hv : (vacancyFramePatch x (stripWindow (price i)) (depthSlot slots i d even k)).reads v) :
    (depthPatch x i d).reads v := by
  have h := reads_copy x (price ∘ Prod.fst) depthLabel (i,d)
    (Nat.pair even.toNat (slots k)) hv
  change (atDepth x i d).reads v at h
  simpa only [depthPatch, Vacancy.reads, Patch.wave, window_eq] using h

theorem plan_insert_reads {ι K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (slots : ι ↪ ℕ) (i : Key) (d : ℕ) (even : Bool)
    (J : K ≃ₛₗᵢ[starRingEnd ℂ] K)
    (C : K →ₗᵢ[ℂ] lp (fun _ : ι => VacancyMomentumFrameL2 (radius i)) 2) (v : K) :
    (depthPatch x i d).reads ((plan slots i d even).insert x J C v) := by
  let P := plan slots i d even
  have h := P.insert_reads x J C (atDepth x i d)
    (fun k _ hv => reads_copy x (price ∘ Prod.fst) depthLabel (i,d)
      (Nat.pair even.toNat (slots k)) hv) v
  change (atDepth x i d).reads ((plan slots i d even).insert x J C v) at h
  simpa only [depthPatch, Vacancy.reads, Patch.wave, window_eq] using h

end QG.Scalar.Microscopic.EmissionBanks
