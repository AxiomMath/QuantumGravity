import QG.Canonical.BlackHoles.PostCut
import QG.Boson.Diagonal
import QG.Scalar.Fields.Occupation.Rounding
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot

/-! The literal travelling and packed-output cuts on the realized Fock
space, with their complete shell reads. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Boson QG.Recognition
open QG.Canonical
open scoped Classical

namespace QG.Scalar.Microscopic.PhysicalPostCut

private theorem marker_measurable (a : ℝ) (copy : Bool) : Measurable (Body.marker a copy) := by
  have hb : Measurable baseBump := by
    unfold baseBump
    exact Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
      (by fun_prop) measurable_const
  unfold Body.marker
  exact hb.comp (by fun_prop)

private theorem markerBand_measurable (a : ℝ) : MeasurableSet (BodyPlacement.markerBand a) := by
  have hm : MeasurableSet (⋃ copy : Bool, {h : ℝ | Body.marker a copy h ≠ 0}) :=
    MeasurableSet.iUnion fun copy =>
      ((marker_measurable a copy) (measurableSet_singleton (0 : ℝ))).compl
  have hsecond : MeasurableSet {h : ℝ | Body.secondMarker a h} := by
    unfold Body.secondMarker
    exact measurableSet_le (by fun_prop) measurable_const
  convert hm.union hsecond using 1
  ext h
  simp only [BodyPlacement.markerBand, mem_ofPred_eq, mem_union, mem_iUnion]

/-- The exact occupied bands are measurable in either branch, including
the marker supports in the large branch. -/
theorem occupiedBands_measurable (s : IdleLaw.Setting) (m C : ℝ) :
    MeasurableSet (BodyPlacement.occupiedBands s m C) := by
  unfold BodyPlacement.occupiedBands
  split
  · exact ((measurableSet_Icc.union (markerBand_measurable _)).union
      measurableSet_Ioo).union measurableSet_Icc
  · exact (measurable_id.div_const _)
      (measurableSet_Ioo.union measurableSet_Ioo)

private theorem frequency_measurable (c : Constants) {n : ℕ} (j : Fin n) :
    Measurable (fun k : Shell n => frequency c (k j)) := by
  unfold frequency
  fun_prop

private theorem bodyEnergy_measurable (c : Constants) (n : ℕ) :
    Measurable (Body.energy c : Shell n → ℝ) := by
  unfold Body.energy
  exact Finset.univ.measurable_sum fun j _ => frequency_measurable c j

private theorem allLegs_measurable {n : ℕ} (P : Space3 → Prop)
    (hP : MeasurableSet {k | P k}) : MeasurableSet {k : Shell n | ∀ j, P (k j)} := by
  have h : MeasurableSet (⋂ j : Fin n, {k : Shell n | P (k j)}) :=
    MeasurableSet.iInter fun j => measurable_pi_apply j hP
  convert h using 1
  ext k
  simp only [mem_ofPred_eq, mem_iInter]

private theorem vacancy_measurable (c : Constants) (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) (n : ℕ) :
    MeasurableSet {k : Shell n | ∀ i, frequency c (k i) ∉ BodyPlacement.occupiedBands s (mass s m) C} := by
  apply allLegs_measurable (fun p => frequency c p ∉ BodyPlacement.occupiedBands s (mass s m) C)
  exact (show Measurable (frequency c) by unfold frequency; fun_prop)
    (occupiedBands_measurable s (mass s m) C).compl

private theorem frequencyCeiling_measurable (c : Constants) (n : ℕ) (b : ℝ) :
    MeasurableSet {k : Shell n | ∀ i, frequency c (k i) ≤ b} := by
  apply allLegs_measurable (fun p => frequency c p ≤ b)
  exact measurableSet_le (by unfold frequency; fun_prop) measurable_const

/-- Measurability of the literal `PostCut.Travel` predicate. -/
theorem travel_measurable (c : Constants) (s : IdleLaw.Setting) (C : ℝ) (m n : ℕ) :
    MeasurableSet {k : Shell n | PostCut.Travel c s C m k} := by
  unfold PostCut.Travel
  have hv : MeasurableSet {k : Shell n |
      0 < m → ∀ i, frequency c (k i) ∉ BodyPlacement.occupiedBands s (mass s m) C} := by
    by_cases hm : 0 < m
    · simpa only [hm, true_implies] using vacancy_measurable c s C m n
    · simp [hm]
  have hh : MeasurableSet {k : Shell n | threshold s < mass s m →
      (n : ℝ) ≤ r s.1 ^ 4 ∧ Body.energy c k ≤ 6 * r s.1 ∧
        ∀ i, frequency c (k i) ≤ C * r s.1 ^ (-9/10 : ℝ)} := by
    by_cases hm : threshold s < mass s m
    · simp only [hm, true_implies]
      exact (MeasurableSet.const _).inter
        ((measurableSet_le (bodyEnergy_measurable c n) measurable_const).inter
          (frequencyCeiling_measurable c n _))
    · simp [hm]
  exact hv.inter hh

/-- Measurability of the packed-output shell cut with the canonical rounded
residual energy. -/
theorem low_measurable (c : Constants) (s : IdleLaw.Setting) (n : ℕ) :
    MeasurableSet {k : Shell n | EmissionRest.Low c s k} := by
  have hr : Measurable (roundedSum c : Shell n → ℝ) := QG.Scalar.Fields.measurable_guardB c n
  change MeasurableSet {k : Shell n | (n : ℝ) ≤ r s.1 ^ 4 ∧
    Body.energy c k ∈ Icc (0.1 * r s.1) (6 * r s.1) ∧
    roundedSum c k ≤ r s.1 ^ (7/10 : ℝ) ∧ ∀ j, frequency c (k j) ≤ r s.1 ^ (9/20 : ℝ)}
  exact (MeasurableSet.const _).inter (((bodyEnergy_measurable c n) measurableSet_Icc).inter
    ((measurableSet_le hr measurable_const).inter (frequencyCeiling_measurable c n _)))

private theorem allLegs_perm {n : ℕ} (P : Space3 → Prop)
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    (∀ i, P ((k ∘ σ) i)) ↔ ∀ i, P (k i) := by
  exact ⟨fun h i => by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i),
    fun h i => h (σ i)⟩

private theorem bodyEnergy_perm (c : Constants) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    Body.energy c (k ∘ σ) = Body.energy c k :=
  Equiv.sum_comp σ (fun j => frequency c (k j))

private theorem roundedSum_perm (c : Constants) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    roundedSum c (k ∘ σ) = roundedSum c k :=
  Equiv.sum_comp σ (fun j =>
    (rounded (frequency c (k j))) ^ 2 / (1 + rounded (frequency c (k j))))

theorem travel_perm (c : Constants) (s : IdleLaw.Setting) (C : ℝ) (m : ℕ)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    PostCut.Travel c s C m (k ∘ σ) ↔ PostCut.Travel c s C m k := by
  simp only [PostCut.Travel, bodyEnergy_perm,
    allLegs_perm (fun p => frequency c p ∉ BodyPlacement.occupiedBands s (mass s m) C) σ k,
    allLegs_perm (fun p => frequency c p ≤ C * r s.1 ^ (-9/10 : ℝ)) σ k]

theorem low_perm (c : Constants) (s : IdleLaw.Setting)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Shell n) :
    EmissionRest.Low c s (k ∘ σ) ↔ EmissionRest.Low c s k := by
  simp only [EmissionRest.Low, BodyPlacement.lowLegs, bodyEnergy_perm, roundedSum_perm,
    allLegs_perm (fun p => frequency c p ≤ r s.1 ^ (9/20 : ℝ)) σ k]

private def cutObservable (P : ∀ n, Shell n → Prop)
    (hP : ∀ n, MeasurableSet {k | P n k})
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, P n (k ∘ σ) ↔ P n k) :
    ShellObservable ℝ where
  value n k := if P n k then 1 else 0
  measurable n := Measurable.ite (hP n) measurable_const measurable_const
  perm n σ k := if_congr (hσ n σ k) rfl rfl

variable {c : Constants} (x : Realized c)

private def shellProjection (A : ShellObservable ℝ) : Op x.H :=
  (A.spectral (visitSectors x)).P {1}

private theorem shellProjection_project (A : ShellObservable ℝ) :
    Body.project (shellProjection x A) := by
  let E := A.spectral (visitSectors x)
  have h₁ : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  exact ⟨E.symm _ h₁, (E.inter _ _ h₁ h₁).symm.trans (congrArg E.P (inter_self _))⟩

private theorem shellProjection_norm (A : ShellObservable ℝ) :
    ‖shellProjection x A‖ ≤ 1 := by
  let E := A.spectral (visitSectors x)
  have h₁ : MeasurableSet ({1} : Set ℝ) := measurableSet_singleton _
  change ‖E.P {1}‖ ≤ 1
  rw [← boundedInd _ h₁]
  apply boundedNorm _ (indBB h₁) zero_le_one
  intro k
  by_cases h : k ∈ ({1} : Set ℝ) <;> simp [ind, h]

private theorem shellProjection_wave (P : ∀ n, Shell n → Prop)
    (hP : ∀ n, MeasurableSet {k | P n k})
    (hσ : ∀ n (σ : Equiv.Perm (Fin n)) k, P n (k ∘ σ) ↔ P n k)
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (shellProjection x (cutObservable P hP hσ) v) k =
      if P n k then x.F.wave n v k else 0 := by
  filter_upwards [(cutObservable P hP hσ).spectral_event (visitSectors x) {1}
    (measurableSet_singleton _) n v] with k hk
  change x.F.wave n (shellProjection x (cutObservable P hP hσ) v) k =
    (if (cutObservable P hP hσ).value n k ∈ ({1} : Set ℝ) then x.F.wave n v k else 0) at hk
  rw [hk]
  by_cases h : P n k <;> simp [cutObservable, h]

private def travelObservable (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) : ShellObservable ℝ :=
  cutObservable (fun _ k => PostCut.Travel c s C m k) (travel_measurable c s C m)
    (fun _ => travel_perm c s C m)

private def lowObservable (s : IdleLaw.Setting) : ShellObservable ℝ :=
  cutObservable (fun _ k => EmissionRest.Low c s k) (low_measurable c s)
    (fun _ => low_perm c s)

/-- The permitted travelling wave before body packing. -/
def beforeCut (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) : Op x.H :=
  shellProjection x (travelObservable (c := c) s C m)

/-- The packed output cut. The upper branch is the identity. -/
def afterCut (s : IdleLaw.Setting) (m : ℕ) : Op x.H :=
  if threshold s < mass s m then 1 else shellProjection x (lowObservable (c := c) s)

theorem beforeCut_project (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) :
    Body.project (beforeCut x s C m) :=
  shellProjection_project x _

theorem beforeCut_norm (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) :
    ‖beforeCut x s C m‖ ≤ 1 :=
  shellProjection_norm x _

theorem afterCut_project (s : IdleLaw.Setting) (m : ℕ) :
    Body.project (afterCut x s m) := by
  unfold afterCut
  split
  · simp [Body.project, IsSelfAdjoint]
  · exact shellProjection_project x _

theorem afterCut_norm (s : IdleLaw.Setting) (m : ℕ) :
    ‖afterCut x s m‖ ≤ 1 := by
  unfold afterCut
  split
  · exact ContinuousLinearMap.norm_id_le
  · exact shellProjection_norm x _

theorem beforeCut_spec (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) (v : x.H.E) :
    PostCut.Before x s C m v (beforeCut x s C m v) := by
  intro n
  exact shellProjection_wave x _ _ _ n v

theorem afterCut_spec (s : IdleLaw.Setting) (m : ℕ) (v : x.H.E) :
    PostCut.After x s m v (afterCut x s m v) := by
  unfold PostCut.After
  by_cases hm : threshold s < mass s m
  · simp [afterCut, hm]
  · rw [ite_eq_right hm, afterCut, ite_eq_right hm]
    intro n
    exact shellProjection_wave x _ _ _ n v

theorem beforeCut_iff (s : IdleLaw.Setting) (C : ℝ) (m : ℕ) (v w : x.H.E) :
    PostCut.Before x s C m v w ↔ w = beforeCut x s C m v := by
  constructor
  · intro hw
    apply (visitSectors x).ext
    intro n
    filter_upwards [hw n, beforeCut_spec x s C m v n] with k hk hcut
    exact hk.trans hcut.symm
  · rintro rfl
    exact beforeCut_spec x s C m v

theorem afterCut_iff (s : IdleLaw.Setting) (m : ℕ) (v w : x.H.E) :
    PostCut.After x s m v w ↔ w = afterCut x s m v := by
  constructor
  · intro hw
    have hcut := afterCut_spec x s m v
    unfold PostCut.After at hw hcut
    by_cases hm : threshold s < mass s m
    · rw [ite_eq_left hm] at hw hcut
      exact hw.trans hcut.symm
    · rw [ite_eq_right hm] at hw hcut
      apply (visitSectors x).ext
      intro n
      filter_upwards [hw n, hcut n] with k hk ha
      exact hk.trans ha.symm
  · rintro rfl
    exact afterCut_spec x s m v

theorem beforeCut_vacant (s : IdleLaw.Setting) (C : ℝ) {m : ℕ} (hm : 0 < m) (v : x.H.E) :
    BodyPlacement.Vacant x (beforeCut x s C m v) (BodyPlacement.occupiedBands s (mass s m) C) := by
  intro n
  filter_upwards [beforeCut_spec x s C m v n] with k hk j hj
  by_cases h : PostCut.Travel c s C m k
  · exact h.1 hm
  · simp [hk, h] at hj

theorem beforeCut_highTravel (s : IdleLaw.Setting) (C : ℝ) {m : ℕ}
    (hm : threshold s < mass s m) (v : x.H.E) :
    BodyPlacement.HighTravel x s C (beforeCut x s C m v) := by
  intro n
  filter_upwards [beforeCut_spec x s C m v n] with k hk j hj
  by_cases h : PostCut.Travel c s C m k
  · exact h.2 hm
  · simp [hk, h] at hj

theorem afterCut_lowRest (s : IdleLaw.Setting) {m : ℕ} (hm : ¬threshold s < mass s m) (v : x.H.E) :
    BodyPlacement.LowRest x s (afterCut x s m v) := by
  have hw := afterCut_spec x s m v
  rw [PostCut.After, ite_eq_right hm] at hw
  intro n
  filter_upwards [hw n] with k hk j hj
  by_cases h : EmissionRest.Low c s k
  · exact h
  · simp [hk, h] at hj

/-- The true realized energy graph read on every original Fock shell. -/
theorem realizedEnergy_graph (v z : x.H.E) :
    Graph x.F.energy.operator v z ↔ ∀ n, ∀ᵐ k ∂volume,
      x.F.wave n z k = freq (freeTotal c.hbar k).1 • x.F.wave n v k := by
  let S := visitSectors x
  let q (i : WaveIndex) (k : Shell i.1) := (freeTotal c.hbar k).1
  have hq (i : WaveIndex) : Measurable (q i) :=
    measurable_fst.comp ((ShellObservable.charge c.hbar).measurable i.1)
  have hp (U : Set ℝ) (hU : MeasurableSet U) (u : x.H.E) (i : WaveIndex) :
      ∀ᵐ k ∂waveMeasure i, S.coordinate i (x.F.energy.P U u) k =
        if q i k ∈ U then S.coordinate i u k else 0 := by
    rw [x.F.totalEnergy U hU]
    let A : Set Four := Prod.fst ⁻¹' U
    filter_upwards [S.coordinate_ae i (x.F.charge.P A u), S.coordinate_ae i u,
      x.F.particles A (measurable_fst hU) i.1 u] with k hcut hraw hparticles
    change S.coordinate i (x.F.charge.P A u) k = x.F.wave i.1 (x.F.charge.P A u) k i.2 at hcut
    change S.coordinate i u k = x.F.wave i.1 u k i.2 at hraw
    rw [hcut, hparticles]
    by_cases h : q i k ∈ U <;> simp [A, q, ← hraw, h]
  change Graph (x.F.energy.mult freq) v z ↔ _
  rw [QG.Spectral.sectorGraph S.coordinate_sum hq hp freqMeas v z]
  constructor
  · intro h n
    refine (ae_all_iff.2 fun j : Spins n => ?_).mono fun k hk => funext hk
    filter_upwards [h ⟨n,j⟩, S.coordinate_ae ⟨n,j⟩ v, S.coordinate_ae ⟨n,j⟩ z]
      with k hk hv hz
    exact hz.symm.trans (hk.trans (congrArg (freq (freeTotal c.hbar k).1 * ·) hv))
  · intro h i
    filter_upwards [h i.1, S.coordinate_ae i v, S.coordinate_ae i z] with k hk hv hz
    exact hz.trans ((congrFun hk i.2).trans (congrArg (freq (q i k) * ·) hv.symm))

private theorem diagonal_energy_graph (P : Op x.H) (T : ∀ n, Shell n → Prop)
    (hP : ∀ n v, ∀ᵐ k ∂volume, x.F.wave n (P v) k = if T n k then x.F.wave n v k else 0)
    {v z : x.H.E} (hz : Graph x.F.energy.operator v z) :
    Graph x.F.energy.operator (P v) (P z) := by
  apply (realizedEnergy_graph x _ _).mpr
  intro n
  filter_upwards [hP n v, hP n z, (realizedEnergy_graph x _ _).mp hz n] with k hv hw hk
  by_cases h : T n k <;> simp [hv, hw, hk, h]

theorem beforeCut_energy_graph (s : IdleLaw.Setting) (C : ℝ) (m : ℕ)
    {v z : x.H.E} (hz : Graph x.F.energy.operator v z) :
    Graph x.F.energy.operator (beforeCut x s C m v) (beforeCut x s C m z) :=
  diagonal_energy_graph x _ (fun _ k => PostCut.Travel c s C m k)
    (fun n u => beforeCut_spec x s C m u n) hz

theorem afterCut_energy_graph (s : IdleLaw.Setting) (m : ℕ)
    {v z : x.H.E} (hz : Graph x.F.energy.operator v z) :
    Graph x.F.energy.operator (afterCut x s m v) (afterCut x s m z) := by
  unfold afterCut
  split
  · simpa using hz
  · exact diagonal_energy_graph x _ (fun _ k => EmissionRest.Low c s k)
      (fun n u => shellProjection_wave x _ _ _ n u) hz

end QG.Scalar.Microscopic.PhysicalPostCut
