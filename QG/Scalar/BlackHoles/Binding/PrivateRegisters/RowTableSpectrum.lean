import QG.Boson.Diagonal
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowProjections
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTablePrice

/-! The Fock table spectrum at one canonical scale and its restriction to a
closed copy row. Its cuts have exactly the canonical section ranges. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators InnerProductSpace Topology
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)
open QG.Scalar.Binding.RowProjections (row rowProjection rowRange)
open QG.Scalar.Binding.RowTablePrice (tablePrice tablePrice_perm measurable_tablePrice sectionWave_eq_cut)

namespace QG.Scalar.Binding.RowTableSpectrum

variable {c : Constants} {radius : Radius} (p : Body.Calibration radius) (x : Realized c)

/-- The price is the same measurable, permutation-invariant function on each
spin component of a momentum shell. -/
def observable (m : ℕ) : QG.Boson.ShellObservable ℝ where
  value _ := tablePrice p c m
  measurable n := measurable_tablePrice p c m n
  perm _ τ w := tablePrice_perm p c m w τ

/-- The canonical momentum-shell realization of the field space. -/
def sectors : QG.Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩

/-- The actual Fock spectral measure of the table symbol at scale `m`. -/
def spectrum (m : ℕ) : Spectrum x.H := (observable (c := c) p m).spectral (sectors x)

private theorem shell_wave_event (A : QG.Boson.ShellObservable ℝ) {U : Set ℝ}
    (hU : MeasurableSet U) (n : ℕ) (v : x.H.E) :
    ∀ᵐ w ∂volume, x.F.wave n ((A.spectral (sectors x)).P U v) w =
      if A.value n w ∈ U then x.F.wave n v w else 0 :=
  A.spectral_event (sectors x) U hU n v

/-- Each price cut is multiplication by the corresponding indicator, almost
everywhere in the canonical momentum-shell measure. -/
theorem wave_event (m : ℕ) {U : Set ℝ} (hU : MeasurableSet U) (n : ℕ) (v : x.H.E) :
    ∀ᵐ w ∂volume, x.F.wave n ((spectrum p x m).P U v) w =
      if tablePrice p c m w ∈ U then x.F.wave n v w else 0 :=
  shell_wave_event x (observable p m) hU n v

/-- A shell observable cuts the canonical sections of this row by the price set. -/
def CutsRow (A : QG.Boson.ShellObservable ℝ) (m : ℕ) (copy : Bool) : Prop :=
  ∀ {n : ℕ} (hard : Bool) (U : Set ℝ) (g : Space3 → Sector n) (w : Shell (n + 3)) (σ : Spins (n + 3)),
    Body.sectionWave p x (scale m) copy hard U g w σ =
      if A.value (n + 3) w ∈ U then Body.sectionWave p x (scale m) copy hard Set.univ g w σ else 0

theorem observable_cutsRow {m : ℕ} (hm : 1024 ≤ m) (copy : Bool) :
    CutsRow p x (observable (c := c) p m) m copy :=
  fun hard U g w σ => sectionWave_eq_cut p c hm copy hard U g w σ

/-- Agreement with the table price on the support of every unfiltered
section suffices for all price cuts on the row. -/
theorem cutsRow_of_agrees (A : QG.Boson.ShellObservable ℝ) {m : ℕ} (hm : 1024 ≤ m)
    (copy : Bool)
    (hA : ∀ {n : ℕ} {hard : Bool} {g : Space3 → Sector n} {w : Shell (n + 3)} {σ : Spins (n + 3)},
      Body.sectionWave p x (scale m) copy hard Set.univ g w σ ≠ 0 →
        A.value (n + 3) w = tablePrice p c m w) :
    CutsRow p x A m copy := by
  intro n hard U g w σ
  rw [sectionWave_eq_cut p c hm copy hard U g w σ]
  by_cases h : Body.sectionWave p x (scale m) copy hard Set.univ g w σ = 0
  · simp only [h, ite_self]
  · simp only [hA h]

private def generators (m : ℕ) (copy : Bool) (U : Set ℝ) : Set x.H.E :=
  {v | ∃ (n : ℕ) (g : Space3 → Sector n) (hard : Bool),
    (∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g}

/-- The closed submodule with underlying set `BindingRanges.rowSpan`. -/
def rowSubmodule (m : ℕ) (copy : Bool) (U : Set ℝ) : Submodule ℂ x.H.E :=
  (Submodule.span ℂ (generators p x m copy U)).topologicalClosure

theorem rowSubmodule_coe (m : ℕ) (copy : Bool) (U : Set ℝ) :
    (rowSubmodule p x m copy U : Set x.H.E) = rowSpan x p m copy U := by
  rw [rowSubmodule, Submodule.topologicalClosure_coe]
  rfl

private theorem rowSubmodule_closed (m : ℕ) (copy : Bool) (U : Set ℝ) :
    IsClosed (rowSubmodule p x m copy U : Set x.H.E) :=
  Submodule.isClosed_topologicalClosure _

private theorem sectionWave_residual_cut (m : ℕ) (copy hard : Bool) (U : Set ℝ)
    {n : ℕ} (g : Space3 → Sector n) :
    Body.sectionWave p x (scale m) copy hard U g =
      Body.sectionWave p x (scale m) copy hard Set.univ
        (fun q k σ => if Body.price p c (scale m) hard k ∈ U then g q k σ else 0) := by
  funext w σ
  unfold Body.sectionWave
  refine Finset.sum_congr rfl fun τ _ => ?_
  dsimp only
  simp only [Set.mem_univ, and_true]
  by_cases h : Body.price p c (scale m) hard (w ∘ fun i : Fin n => τ (Fin.castAdd 3 i)) ∈ U
  · simp only [h, and_true, ite_true]
  · simp only [h, and_false, ite_false, mul_zero, ite_self]

private theorem rowSubmodule_le (m : ℕ) (copy : Bool) (U : Set ℝ) :
    rowSubmodule p x m copy U ≤ rowSubmodule p x m copy Set.univ := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (rowSubmodule_closed p x m copy _)
  rintro v ⟨n, g, hard, hzero, hwave⟩
  let gU : Space3 → Sector n := fun q k σ => if Body.price p c (scale m) hard k ∈ U then g q k σ else 0
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, gU, hard, hzero, ?_⟩)
  exact hwave.trans (ae_of_all _ (congrFun (sectionWave_residual_cut p x m copy hard U g)))

private theorem cut_generators {A : QG.Boson.ShellObservable ℝ} {m : ℕ} {copy : Bool}
    (hcut : CutsRow p x A m copy) {U : Set ℝ} (hU : MeasurableSet U) :
    Set.MapsTo ((A.spectral (sectors x)).P U)
      (generators p x m copy Set.univ) (generators p x m copy U) := by
  rintro v ⟨n, g, hard, hzero, hwave⟩
  refine ⟨n, g, hard, ?_, ?_⟩
  · intro j hj
    filter_upwards [shell_wave_event x A hU j v, hzero j hj] with w he hz
    simp only [he, hz, Pi.zero_apply, ite_self]
  · filter_upwards [shell_wave_event x A hU (n + 3) v, hwave] with w he hw
    rw [he, hw]
    funext σ
    by_cases h : A.value (n + 3) w ∈ U <;>
      simp only [hcut hard U g w σ, h, ite_true, ite_false, Pi.zero_apply]

/-- The Fock cut sends the closed unfiltered row into the closed filtered row. -/
theorem cut_maps_row_of_cut {A : QG.Boson.ShellObservable ℝ} {m : ℕ} {copy : Bool}
    (hcut : CutsRow p x A m copy) {U : Set ℝ} (hU : MeasurableSet U) :
    Set.MapsTo ((A.spectral (sectors x)).P U) (rowSubmodule p x m copy Set.univ : Set x.H.E)
      (rowSubmodule p x m copy U : Set x.H.E) := by
  let T := (A.spectral (sectors x)).P U
  show rowSubmodule p x m copy Set.univ ≤ (rowSubmodule p x m copy U).comap T.toLinearMap
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) ?_
  · intro v hv
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (cut_generators p x hcut hU hv))
  · exact (rowSubmodule_closed p x m copy U).preimage T.continuous

private theorem cut_fixes_generator {A : QG.Boson.ShellObservable ℝ} {m : ℕ} {copy : Bool}
    (hcut : CutsRow p x A m copy) {U : Set ℝ} (hU : MeasurableSet U)
    {v : x.H.E} (hv : v ∈ generators p x m copy U) :
    (A.spectral (sectors x)).P U v = v := by
  obtain ⟨n, g, hard, hzero, hwave⟩ := hv
  apply (sectors x).ext
  intro j
  by_cases hj : j = n + 3
  · subst j
    filter_upwards [shell_wave_event x A hU (n + 3) v, hwave] with w he hw
    change x.F.wave (n + 3) ((A.spectral (sectors x)).P U v) w = x.F.wave (n + 3) v w
    rw [he, hw]
    by_cases h : A.value (n + 3) w ∈ U
    · exact ite_eq_left h
    · rw [ite_eq_right h]
      funext σ
      simpa only [h, ite_false, Pi.zero_apply] using (hcut hard U g w σ).symm
  · filter_upwards [shell_wave_event x A hU j v, hzero j hj] with w he hz
    change x.F.wave j ((A.spectral (sectors x)).P U v) w = x.F.wave j v w
    simp only [he, hz, Pi.zero_apply, ite_self]

/-- Every vector of the closed filtered row is fixed by the price cut. -/
theorem cut_fixes_row_of_cut {A : QG.Boson.ShellObservable ℝ} {m : ℕ} {copy : Bool}
    (hcut : CutsRow p x A m copy) {U : Set ℝ} (hU : MeasurableSet U)
    {v : x.H.E} (hv : v ∈ rowSubmodule p x m copy U) : (A.spectral (sectors x)).P U v = v := by
  let T : Op x.H := (A.spectral (sectors x)).P U - 1
  have hle : rowSubmodule p x m copy U ≤ T.toLinearMap.ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) T.isClosed_ker
    intro w hw
    change (A.spectral (sectors x)).P U w - w = 0
    exact sub_eq_zero.mpr (cut_fixes_generator p x hcut hU hw)
  exact sub_eq_zero.mp (hle hv)

private theorem mem_row {first m : ℕ} (hf : first ≤ m) (copy : Bool) (v : x.H.E) :
    row x p first m copy v ∈ rowSubmodule p x m copy Set.univ := by
  change row x p first m copy v ∈ (rowSubmodule p x m copy Set.univ : Set x.H.E)
  rw [rowSubmodule_coe, ← rowRange x p first m hf copy]
  exact ⟨v, rfl⟩

private theorem row_fixes {first m : ℕ} (hf : first ≤ m) (copy : Bool) {v : x.H.E}
    (hv : v ∈ rowSubmodule p x m copy Set.univ) : row x p first m copy v = v := by
  change v ∈ (rowSubmodule p x m copy Set.univ : Set x.H.E) at hv
  rw [rowSubmodule_coe, ← rowRange x p first m hf copy] at hv
  obtain ⟨w, rfl⟩ := hv
  exact congrArg (fun T : Op x.H => T w) (rowProjection x p first m copy).2

/-- At the installed scales each measurable Fock price cut commutes with the
orthogonal projection onto either canonical row. -/
theorem cut_commutes_row_of_cut {A : QG.Boson.ShellObservable ℝ} {first m : ℕ} {copy : Bool}
    (hcut : CutsRow p x A m copy) (hf : first ≤ m) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute (row x p first m copy) ((A.spectral (sectors x)).P U) := by
  let R := row x p first m copy
  let T := (A.spectral (sectors x)).P U
  have h : R * (T * R) = T * R := by
    ext v
    change R (T (R v)) = T (R v)
    apply row_fixes p x hf copy
    exact rowSubmodule_le p x m copy U (cut_maps_row_of_cut p x hcut hU (mem_row p x hf copy v))
  have hR : star R = R := (rowProjection x p first m copy).1.star_eq
  have hT : star T = T := ((A.spectral (sectors x)).symm U hU).star_eq
  have h' : (R * T) * R = R * T := by
    simpa only [star_mul, hR, hT] using congrArg star h
  show R * T = T * R
  exact h'.symm.trans ((mul_assoc R T R).trans h)

/-- The product is the orthogonal projection onto the closed span of the
sections filtered by that exact price set. -/
theorem cut_rowRange_of_cut {A : QG.Boson.ShellObservable ℝ} {first m : ℕ} {copy : Bool}
    (hcut : CutsRow p x A m copy) (hf : first ≤ m) {U : Set ℝ} (hU : MeasurableSet U) :
    Set.range ((A.spectral (sectors x)).P U * row x p first m copy) = rowSpan x p m copy U := by
  rw [← rowSubmodule_coe p x m copy U]
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    exact cut_maps_row_of_cut p x hcut hU (mem_row p x hf copy v)
  · intro v hv
    refine ⟨v, ?_⟩
    change (A.spectral (sectors x)).P U (row x p first m copy v) = v
    rw [row_fixes p x hf copy (rowSubmodule_le p x m copy U hv), cut_fixes_row_of_cut p x hcut hU hv]

theorem cut_commutes_row {first m : ℕ} (hm : 1024 ≤ m) (hf : first ≤ m) (copy : Bool)
    {U : Set ℝ} (hU : MeasurableSet U) : Commute (row x p first m copy) ((spectrum p x m).P U) :=
  cut_commutes_row_of_cut p x (observable_cutsRow p x hm copy) hf hU

theorem cut_rowRange {first m : ℕ} (hm : 1024 ≤ m) (hf : first ≤ m) (copy : Bool)
    {U : Set ℝ} (hU : MeasurableSet U) :
    Set.range ((spectrum p x m).P U * row x p first m copy) = rowSpan x p m copy U :=
  cut_rowRange_of_cut p x (observable_cutsRow p x hm copy) hf hU

section Restriction

variable {H : Hilbert} (A : Spectrum H) (S : Submodule ℂ H.E)
  (hS : IsClosed (S : Set H.E))

/-- A closed submodule with its inherited Hilbert structure. -/
abbrev closedSubmoduleHilbert : Hilbert where
  E := S
  complete := hS.completeSpace_coe

variable (hA : ∀ U, MeasurableSet U → ∀ v ∈ S, A.P U v ∈ S)

private def restrictEvent (U : Set ℝ) : Op (closedSubmoduleHilbert S hS) :=
  if hU : MeasurableSet U then (A.P U).restrict (hA U hU) else 0

private theorem restrictEvent_apply {U : Set ℝ} (hU : MeasurableSet U)
    (v : (closedSubmoduleHilbert S hS).E) :
    (restrictEvent A S hS hA U v : H.E) = A.P U (v : H.E) := by
  rw [restrictEvent, dite_eq_left hU]
  rfl

private def restrictedPVM : QG.Recognition.PVM (closedSubmoduleHilbert S hS) ℝ where
  P := restrictEvent A S hS hA
  unit := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    rw [restrictEvent_apply A S hS hA MeasurableSet.univ, A.unit]
    rfl
  symm U hU := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro v w
    change ⟪(restrictEvent A S hS hA U v : H.E), (w : H.E)⟫_ℂ =
      ⟪(v : H.E), (restrictEvent A S hS hA U w : H.E)⟫_ℂ
    simp only [restrictEvent_apply A S hS hA hU]
    exact (A.symm U hU).isSymmetric (v : H.E) (w : H.E)
  inter U V hU hV := by
    apply ContinuousLinearMap.ext
    intro v
    apply Subtype.ext
    change (restrictEvent A S hS hA (U ∩ V) v : H.E) =
      (restrictEvent A S hS hA U (restrictEvent A S hS hA V v) : H.E)
    rw [restrictEvent_apply A S hS hA (hU.inter hV), restrictEvent_apply A S hS hA hU,
      restrictEvent_apply A S hS hA hV, A.inter U V hU hV]
    rfl
  add D hD hdisj v := by
    have hs := A.add D hD hdisj (v : H.E)
    change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, A.P (D j) (v : H.E))
      atTop (𝓝 (A.P (⋃ j, D j) (v : H.E))) at hs
    change Tendsto (fun s : Finset ℕ => ∑ j ∈ s, restrictEvent A S hS hA (D j) v)
      atTop (𝓝 (restrictEvent A S hS hA (⋃ j, D j) v))
    apply tendsto_subtype_rng.mpr
    simpa only [Submodule.coe_sum, restrictEvent_apply A S hS hA (hD _),
      restrictEvent_apply A S hS hA (MeasurableSet.iUnion hD)] using hs
  law v := A.law (v : H.E)
  finite v := A.finite (v : H.E)
  mass v U hU := by
    change (A.law (v : H.E)).real U = ‖(restrictEvent A S hS hA U v : H.E)‖ ^ 2
    rw [restrictEvent_apply A S hS hA hU, A.mass _ _ hU]

/-- The spectral measure and maximal calculus on a closed submodule
invariant under the measurable cuts of the ambient spectrum. -/
def restrictedSpectrum : Spectrum (closedSubmoduleHilbert S hS) :=
  (restrictedPVM A S hS hA).spectral

theorem restrictedSpectrum_cut {U : Set ℝ} (hU : MeasurableSet U)
    (v : (closedSubmoduleHilbert S hS).E) :
    ((restrictedSpectrum A S hS hA).P U v : H.E) = A.P U (v : H.E) :=
  restrictEvent_apply A S hS hA hU v

end Restriction

/-- The carrier of one closed copy row, with its inherited Hilbert norm. -/
abbrev rowHilbert (m : ℕ) (copy : Bool) : Hilbert :=
  closedSubmoduleHilbert (rowSubmodule p x m copy Set.univ) (rowSubmodule_closed p x m copy Set.univ)

private theorem cut_preserves_row {m : ℕ} (hm : 1024 ≤ m) (copy : Bool) (U : Set ℝ)
    (hU : MeasurableSet U) (v : x.H.E) (hv : v ∈ rowSubmodule p x m copy Set.univ) :
    (spectrum p x m).P U v ∈ rowSubmodule p x m copy Set.univ :=
  rowSubmodule_le p x m copy U
    (cut_maps_row_of_cut p x (observable_cutsRow p x hm copy) hU hv)

/-- The table spectrum on one closed copy row. -/
def rowSpectrum {m : ℕ} (hm : 1024 ≤ m) (copy : Bool) : Spectrum (rowHilbert p x m copy) :=
  restrictedSpectrum (spectrum p x m) (rowSubmodule p x m copy Set.univ)
    (rowSubmodule_closed p x m copy Set.univ) (cut_preserves_row p x hm copy)

/-- Inclusion into the field space intertwines the row and ambient table cuts. -/
theorem rowSpectrum_cut {m : ℕ} (hm : 1024 ≤ m) (copy : Bool) {U : Set ℝ} (hU : MeasurableSet U)
    (v : (rowHilbert p x m copy).E) :
    ((rowSpectrum p x hm copy).P U v : x.H.E) = (spectrum p x m).P U (v : x.H.E) :=
  restrictedSpectrum_cut (spectrum p x m) (rowSubmodule p x m copy Set.univ)
    (rowSubmodule_closed p x m copy Set.univ) (cut_preserves_row p x hm copy) hU v

/-- Lifting a restricted cut after projecting onto the row gives the ambient
product used to assemble the table cuts. -/
theorem rowSpectrum_projected_cut {first m : ℕ} (hm : 1024 ≤ m) (hf : first ≤ m) (copy : Bool)
    {U : Set ℝ} (hU : MeasurableSet U) (v : x.H.E) :
    ((rowSpectrum p x hm copy).P U ⟨row x p first m copy v, mem_row p x hf copy v⟩ : x.H.E) =
      ((spectrum p x m).P U * row x p first m copy) v :=
  rowSpectrum_cut p x hm copy hU _

end QG.Scalar.Binding.RowTableSpectrum
