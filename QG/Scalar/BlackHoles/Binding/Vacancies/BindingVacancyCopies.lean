import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalInsert

/-! Physical vacancy copies for admitted first rows and refined assigned bins. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.BindingRanges MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.BindingVacancyCopies

open BindingPhysicalSource (MovingSymmetries)
open BindingPhysicalInsert (Plans)

variable {c : Constants} {b : Radius} {p : Body.Calibration b} {x : Realized c} {j : ℕ}
  (G : FixedCompression.Inputs p x j) (S : MovingSymmetries G)

/-- The physical first vacancy uses its whole designated strip. -/
def firstPlans (m d : ℕ) (hm : 1024 ≤ m) : Plans m where
  plan even := BindingFrameBankInsert.first m d BindingSourceBasis.slot even
    (BindingHeadGeometry.radius m) (BindingHeadGeometry.firstStrip_recoilBall hm)
  parity _ := rfl
  radius _ := rfl
  window := rfl
  labels := rfl

/-- The physical assigned vacancy uses the same log bin as its source. -/
def assignedPlans (a : BindingHeadBins.Index) (d : ℕ) (hm : 1024 ≤ a.1)
    (hI : (stripWindow a.2.1 ∩ RowTableBlocks.window a.1).Nonempty) : Plans a.1 where
  plan even := BindingFrameBankInsert.assigned a.2.1 a.1 d a.2.2 BindingSourceBasis.slot even
    (BindingHeadGeometry.radius a.1)
    (fun _ h => BindingHeadGeometry.assignedStrip_recoilBall hm hI
      ⟨BindingHeadGeometry.bin_subset a.2.1 a.2.2 h.1, h.2⟩)
  parity _ := rfl
  radius _ := rfl
  window := rfl
  labels := rfl

def first (m d : ℕ) (hm : 1024 ≤ m) : (G.fixedRow m).range →ₗᵢ[ℂ] x.H.E :=
  BindingPhysicalInsert.embedding (firstPlans m d hm) (BindingPhysicalSource.first G S m hm)

def assigned (a : BindingHeadBins.Index) (d : ℕ) (hm : 1024 ≤ a.1)
    (hI : (stripWindow a.2.1 ∩ RowTableBlocks.window a.1).Nonempty) :
    BindingHeadBins.component G a →ₗᵢ[ℂ] x.H.E :=
  BindingPhysicalInsert.embedding (assignedPlans a d hm hI) (BindingPhysicalSource.assigned G S a hm)

theorem first_patchSum (m d : ℕ) (hm : 1024 ≤ m) (v : (G.fixedRow m).range) :
    ∃ f : ℕ → x.H.E, HasSum f (first G S m d hm v) ∧ ∀ k,
      (vacancyFramePatch x (stripWindow (BindingHeadSupport.firstStrip m))
        (BindingVacancyBanks.firstLabel ((m, d), k))).reads (f k) :=
  BindingPhysicalInsert.patch_hasSum_indexed (firstPlans m d hm)
    (BindingPhysicalSource.first G S m hm) BindingSourceBasis.slot _ (fun _ => rfl) v

theorem assigned_patchSum (a : BindingHeadBins.Index) (d : ℕ) (hm : 1024 ≤ a.1)
    (hI : (stripWindow a.2.1 ∩ RowTableBlocks.window a.1).Nonempty)
    (v : BindingHeadBins.component G a) :
    ∃ f : ℕ → x.H.E, HasSum f (assigned G S a d hm hI v) ∧ ∀ k,
      (vacancyFramePatch x (stripWindow a.2.1)
        (BindingVacancyBanks.assignedLabel
          ((a.2.1, a.1, d), BindingVacancyBanks.assignedSlot a.2.1 (a.2.2, k)))).reads (f k) :=
  BindingPhysicalInsert.patch_hasSum_indexed (assignedPlans a d hm hI)
    (BindingPhysicalSource.assigned G S a hm) BindingSourceBasis.slot _ (fun _ => rfl) v

theorem first_reads (m d : ℕ) (hm : 1024 ≤ m) (v : (G.fixedRow m).range) :
    (BindingVacancyBanks.firstVacancy x m d).reads (first G S m d hm v) := by
  obtain ⟨f, hSum, hReads⟩ := first_patchSum G S m d hm v
  exact BindingVacancyBanks.first_reads_hasSum x m d hSum hReads

theorem assigned_energy (a : BindingHeadBins.Index) (d : ℕ) (hm : 1024 ≤ a.1)
    (hI : (stripWindow a.2.1 ∩ RowTableBlocks.window a.1).Nonempty)
    (v : BindingHeadBins.component G a) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' BindingHeadBins.window a.2)
      (assigned G S a d hm hI v) = assigned G S a d hm hI v :=
  BindingPhysicalInsert.energy (assignedPlans a d hm hI) (BindingPhysicalSource.assigned G S a hm)
    measurableSet_Ico (fun _ => subset_rfl) v

theorem assigned_orthogonal (a a' : BindingHeadBins.Index) (d d' : ℕ)
    (h : (d, a) ≠ (d', a')) (hm : 1024 ≤ a.1) (hm' : 1024 ≤ a'.1)
    (hI : (stripWindow a.2.1 ∩ RowTableBlocks.window a.1).Nonempty)
    (hI' : (stripWindow a'.2.1 ∩ RowTableBlocks.window a'.1).Nonempty)
    (v : BindingHeadBins.component G a) (w : BindingHeadBins.component G a') :
    ⟪assigned G S a d hm hI v, assigned G S a' d' hm' hI' w⟫_ℂ = 0 := by
  apply BindingPhysicalInsert.orthogonal_of_labels
  rintro even odd k l he
  have he' := BindingVacancyBanks.assignedLabel.injective he
  obtain ⟨hLevel, hSlot⟩ := Prod.mk.inj he'
  obtain ⟨hi, hmd⟩ := Prod.mk.inj hLevel
  obtain ⟨hmEq, hd⟩ := Prod.mk.inj hmd
  have ha : a = a' := by
    obtain ⟨m, i, b⟩ := a
    obtain ⟨m', i', b'⟩ := a'
    change i = i' at hi
    change m = m' at hmEq
    subst m'
    subst i'
    have hb := (Prod.mk.inj ((BindingVacancyBanks.assignedSlot i).injective hSlot)).1
    change b = b' at hb
    subst b'
    rfl
  exact h (Prod.ext hd ha)

end QG.Scalar.Binding.BindingVacancyCopies
