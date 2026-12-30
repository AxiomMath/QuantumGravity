import QG.Scalar.BlackHoles.Binding.Vacancies.BindingPhysicalInsert
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyBanks

/-! Physical old and late successor copies on the exact canonical unit strips. -/

noncomputable section

open QG.ScalarModel QG.Canonical.BindingRanges MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Binding.MovingVacancyCopies

open BindingFrameBankInsert (Plan)
open BindingPhysicalInsert (PlansAtRadius)
open BindingPhysicalSource (SourceAtRadius)
open private strip_bounded strip_positive from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFrameBankInsert

/-- Keys for the two successor chains. Their canonical windows are unit strips. -/
inductive CopyKey where
  | old (j depth : ℕ)
  | late (j depth : ℕ)

def CopyKey.patch : CopyKey → MovingPatch
  | .old j d => .oldCopy j d
  | .late j d => .lateCopy j d

theorem CopyKey.patch_injective : Function.Injective CopyKey.patch := by
  intro a b h
  cases a <;> cases b <;> simp_all [CopyKey.patch]

def CopyKey.strip (old late : ℕ → ℕ) : CopyKey → ℕ
  | .old j _ => old j
  | .late j _ => late j

theorem CopyKey.window_eq (key : CopyKey) (old late : ℕ → ℕ) (defect : ℕ → ℝ) :
    key.patch.window old late defect = stripWindow (key.strip old late) := by
  cases key <;> rfl

/-- Assign every internal Haar basis coordinate to its own canonical slot. -/
def label (key : CopyKey) : BindingSourceBasis.index ↪ ℕ :=
  (show BindingSourceBasis.index ↪ (MovingPatch × ℕ) from
    ⟨fun k => (key.patch, BindingSourceBasis.slot k),
      fun _ _ h => BindingSourceBasis.slot.injective (congrArg Prod.snd h)⟩).trans
    MovingVacancyBanks.label

variable (old late : ℕ → ℕ) (key : CopyKey) {radius : ℝ}

/-- Both parities use the exact same unit strip and the canonical label of
each internal coefficient. -/
def plans (hRecoil : stripWindow (key.strip old late) ×ˢ Metric.ball (0 : Space3) radius ⊆
    vacancyRegion (stripWindow (key.strip old late))) : PlansAtRadius radius where
  plan even :=
    { strip := key.strip old late
      label := label key
      even := even
      radius := radius
      bin := stripWindow (key.strip old late)
      in_strip := subset_rfl
      measured := measurableSet_Ico
      bounded := strip_bounded _
      positive := strip_positive _
      recoil := hRecoil }
  parity _ := rfl
  radius _ := rfl
  window := rfl
  labels := rfl

variable {c : Constants} {x : Realized c} (Q : SourceAtRadius (x := x) radius)
  (hRecoil : stripWindow (key.strip old late) ×ˢ Metric.ball (0 : Space3) radius ⊆
    vacancyRegion (stripWindow (key.strip old late)))

/-- The physical copy preserves all source multiplicities and both parities. -/
def embedding : Q.space →ₗᵢ[ℂ] x.H.E :=
  BindingPhysicalInsert.embedding (plans old late key hRecoil) Q

theorem momentum {U : Set Space3} (hU : MeasurableSet U) (v : Q.space) :
    RowMomentum.cut x U (embedding old late key Q hRecoil v) =
      embedding old late key Q hRecoil ⟨RowMomentum.cut x U v.val, Q.momentum U hU v.property⟩ :=
  BindingPhysicalInsert.momentum (plans old late key hRecoil) Q hU v

theorem rotation (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v : Q.space) :
    x.F.boost A (embedding old late key Q hRecoil v) =
      embedding old late key Q hRecoil ⟨x.F.boost A v.val, Q.rotation A hA v.property⟩ :=
  BindingPhysicalInsert.rotation (plans old late key hRecoil) Q A hA v

theorem mate (v : Q.space) :
    x.θ.boundary.symmetry.mate (embedding old late key Q hRecoil v) =
      embedding old late key Q hRecoil ⟨x.θ.boundary.symmetry.mate v.val, Q.mate v.property⟩ :=
  BindingPhysicalInsert.mate (plans old late key hRecoil) Q v

theorem sign (v : Q.space) :
    x.θ.boundary.symmetry.sign (embedding old late key Q hRecoil v) =
      embedding old late key Q hRecoil ⟨x.θ.boundary.symmetry.sign v.val, Q.sign v.property⟩ :=
  BindingPhysicalInsert.sign (plans old late key hRecoil) Q v

theorem energy (defect : ℕ → ℝ) (v : Q.space) :
    x.F.energy.P ((fun e : ℝ => (c.length / c.hbar) * e) ⁻¹' key.patch.window old late defect)
        (embedding old late key Q hRecoil v) =
      embedding old late key Q hRecoil v := by
  rw [key.window_eq]
  exact BindingPhysicalInsert.energy (plans old late key hRecoil) Q measurableSet_Ico
    (fun _ => subset_rfl) v

/-- The countable sum over the canonical multiplicity slots, including zero
in any slot not used by the internal basis. -/
theorem patchSum (defect : ℕ → ℝ) (v : Q.space) :
    ∃ f : ℕ → x.H.E, HasSum f (embedding old late key Q hRecoil v) ∧ ∀ k,
      (MovingVacancyBanks.copy x old late defect key.patch k).reads (f k) := by
  cases key with
  | old j depth =>
    exact BindingPhysicalInsert.patch_hasSum_indexed (plans old late (.old j depth) hRecoil)
      Q BindingSourceBasis.slot (MovingVacancyBanks.copy x old late defect (.oldCopy j depth))
      (fun _ => rfl) v
  | late j depth =>
    exact BindingPhysicalInsert.patch_hasSum_indexed (plans old late (.late j depth) hRecoil)
      Q BindingSourceBasis.slot (MovingVacancyBanks.copy x old late defect (.lateCopy j depth))
      (fun _ => rfl) v

theorem reads (defect : ℕ → ℝ) (v : Q.space) :
    (MovingVacancyBanks.bank x old late defect key.patch).reads (embedding old late key Q hRecoil v) := by
  obtain ⟨f, hSum, hReads⟩ := patchSum old late key Q hRecoil defect v
  exact MovingVacancyBanks.reads_hasSum x old late defect key.patch id hSum hReads

theorem orthogonal {other : CopyKey} {radius' : ℝ} (R : SourceAtRadius (x := x) radius')
    (hOther : stripWindow (other.strip old late) ×ˢ Metric.ball (0 : Space3) radius' ⊆
      vacancyRegion (stripWindow (other.strip old late)))
    (hne : key ≠ other) (v : Q.space) (w : R.space) :
    ⟪embedding old late key Q hRecoil v, embedding old late other R hOther w⟫_ℂ = 0 := by
  apply BindingPhysicalInsert.orthogonal_of_labels
  intro _ _ k l h
  have h' : MovingVacancyBanks.label (key.patch, BindingSourceBasis.slot k) =
      MovingVacancyBanks.label (other.patch, BindingSourceBasis.slot l) := h
  exact hne (CopyKey.patch_injective (congrArg Prod.fst (MovingVacancyBanks.label.injective h')))

end QG.Scalar.Binding.MovingVacancyCopies
