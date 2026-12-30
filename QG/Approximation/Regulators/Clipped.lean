import QG.Approximation.Regulators.BandInput

/-! Continuous clipping acts only on the permanent finite list. The resolution and metric are evaluated at the original parameters. A spare band is available before any test is eligible. -/

noncomputable section
open Finset
open scoped Topology ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

variable {a b r : ℕ}

theorem continuous_parameter (a : ℕ) : Continuous (parameter (b := a)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j)

theorem continuous_box (a b : ℕ) : Continuous (boxParameters (bg := a) (bs := b)) :=
  ((continuous_parameter _).comp continuous_fst).prodMk
    ((continuous_parameter _).comp continuous_snd)

def clipBox (a b : ℕ) (x : Parameter × Parameter) : Box a b :=
  (clip a x.1.val,clip b x.2.val)

theorem continuous_clipBox (a b : ℕ) : Continuous (clipBox a b) :=
  ((continuous_clip a).comp (continuous_subtype_val.comp continuous_fst)).prodMk
    ((continuous_clip b).comp (continuous_subtype_val.comp continuous_snd))

theorem clipBox_parameters (θ : Box a b) : clipBox a b (boxParameters θ) = θ := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · exact Set.projIcc_of_mem (by simp) (θ.1 j).property
  exact Set.projIcc_of_mem (by simp) (θ.2 j).property

def BandList.clipped (A : Counts) (B : Box a b → QG.Oscillator.Entries (A.g+A.s))
    (f : Box a b → Occupation (A.g+A.s) → ℂ)
    (hB : ∀ i j, Continuous fun θ => B θ i j) (hf : ∀ i, Continuous fun θ => f θ i)
    (h : ∀ θ, BandInput (scalarSigns A.g A.s) r (B θ) (f θ)) : BandList A where
  r := r
  matrix := B ∘ clipBox a b
  f := f ∘ clipBox a b
  entries i j := (hB i j).comp (continuous_clipBox a b)
  vector i := (hf i).comp (continuous_clipBox a b)
  valid _ := h _

def BandList.idle (A : Counts) : BandList A where
  r := 0
  matrix := fun _ _ _ => 0
  f := fun _ i => if i = 0 then 1 else 0
  entries _ _ := continuous_const
  vector _ := continuous_const
  valid _ := by
    refine ⟨⟨by simp,by simp,by simp,by simp⟩,?_,?_,?_,?_,?_⟩
    · simp [finiteMatrixForm]
    · simp
    · have hz : lowBand (A.g+A.s) 0 = {0} := by
        ext i
        rw [mem_lowBand,mem_singleton]
        exact ⟨fun hi => funext fun j => Nat.eq_zero_of_le_zero
          ((occupation_le_level i j).trans hi),by intro he; simp [he]⟩
      simp [hz]
    · intro i
      split <;> simp
    intro i
    split
    · subst i
      simp [occSign]
    simp

end QG.Approximation
