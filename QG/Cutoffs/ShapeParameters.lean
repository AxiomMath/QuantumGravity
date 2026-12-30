import QG.Cutoffs.BoundedNumbers
import QG.Cutoffs.BoxFinite

/-! Auxiliary parameters free to vary arbitrarily with the cutoff.
For fixed counts all shapes are compared on one oscillator. -/

noncomputable section
open Filter
namespace QG.Cutoffs
open ScalarModel Oscillator Spectral QG.Approximation

variable {ι Ω Z : Type} {l : Filter ι}

def across (l : Filter ι) (Ω : Type) : Filter (ι × Ω) := comap Prod.fst l

theorem eventuallyAcross {P : ι × Ω → Prop} :
    (∀ᶠ x in across l Ω, P x) ↔ ∀ᶠ i in l, ∀ θ, P (i,θ) := by
  rw [across,eventually_comap]
  constructor
  · exact fun h => h.mono fun i hi θ => hi (i,θ) rfl
  · intro h
    filter_upwards [h] with i hi
    rintro ⟨x,y⟩ rfl
    exact hi y

theorem acrossFst : Tendsto Prod.fst (across l Ω) l := tendsto_comap

theorem acrossPair {α : Type} {f : Filter α} {a : α → ι} (ha : Tendsto a f l) (t : α → Ω) :
    Tendsto (fun x => (a x,t x)) f (across l Ω) :=
  tendsto_comap_iff.mpr ha

variable {H : Hilbert} {g s : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {D : ι → Dynamics H hbar}
    {B : ι → Resolution g s} {d : ι → Occupation (g+s) → ℝ}

theorem BoundedPowers.across {F : ι → Spectrum H} {X : ι → Z → H.E} (h : BoundedPowers l F X) :
    BoundedPowers (across l Ω) (fun x => F x.1) (fun x => X x.1) := by
  intro k
  obtain ⟨C,hC,h⟩ := h k
  exact ⟨C,hC,acrossFst.eventually h⟩

theorem PowerControl.numbers (P : PowerControl l hh U B D d) {Y : ι → Ω → H.E}
    (h : BoundedPowers l (profileSpectrum hh U d) Y) :
    BoundedPowers l (fun _ => number hh U) Y := by
  obtain ⟨_,_,ht⟩ := P.steps
  exact h.numbers (ht.mono fun _ => And.left)

abbrev Shapes (j : ℕ) := Shape j × Shape j

def center (j : ℕ) : Shapes j := (clip j 0,clip j 0)

abbrev shapeSite (A : Counts) {j : ℕ} (θ : Shapes j) := boxSite A.hg A.hs θ

abbrev shapeTail (A : Counts) (j : ℕ) (b : Series) :=
  degreeTail (shapeSite A (center j)) b

abbrev onShapes (A : Counts) (j : ℕ) (b : Series) := across (shapeTail A j b) (Shapes j)

abbrev axesSpace (A : Counts) := oscillatorSpace (A.g+A.s)

abbrev axesMap (A : Counts) : (axesSpace A).E ≃ₗᵢ[ℂ] Osc (A.g+A.s) :=
  LinearIsometryEquiv.refl ℂ _

end QG.Cutoffs
