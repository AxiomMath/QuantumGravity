import QG.ScalarModel.OneDate
import QG.Canonical.Stations

/-! Volume III · Access, budgets and delivery at a single date on the selected diamond. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section OneDate
open QG.ScalarModel.Null QG.Canonical.Null Stations
namespace Comm
open QG.ScalarModel.Comm

variable {c : Constants} {x : Realized c} {e : Background x} {H : Harmonics}
  {b C : ℝ} {z : Label} {D : Diamond e b z} {positive : Bool}

def openAccess (H : Harmonics) (D : Diamond e b z) (A : Set Profile) :=
  A = {Y | completed D.B Y} ∨
    ∃ (I : Set ℝ) (O : Disk), IsOpen I ∧ I.Nonempty ∧ closure I ⊆ Set.Ioo 0 D.B ∧
      patch H D I O ⊆ A ∧ A ⊆ {Y | completed D.B Y}

def budgets (w : Field x) (S : History → Tangent) (V : Inverse H D positive C) :=
  ∀ A, openAccess H D A → ∀ K, IsCompact K → K ⊆ D.slab →
    ∀ ε ∈ Set.Ico (0:ℝ) 1, ∀ r > 1,
      ∃ κ > (0:ℝ), ∀ᶠ m in atTop, ∀ B ∈ Set.Icc (m/r) (r*m), ∀ t ∈ K,
        sizes x (atMark w V S (B*c.length/b) t A) ε κ m

def delivery (w : Field x) (e : Background x) (S : History → Tangent)
    {χ : Test} (P : Prior e χ b H) :=
  (∀ θ : P.box, budgets w S (P.right θ.val θ.property)) ∧
    ∃ (D : Diamond e b 0) (V : Inverse H D false P.C), AtFace w S V ∧ budgets w S V ∧
    let M := fun B => atMark w V S (B*c.length/b) 0 {Y | completed D.B Y}
    sharp x M ∧ (∀ B > (0:ℝ), insideOutside x B (M B))
where
  insideOutside {c : Constants} (x : Realized c) (B : ℝ) (M : Algebra x.H) :=
    BH.inside x B ⊆ M ∧ M ⊆ commutant (BH.outside x B)

end Comm

def OneDate {c : Constants} {x : Realized c} (w : Field x) (e : Background x)
    (S : History → Tangent) :=
  ∃ H : Harmonics, ∀ χ, Completion χ → ∀ᶠ a in 𝓝[>] (0:ℝ),
    ∃ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ P : Prior e χ b H,
      P.center = (Real.pi*c.G*η^2,a) ∧ BothFaces w S P ∧ Comm.delivery w e S P

end OneDate

end QG.Canonical
