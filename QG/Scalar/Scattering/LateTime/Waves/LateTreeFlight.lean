import QG.Scalar.Scattering.LateTime.Groups.LateGrouped
import QG.Scalar.Scattering.Trees.Expansion.FastTreeWalk

/-! A finite phase expansion with a sum of absolute coefficient bounds.
The error is needed only at the specified late dates. With a single
incident group it vanishes identically, including at date zero. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {n m : ℕ} {a b δ η D E : ℝ}

/-- Finite linear combinations of regular grouped terms and errors.
The group annulus [a,b] belongs to the original labels, whereas the
leg floor δ can decrease at each cubic. -/
inductive LateTreeFlight (n : ℕ) (a b δ η : ℝ) {m : ℕ} : (ℝ → Sector m) → ℝ → Prop where
  | mode {ρ : Fin m → Fin n} {u : Sector m} {D : ℝ}
      (hD : 0 ≤ D) (hp : LateTreeProfile u δ D) (hu : LateGroupBand ρ u a b) :
      LateTreeFlight n a b δ η (lateGroupMode ρ u) D
  | error {u : ℝ → Sector m} {D : ℝ}
      (hD : 0 ≤ D) (hl : ∀ t, FastTreeL2 (u t))
      (h₀ : n ≤ 1 → ∀ t, u t = 0)
      (he : ∀ t, 1 ≤ |t| * η^6 → LateTreeBox (u t) δ (D*η)) :
      LateTreeFlight n a b δ η u D
  | add {u v : ℝ → Sector m} {D E : ℝ} (hu : LateTreeFlight n a b δ η u D)
      (hv : LateTreeFlight n a b δ η v E) :
      LateTreeFlight n a b δ η (fun t => u t + v t) (D+E)
  | congr {u v : ℝ → Sector m} {D : ℝ} (hu : LateTreeFlight n a b δ η u D)
      (he : ∀ t, u t =ᵐ[volume] v t) : LateTreeFlight n a b δ η v D
  | mono {u : ℝ → Sector m} {D E : ℝ} (hu : LateTreeFlight n a b δ η u D)
      (hle : D ≤ E) : LateTreeFlight n a b δ η u E

theorem LateTreeBox.mono {u : Sector m} {δ' : ℝ} (h : LateTreeBox u δ D)
    (hδ : δ' ≤ δ) (hD : D ≤ E) : LateTreeBox u δ' E :=
  ⟨fun k i => (h.size k i).trans hD,fun k i hne j =>
    ⟨hδ.trans (h.support k i hne j).1,(h.support k i hne j).2⟩⟩

theorem LateTreeProfile.mono {u : Sector m} {δ' : ℝ} (h : LateTreeProfile u δ D)
    (hδ : δ' ≤ δ) (hD : D ≤ E) : LateTreeProfile u δ' E :=
  ⟨h.toLateTreeBox.mono hδ hD,fun k l i =>
    (h.lip k l i).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))⟩

theorem LateTreeFlight.nonneg {u : ℝ → Sector m} (h : LateTreeFlight n a b δ η u D) :
    0 ≤ D := by
  induction h with
  | mode hD | error hD => exact hD
  | add _ _ ih ig => exact add_nonneg ih ig
  | congr _ _ ih => exact ih
  | mono _ hle ih => exact ih.trans hle

theorem LateTreeFlight.lower {u : ℝ → Sector m} {δ' : ℝ}
    (h : LateTreeFlight n a b δ η u D) (hδ : δ' ≤ δ) : LateTreeFlight n a b δ' η u D := by
  induction h with
  | mode hD hp hu => exact .mode hD (hp.mono hδ le_rfl) hu
  | error hD hl h₀ he => exact .error hD hl h₀ (fun t ht => (he t ht).mono hδ le_rfl)
  | add _ _ ih ig => exact ih.add ig
  | congr _ he ih => exact ih.congr he
  | mono _ hle ih => exact ih.mono hle

theorem LateTreeFlight.zero : LateTreeFlight n a b δ η (fun _ => (0 : Sector m)) 0 :=
  .error le_rfl (fun _ _ => MemLp.zero) (fun _ _ => rfl)
    (fun _ _ => ⟨by simp,fun _ _ h => (h rfl).elim⟩)

theorem LateTreeFlight.sum {ι : Type*} (I : Finset ι) {u : ι → ℝ → Sector m}
    {C : ι → ℝ} (h : ∀ i ∈ I, LateTreeFlight n a b δ η (u i) (C i)) :
    LateTreeFlight n a b δ η (fun t => ∑ i ∈ I, u i t) (∑ i ∈ I, C i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (zero (n := n) (a := a) (b := b) (δ := δ) (η := η) (m := m))
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end QG.Scalar.Scattering
