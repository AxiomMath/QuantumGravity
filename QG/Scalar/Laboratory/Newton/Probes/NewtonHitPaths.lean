import QG.Scalar.Laboratory.Newton.Probes.NewtonHitDetectors
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFinite
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPhysical

/-! Finite selected lists for the two physical partial rotations of `sp:II:dy:hits`. The
lists precede the times, labels and joint inputs. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private radialDyad_pos radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {N q j₀ : ℕ} {ε : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C q ε j₀ W} {D : Bool → NewtonLocalGroup c}

/-- The first partial arc has an initial time zero. On the second
arc the first colour has already run the full signed time. -/
def newtonHitPath (D : Bool → NewtonLocalGroup c) (i : Bool)
    (P : Op completedHilbert) (t : ℝ) : Op completedHilbert :=
  newtonHitConjugate (D i)
    (newtonHitConjugate (D false) P (if i then -1/c.hbar else 0)) t

/-- On the physical local motion, one finite family per colour works
for the full compact ranges of both the conjugate and the bracket.
The threshold k may include an extra leg for a later generator. -/
theorem newton_hit_paths (rot : NewtonLocalRotation Z D) (p k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ n : ℕ, k ≤ n → n+1 ≤ ⌊(r j)^5⌋₊ →
      ∀ G : Set (Op completedHilbert), G.Finite →
      (∀ P ∈ G, IsStarProjection P ∧
        P * (completedSectors.fock c.hbar).number.P (Iic (r j)) = 0 ∧
        ∀ m, newtonHitQ m * P * newtonHitQ m ∈ newtonHitSpace (newtonHitBand c j) m) →
      ∀ i : Bool, ∃ (V : Set Space3) (S : Set (Op completedHilbert)),
        V ⊆ nearBand c j ∧ NewtonHitContractions (D i) V ∧
        S.Finite ∧ (∀ R ∈ S, NewtonHitSelected V k R) ∧
        ∀ P ∈ G, ∀ t : ℝ, |t| ≤ c.hbar⁻¹ →
          let A := newtonHitPath D i P t
          ∀ X, X = newtonHitQ n * A * newtonHitQ n ∨ X = newtonHitBracket (D i) n A →
            ∃ R ∈ S, ‖(1-R)*X‖ ≤ 2*((r j)^p)⁻¹ := by
  filter_upwards [newton_hit_two_colours rot, radialDyad_tendsto.eventually (newton_hit_arc D p k)]
    with j bands arc
  intro n hn hCap G hG hP i
  obtain ⟨V₀,V₁,h₀,h₁,h₂,first,last⟩ := bands
  let V := if i then V₁ else V₀
  have hV : V₀ ⊆ V ∧ V ⊆ nearBand c j ∧ NewtonHitContractions (D i) V := by
    cases i
    · exact ⟨Subset.rfl,h₁.trans h₂,first⟩
    · exact ⟨h₁,h₂,last⟩
  let s := if i then -1/c.hbar else 0
  have hs : |s| ≤ c.hbar⁻¹ := by
    dsimp only [s]
    split
    · rw [abs_div,abs_neg,abs_one,abs_of_pos c.quantum,one_div]
    · rw [abs_zero]
      exact (inv_pos.mpr c.quantum).le
  let I := Icc (-c.hbar⁻¹) c.hbar⁻¹
  let A (P : Op completedHilbert) (t : ℝ) := newtonHitPath D i P t
  let X (P : Op completedHilbert) (t : ℝ) := newtonHitQ n * A P t * newtonHitQ n
  let Y (P : Op completedHilbert) (t : ℝ) := newtonHitBracket (D i) n (A P t)
  let K := ⋃ P ∈ G, (X P '' I ∪ Y P '' I)
  have pair (P : Op completedHilbert) (h : P ∈ G) :=
    arc false i hV.1 first hV.2.2 P (hP P h).1 (hP P h).2.1
      (fun m => newtonHitSpace_mono h₀ m ((hP P h).2.2 m)) hs n hn hCap
  have hK : IsCompact K := by
    refine hG.isCompact_biUnion fun P h => ?_
    have compact : IsCompact ((fun t => (X P t,Y P t)) '' I) := (pair P h).1
    have left := compact.image continuous_fst
    have right := compact.image continuous_snd
    rw [image_image] at left right
    exact left.union right
  have hAll (B : Op completedHilbert) (hB : B ∈ K) :
      B ∈ newtonHitSpace V n ∧ ‖newtonHitQ k * B‖ ≤ ((r j)^p)⁻¹ := by
    obtain ⟨P,h,hMem⟩ := mem_iUnion₂.mp hB
    rcases hMem with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · have h' := (pair P h).2 t (abs_le.mpr ht)
      exact ⟨h'.1,h'.2.2.1⟩
    · have h' := (pair P h).2 t (abs_le.mpr ht)
      exact ⟨h'.2.1,h'.2.2.2⟩
  obtain ⟨S,fin,sel,close⟩ := newton_hit_finite hn hK (fun B h => (hAll B h).1)
    (inv_pos.mpr (pow_pos (radialDyad_pos j) p))
  refine ⟨V,S,hV.2.1,hV.2.2,fin,sel,?_⟩
  intro P h t ht A' B hB
  have hm : B ∈ K := by
    refine mem_iUnion₂.mpr ⟨P,h,?_⟩
    rcases hB with rfl | rfl
    · exact Or.inl ⟨t,abs_le.mp ht,rfl⟩
    · exact Or.inr ⟨t,abs_le.mp ht,rfl⟩
  obtain ⟨R,hR,hClose⟩ := close B hm
  exact ⟨R,hR,hClose.trans (by rw [two_mul]; exact add_le_add (hAll B hm).2 le_rfl)⟩

end QG.Scalar.Laboratory
