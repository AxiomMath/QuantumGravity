import QG.Scalar.Scattering.Trees.Expansion.DatedPathLayer
import QG.Scalar.Scattering.DatedPackets.DatedFlightVector

/-! The first comoving coefficient after exact cancellation of the forward residues. -/

noncomputable section

open Filter MeasureTheory Finset

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical
open private DatedFlightColumns.residue_product from QG.Scalar.Scattering.DatedPackets.DatedResidueCancel

private theorem datedPath_layer_one {n : ℕ} (hn : 1 ≤ n) :
    DatedPath.layer n 1 = {⟨1, 0, 0, ∅⟩, ⟨0, 1, 0, ∅⟩, ⟨0, 0, 1, ∅⟩} := by
  ext e
  rcases e with ⟨k, b, a, J⟩
  simp only [DatedPath.mem_layer, DatedPath.weight, DatedPath.cubics,
    mem_insert, mem_singleton, DatedPath.mk.injEq]
  constructor
  · intro h
    have hCard : J.card = 0 := by omega
    have hJ : J = ∅ := card_eq_zero.mp hCard
    subst J
    simp only [card_empty, mul_zero, add_zero] at h
    simp only [and_true]
    omega
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> simp [hn]

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {L r : ℝ} {n : ℕ} {j : Fin n → MarkKind}

namespace DatedFlightColumns

/-- At weight one the shear and the two individual chronological colour
terms are the only contributions. The colour terms act on the free injection. -/
theorem coefficient_one (D : DatedFlightColumns z S T j) (Γ : Fin 2 → Spectrum x.H)
    (P : DatedResidueMaps z j L r) (hn : 1 ≤ n) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u)) :
    D.coefficient Γ P t u 1 =
      x.F.free (-t) (D.C 1 t (P.forward.act u) + (-Complex.I / (c.hbar : ℂ)) •
        (datedColourApply (Γ 0) (x.F.free t (p.inject n u)) +
          datedColourApply (Γ 1) (x.F.free t (p.inject n u)))) := by
  have hShear : (⟨1, 0, 0, ∅⟩ : DatedPath n) ∉ ({⟨0, 1, 0, ∅⟩, ⟨0, 0, 1, ∅⟩} :
      Finset (DatedPath n)) := by simp
  have hFirst : (⟨0, 1, 0, ∅⟩ : DatedPath n) ∉ ({⟨0, 0, 1, ∅⟩} :
      Finset (DatedPath n)) := by simp
  rw [coefficient, datedPath_layer_one hn, sum_insert hShear, sum_insert hFirst, sum_singleton]
  simp only [DatedPath.column, row, datedColourPair, datedColourTerm_zero, datedColourTerm_one]
  change x.F.free (-t) (D.C 1 t (P.forward.act u)) +
      (x.F.free (-t) ((-Complex.I / (c.hbar : ℂ)) • datedColourApply (Γ 0) (D.C 0 t (P.forward.act u))) +
        x.F.free (-t) ((-Complex.I / (c.hbar : ℂ)) • datedColourApply (Γ 1) (D.C 0 t (P.forward.act u)))) =
    _
  rw [D.cancel hF P.forward t hu, ← map_add, ← map_add, ← smul_add]

private theorem datedPath_forward_singles (hF : x.F = S.fock c.hbar) (t : ℝ)
    (g : Fin n → Amp) (hg : ∀ i, Amplitude (g i)) :
    let a (i : Fin n) := freeFlight t (z.undo (j i) (z.z (j i) (g i)))
    let b (i : Fin n) := freeFlight t (g i)
    (fun i => p.single (a i)) = (fun i => p.single (b i)) ∧
      (fun i => p.single (fun k d => datedFlightMark (j i) d * a i k d)) =
        (fun i => p.single (fun k d => datedFlightMark (j i) d * b i k d)) := by
  intro a b
  have ha (i : Fin n) : Amplitude (a i) :=
    freeFlight_valid t (z.positive _ _ (z.positive _ _ (hg i)).1).2.1
  have hb (i : Fin n) : Amplitude (b i) := freeFlight_valid t (hg i)
  have he (i : Fin n) : a i =ᵐ[volume] b i := by
    filter_upwards [undo_left z (j i) (hg i)] with k hk
    funext d
    simp only [a, b, freeFlight, congrFun hk d]
  refine ⟨funext fun i => (single_eq_iff p (ha i) (hb i)).mpr (he i), ?_⟩
  funext i
  apply (single_eq_iff p (datedFlight_mark p S hF (j i) (ha i)).1
    (datedFlight_mark p S hF (j i) (hb i)).1).mpr
  filter_upwards [he i] with k hk
  rw [hk]

/-- The upward shear column on the forward residue of a pair uses the
original flown spectator and marked single. -/
theorem pair_forward {j : Fin 2 → MarkKind} (D : DatedFlightColumns z S T j)
    (P : DatedResidueMaps z j L r) (hF : x.F = S.fock c.hbar)
    (t : ℝ) (g : Fin 2 → Amp) (hg : ∀ i, Amplitude (g i)) :
    let q := fun i => freeFlight t (g i)
    let u := fun i => p.single (q i)
    let r := fun i => p.single (fun k a => datedFlightMark (j i) a * q i k a)
    let d := (Real.sqrt ((2 : ℕ).factorial : ℝ))⁻¹
    orderedCount S 3 (D.C 1 t (P.forward.act (invariant c (productLabel g)))) =
      (d : ℂ) • ∑ i, ∑ l ∈ univ.erase i,
        Complex.I • (orderedSplit S 2 1).adjoint (orderedPure (T (r i)) (u l)) := by
  intro q u r d
  let V (u r : Fin 2 → x.H.E) := (d : ℂ) • ∑ i, ∑ l ∈ univ.erase i,
    Complex.I • (orderedSplit S 2 1).adjoint (orderedPure (T (r i)) (u l))
  obtain ⟨hu, hr⟩ := datedPath_forward_singles (z := z) (S := S) (j := j) hF t g hg
  change _ = V (fun i => p.single (freeFlight t (g i)))
    (fun i => p.single (fun k a => datedFlightMark (j i) a * freeFlight t (g i) k a))
  rw [DatedFlightColumns.residue_product D P.forward 1 t g hg, ← hu, ← hr]
  exact D.pair_vector hF t (fun i => z.z (j i) (g i)) (fun i => (z.positive _ _ (hg i)).1)

/-- The downward shear column on the forward residue of a triple uses the
original flown singles in both the marked join and its spectator. -/
theorem triple_forward {j : Fin 3 → MarkKind} (D : DatedFlightColumns z S T j)
    (P : DatedResidueMaps z j L r) (hF : x.F = S.fock c.hbar)
    (t : ℝ) (g : Fin 3 → Amp) (hg : ∀ i, Amplitude (g i)) :
    let q := fun i => freeFlight t (g i)
    let u := fun i => p.single (q i)
    let r := fun i => p.single (fun k a => datedFlightMark (j i) a * q i k a)
    let d := (Real.sqrt ((3 : ℕ).factorial : ℝ))⁻¹
    orderedCount S 2 (D.C 1 t (P.forward.act (invariant c (productLabel g)))) =
      (d : ℂ) • ∑ i, ∑ l ∈ univ.erase i, ∑ b ∈ (univ.erase i).erase l,
        (orderedSplit S 1 1).adjoint (orderedPure (datedFlightJoinVector S T u r i l) (u b)) := by
  intro q u r d
  let V (u r : Fin 3 → x.H.E) := (d : ℂ) • ∑ i, ∑ l ∈ univ.erase i, ∑ b ∈ (univ.erase i).erase l,
    (orderedSplit S 1 1).adjoint (orderedPure (datedFlightJoinVector S T u r i l) (u b))
  obtain ⟨hu, hr⟩ := datedPath_forward_singles (z := z) (S := S) (j := j) hF t g hg
  change _ = V (fun i => p.single (freeFlight t (g i)))
    (fun i => p.single (fun k a => datedFlightMark (j i) a * freeFlight t (g i) k a))
  rw [DatedFlightColumns.residue_product D P.forward 1 t g hg, ← hu, ← hr]
  exact D.triple_vector hF t (fun i => z.z (j i) (g i)) (fun i => (z.positive _ _ (hg i)).1)

end DatedFlightColumns
end QG.Scalar.Scattering
