import QG.Scalar.Integration.Splitting.RegisteredSplittingOrders
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicLateColourGraph

/-! The two colours have a common start selected before any radial
thresholds. At that start the applied free-energy change is arbitrarily
small in both directions, with the same small excess on all mixed
homogeneous graphs through a prescribed order. -/

noncomputable section

open Filter Set MeasureTheory
open scoped InnerProductSpace ContDiff

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering Witness Canonical.RadialDelay
open NormedSpace
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {N : ℕ} {c : Constants}

/-- The first estimate acts on the original, unshifted energy graph.
The second uses homogeneous energy times shifted number. -/
def Accurate (S : Sectors H) (c : Constants) (q : ℕ) (ε : ℝ) (U : Unitary H H) : Prop :=
  (∀ {u v : H.E}, Graph (S.fock c.hbar).energy.operator u v →
    ∃ z, Graph (S.fock c.hbar).energy.operator (U u) z ∧ ‖z - U v‖ ≤ ε * ‖v‖) ∧
  ∀ {pE pN : ℝ}, 0 ≤ pE → pE ≤ q → 0 ≤ pN → pN ≤ q →
    let T := ((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
      (wickVertexDyadic_jointSymbol pE pN)
    ∀ {u v : H.E}, Graph T u v → ∃ z, Graph T (U u) z ∧ ‖z‖ ≤ (1+ε) * ‖v‖

private theorem twoColours {S : Sectors H} {q : ℕ} {ε a b : ℝ}
    {U V : Unitary H H} (hb : 0 ≤ b) (hab : Real.exp (a+b)-1 ≤ ε)
    (hU : Accurate S c q (Real.exp a-1) U) (hV : Accurate S c q (Real.exp b-1) V) :
    Accurate S c q ε (U.trans V) := by
  constructor
  · intro u v h
    obtain ⟨z, hz, hn⟩ := wickVertexDyadic_orderedColour_applied
      (S.fock c.hbar).energy U V hb hU.1 hV.1 h
    exact ⟨z, hz, hn.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩
  intro pE pN hE hE' hN hN' T u v h
  have he (r : ℝ) : 1 + (r - 1) = r := by ring
  obtain ⟨z, hz, hn⟩ := wickVertexDyadic_orderedColour_graph T U V a b
    (fun hxy => by simpa only [he] using hU.2 hE hE' hN hN' hxy)
    (fun hxy => by simpa only [he] using hV.2 hE hE' hN hN' hxy) h
  exact ⟨z, hz, hn.trans (mul_le_mul_of_nonneg_right (by linarith only [hab]) (norm_nonneg _))⟩

/-- The choice precedes the stage law. Neither the admissible radii nor
the windows can change with the input vector, order or direction. -/
theorem late (C : WickVertexCubeFamily N) (c : Constants) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ first : ℕ, 3 < first ∧ ∀ j₀ ≥ first, ∀ {W : Windows} {w : SplittingWindows N c},
      Scheduled W j₀ w → 25 ≤ w.d → ∀ {H : Hilbert} (S : Sectors H),
      ∃ Z : Unitary H H, w.Rotation C (ramp c) (profile c) S Z ∧
        Accurate S c q ε Z ∧ Accurate S c q ε Z.symm := by
  obtain ⟨η, hη, hRate⟩ := wickVertexDyadic_orderedColour_unitRate hε
  obtain ⟨j, _, hStage⟩ := wickVertexDyadic_latePhysicalColour_graphs C c (ramp c)
    (profile_spec c).1 (profile_edges c).1 (profile_edges c).2
    (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one) q q hη
  obtain ⟨J, hJ⟩ := exists_nat_ge j
  refine ⟨max J 4, by omega, ?_⟩
  intro j₀ hj₀ W w T hd H S
  have hj (n : ℕ) : j ≤ w.J n ∧ w.J n ≤ 1 + Real.log (1 + (2:ℝ)^(w.d+n)) := by
    refine ⟨?_, (w.stage n).2⟩
    rw [T.index]
    have h := ((T.start _).mp (Nat.le_add_right w.d n)).2
    exact hJ.trans (Nat.cast_le.mpr (((le_max_left J 4).trans hj₀).trans h))
  have hh (i : Fin 2) := hStage S hd w.J w.I w.cap w.F i hj
    T.cap_bound w.bounded w.cutoff w.meets w.covers
  dsimp only at hh
  choose U hU Y V G hY hV law _ hMix hApp using hh
  let Z := (V 0 1).trans (V 1 1)
  have rot : w.Rotation C (ramp c) (profile c) S Z := by
    refine ⟨U, Y, V, ?_, ?_, hV, rfl⟩
    · simpa only [T.energy] using hU
    · simpa only [T.energy, T.square] using hY
  have single (i : Fin 2) (t : ℝ) : Accurate S c q (Real.exp (η*|t|)-1) (V i t) := by
    refine ⟨hApp i t, ?_⟩
    intro pE pN hE hE' hN hN' T₀ u v h
    rw [show 1 + (Real.exp (η*|t|)-1) = Real.exp (η*|t|) by ring]
    exact hMix i hE hE' hN hN' t h
  have price (i k : Fin 2) {t : ℝ} (ht : |t| ≤ 1) :
      Accurate S c q ε ((V i t).trans (V k t)) :=
    twoColours (mul_nonneg hη.le (abs_nonneg _)) (hRate ht ht) (single i t) (single k t)
  refine ⟨Z, rot, price 0 1 (by norm_num), ?_⟩
  have hi (i : Fin 2) : (V i 1).symm = V i (-1) :=
    LinearIsometryEquiv.ext (wickVertexDyadic_signedColour_inverse (V i) (law i) 1)
  rw [show Z = (V 0 1).trans (V 1 1) from rfl, LinearIsometryEquiv.symm_trans, hi, hi]
  exact price 1 0 (by norm_num)

end QG.Scalar.Integration.RegisteredSplitting
