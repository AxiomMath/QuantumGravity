import QG.Scalar.Scattering.LateTime.Waves.LateColourFlight
import QG.Scalar.Scattering.LateTime.Waves.LateFlightRow
import QG.Scalar.Scattering.LateTime.Waves.LateGapJet
import QG.Scalar.Scattering.Trees.Expansion.FastTreeColour
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDown
import QG.Scalar.Scattering.Trees.Expansion.FastTreePhysical

/-! A uniform estimate on the two orientations of every spectator
block. The dyadic prefix may be chosen after the input energy and
the smallest leg. The bound is independent of that choice. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting
open private orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private fastTreeColour_blockAdjoint from QG.Scalar.Scattering.Trees.Expansion.FastTreeColour

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {U : ℕ → Op x.H}

private theorem lateColourBlock_other {m l n : ℕ} {a b δ η D : ℝ}
    {v : ℝ → x.H.E} (hm : m ≠ l) (hD : 0 ≤ D)
    (hv : ∀ t, orderedCount S l (v t) = v t) :
    LateTreeFlight n a b δ η (fun t => S.wave m (v t)) D := by
  refine (LateTreeFlight.zero.mono hD).congr fun t => ?_
  have h := orderedCount_wave_other S hm (v t)
  rw [hv t] at h
  exact h.symm

/-- One cubic consumes one inverse eighteenth power of the current floor. -/
theorem late_colour_block (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hs : Scheduled W j₀ w) (hd : 25 ≤ w.d)
    (hU : w.DatedWindow C (ramp c) (profile c) S U) (K : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ {n : ℕ} {a b δ η D : ℝ}, δ ∈ Ioc (0 : ℝ) 1 →
      b ≤ 1 → η ∈ Ioc (0 : ℝ) 1 → ∀ {v : ℝ → x.H.E},
      LateColourFlight S n a b δ η v D → ∀ I : Finset ℕ,
      let P := ∑ l ∈ I, w.datedShell S U l
      LateColourFlight S n a b (δ^2/16) η (fun t => fastTreeColourBlock S K P (v t))
        (A*D/δ^18) := by
  obtain ⟨A,hA,hrow⟩ := late_gap_row hs
  obtain ⟨B,hB,hup⟩ := late_flight_split
  obtain ⟨F,hF',hdown⟩ := late_flight_join
  let β := Complex.I * (c.hbar : ℂ) * Real.sqrt 2
  let z (l : ℕ) :=
    (Real.sqrt ((l+2).choose 2 : ℝ) : ℂ) * (Real.sqrt (l+1 : ℝ) : ℂ) * β
  refine ⟨∑ l ∈ Finset.range (K+1), (‖z l‖*B*A + ‖conj (z l)‖*F*A),
    Finset.sum_nonneg fun _ _ => by positivity, ?_⟩
  intro n a b δ η D hδ hb hη v hv I P
  let V := FastTreeVertex.gap (fun _ => I)
  let G := datedGapCut c W j₀ w.d
  have hreg := V.regular c (lateShear c) G 0
  have hP : V.Realizes S c (lateShear c).cut G 0 β P :=
    fastTreePhysical_gap p hs hd hF hU (fun _ => I) 0
  have hK : LateTreeRow (V.kernel c (lateShear c).cut G 0) δ (A / δ^18) :=
    hrow δ hδ _ _
  have hδ' := hδ.1
  have hD := hv.nonneg
  have hstep (l : ℕ) : LateColourFlight S n a b (δ^2/16) η
      (fun t => datedGapBlock S l P (v t) + (datedGapBlock S l P).adjoint (v t))
      ((‖z l‖*B*A + ‖conj (z l)‖*F*A)*D/δ^18) := by
    rw [show (‖z l‖*B*A + ‖conj (z l)‖*F*A)*D/δ^18 =
      ‖z l‖*(B*(A/δ^18)*D) + ‖conj (z l)‖*(F*(A/δ^18)*D) by ring]
    apply LateColourFlight.add
    · intro m
      by_cases hm : m = l+2
      · subst m
        exact ((hup hδ (by positivity) hreg hK (hv (l+1))).symm.smul (z l)).congr
          fun t => (hP.up hF l (v t)).symm
      · apply lateColourBlock_other hm (by positivity)
        intro t
        rw [Nat.add_comm l 2]
        exact orderedBlock_output S 2 1 P l (v t)
    · intro m
      by_cases hm : m = l+1
      · subst m
        exact ((hdown hδ (by positivity) hreg hK hb hη (hv (l+2))).symm.smul (conj (z l))).congr
          fun t => (hP.down hF hreg l (v t)).symm
      · apply lateColourBlock_other hm (by positivity)
        intro t
        rw [fastTreeColour_blockAdjoint, Nat.add_comm l 1]
        exact orderedBlock_output S 1 2 P.adjoint l (v t)
  simp only [fastTreeColourBlock, sum_apply, add_apply, Finset.sum_mul, Finset.sum_div]
  exact LateColourFlight.sum _ (fun l _ => hstep l)

end QG.Scalar.Scattering
