import QG.Scalar.Scattering.DatedPackets.DatedGapSum
import QG.Scalar.Scattering.DatedPackets.DatedGapProduct
import QG.Scalar.Scattering.Trees.Expansion.DatedPathFirst
import QG.Scalar.Scattering.Products.OrderedProductMotion

/-! Exact first signed columns at arbitrary dates. The shear sees the
mark. Both colours and the spectator see the original flown singles. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H} {M : Ends z}
    {n : ℕ} {j : Fin n → MarkKind}
variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H} {σ : Shear c} {A : CollisionData}

variable {L r : ℝ}

variable {b : ℕ} {E : ℝ} {B : Op x.H}

open private lowerClock_free_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree
open private orderedCount_wave_same orderedCount_wave_other from QG.Scalar.Scattering.Products.OrderedPower
open private crossingAppend crossingAppend_apply from QG.Scalar.Scattering.Products.OrderedCrossing

private theorem flight_count_inject (p : Packets x) (hF : x.F = S.fock c.hbar)
    {u : Sector n} (hu : Ordered (cartesian c u)) :
    orderedCount S n (p.inject n u) = p.inject n u := by
  apply S.ext
  intro m
  by_cases hm : m = n
  · subst m
    exact orderedCount_wave_same S n _
  · refine (orderedCount_wave_other S hm _).trans (EventuallyEq.symm ?_)
    change (S.fock c.hbar).wave m (p.inject n u) =ᵐ[volume] 0
    rw [← hF]
    exact p.others n u hu m (Ne.symm hm)

private theorem flight_count_free (hF : x.F = S.fock c.hbar) (n : ℕ) (t : ℝ) (v : x.H.E) :
    orderedCount S n (x.F.free t v) = x.F.free t (orderedCount S n v) := by
  rw [show orderedCount S n = x.F.number.P {(n : ℝ)} by rw [hF]; rfl]
  exact delay_number_free_commute _ (measurableSet_singleton _) t v

namespace DatedGapSum

/-- On every ordered low input one bounded operator represents the two
chronological terms before returning by the inverse free flight. -/
theorem first (hB : DatedGapSum x S Γ b E B) (D : DatedFlightColumns z S T j)
    (P : DatedResidueMaps z j L r) (hn : 1 ≤ n) (hb : n ≤ 2+b) (hF : x.F = S.fock c.hbar)
    (t : ℝ) {u : Sector n} (hu : Ordered (cartesian c u)) (he : boundedEnergy x E (p.inject n u)) :
    D.coefficient Γ P t u 1 =
      x.F.free (-t) (D.C 1 t (P.forward.act u) + B (x.F.free t (p.inject n u))) := by
  have hv : orderedCount S n (x.F.free t (p.inject n u)) = x.F.free t (p.inject n u) := by
    rw [flight_count_free hF, flight_count_inject p hF hu]
  rw [D.coefficient_one Γ P hn hF t hu,
    hB.eval _ (orderedLow_of_count S hb hv) (lowerClock_free_boundedEnergy t he)]

/-- Count three from the scalar pair. The gap and marked shear
open the same leg and share the same spectator normalization. -/
theorem pair (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b)
    {j : Fin 2 → MarkKind} (D : DatedFlightColumns z S T j) (P : DatedResidueMaps z j L r)
    (hF : x.F = S.fock c.hbar) (t : ℝ) (g : Fin 2 → Amp) (hg : ∀ i, Amplitude (g i))
    (he : boundedEnergy x E (p.inject 2 (invariant c (productLabel g)))) :
    let q := fun i => freeFlight t (g i)
    let u := fun i => p.single (q i)
    let v := fun i => p.single (fun k a => datedFlightMark (j i) a * q i k a)
    let d := (Real.sqrt ((2 : ℕ).factorial : ℝ))⁻¹
    orderedCount S 3 (D.coefficient Γ P t (invariant c (productLabel g)) 1) =
      x.F.free (-t) ((d : ℂ) • ∑ i, ∑ l ∈ univ.erase i,
        (orderedSplit S 2 1).adjoint (orderedPure
          (Complex.I • T (v i) + B (u i)) (u l))) := by
  intro q u v d
  have ho := ordered_productPacket c hg
  have hv := flight_count_inject p hF ho
  have hu := lowerClock_free_boundedEnergy t he
  have hN : orderedCount S (1+1) (x.F.free t (p.inject 2 (invariant c (productLabel g)))) =
      x.F.free t (p.inject 2 (invariant c (productLabel g))) := by
    rw [flight_count_free hF, hv]
  rw [hB.first D P (by decide) (by omega) hF t ho he, flight_count_free hF, map_add,
    D.pair_forward P hF t g hg, hB.up 1 hb _ hu hN, ordered_free_product p S hF hg,
    datedGap_pair p S hF B q (fun i => freeFlight_valid t (hg i))]
  simp only [← crossingAppend_apply, map_add, map_smul, sum_add_distrib, smul_add,
    d, Complex.ofReal_inv, one_div, u, v, q]

/-- Count two from the triple. Each ordered pair of active inputs
contributes half of the negative adjoint of the gap opening. -/
theorem triple (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b)
    {j : Fin 3 → MarkKind} (D : DatedFlightColumns z S T j) (P : DatedResidueMaps z j L r)
    (hF : x.F = S.fock c.hbar) (t : ℝ) (g : Fin 3 → Amp) (hg : ∀ i, Amplitude (g i))
    (he : boundedEnergy x E (p.inject 3 (invariant c (productLabel g)))) :
    let q := fun i => freeFlight t (g i)
    let u := fun i => p.single (q i)
    let v := fun i => p.single (fun k a => datedFlightMark (j i) a * q i k a)
    let d := (Real.sqrt ((3 : ℕ).factorial : ℝ))⁻¹
    orderedCount S 2 (D.coefficient Γ P t (invariant c (productLabel g)) 1) =
      x.F.free (-t) ((d : ℂ) • ∑ i, ∑ l ∈ univ.erase i, ∑ m ∈ (univ.erase i).erase l,
        (orderedSplit S 1 1).adjoint (orderedPure
          (datedFlightJoinVector S T u v i l -
            (2 : ℂ)⁻¹ • B.adjoint ((orderedSplit S 1 1).adjoint (orderedPure (u i) (u l))))
          (u m))) := by
  intro q u v d
  have ho := ordered_productPacket c hg
  have hv := flight_count_inject p hF ho
  have hu := lowerClock_free_boundedEnergy t he
  have hN : orderedCount S (2+1) (x.F.free t (p.inject 3 (invariant c (productLabel g)))) =
      x.F.free t (p.inject 3 (invariant c (productLabel g))) := by
    rw [flight_count_free hF, hv]
  rw [hB.first D P (by decide) (by omega) hF t ho he, flight_count_free hF, map_add,
    D.triple_forward P hF t g hg, hB.down 1 hb _ hu hN, ordered_free_product p S hF hg,
    datedGap_triple p S hF B q (fun i => freeFlight_valid t (hg i))]
  simp only [← crossingAppend_apply, map_sub, map_smul, sum_sub_distrib, smul_sub,
    ← smul_sum, smul_smul, d, Complex.ofReal_inv, one_div, mul_inv_rev, ← sub_eq_add_neg, u, v, q]

end DatedGapSum

end QG.Scalar.Scattering
