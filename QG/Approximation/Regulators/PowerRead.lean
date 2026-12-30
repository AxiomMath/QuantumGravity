import QG.Approximation.Regulators.FiniteBlocks

/-! Read the same bare and walled values in the maximal number graph. Membership of the bare values follows by subtraction from the walled graph. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s n k : ℕ} {hbar ε : ℝ} {hh : 0 < hbar}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {x y : Outcome H} {t : WordTest}

theorem Charge.graph (h : Charge hh U t x y ε) (B : Resolution g s)
    {w : Cutoffs.Mixed n} {z : Cutoffs.Sample n} (hw : w.length ≤ t.k)
    (hz : BoundedProduct B t.R (w.map (sampleLetter hbar z))) (hk : k ≤ t.m) :
    ∃ u, Graph (numberOp hh U k) (computed hh B U x n w z - computed hh B U y n w z) u ∧
      ‖u‖ ≤ ε := by
  obtain ⟨v,v',hv,hv',hb⟩ := h.products.ground B _ (by rwa [List.length_map]) hz
  rw [computed_eq hv,computed_eq hv']
  have he := hb.weaken hk
  rwa [InPower, numberScale, shiftLevel_spectrum] at he

def applied (T : PartialOp H) (v : H.E) : H.E := by
  classical
  exact if h : v ∈ T.domain then T ⟨v,h⟩ else 0

theorem applied_eq {T : PartialOp H} {v u : H.E} (h : Graph T v u) : applied T v = u := by
  obtain ⟨hv,rfl⟩ := h
  rw [applied,dite_eq_left hv]

theorem sub_applied {T : PartialOp H} {v x u y : H.E} (h : Graph T v u)
    (hd : Graph T (v-x) y) :
    Graph T x (applied T x) ∧ dist (applied T x) u = ‖y‖ := by
  have hx := graphSub h hd
  rw [sub_sub_cancel] at hx
  rw [applied_eq hx,dist_comm,dist_eq_norm_sub,sub_sub_cancel]
  exact ⟨hx,rfl⟩

namespace TestedSeries

variable {c : Constants} {P : WeightedAxes} {t : Counts → Demand}
    {m : ℕ → ℕ} {L : Bands} {a : Site} {i d : ℕ} (b : TestedSeries c P L t m)

def images (k : ℕ) (s : Site) (d : ℕ) : Cutoffs.Values (b.plan.H s) :=
  fun n w z => applied (numberOp c.quantum (coordinates (s.g+s.s)) k) (b.before s d n w z)

theorem image_wall (ha : b.degrees.J (counts a).index ≤ d)
    (hs : InBox (b.degrees.stage d+1) a) (hd : Even d) (w : Wall) (hk : k ≤ d)
    (l : Cutoffs.Mixed n) (hw : l.length ≤ d) (z : Cutoffs.Sample n)
    (hz : sampleSize c.hbar z ≤ d) :
    Graph (numberOp c.quantum (coordinates (a.g+a.s)) k)
        (b.before a d n l z) (b.images k a d n l z) ∧
    dist (b.images k a d n l z) (b.visits.images k a (d,w) n l z) ≤ Cutoffs.dyadic d := by
  have hb := (b.wall_charge hd ha hs w).2
  obtain ⟨u,hu,hb'⟩ := hb.graph (P.basis a) hw (sample_bounded _ hz l) hk
  rw [b.after a hd w] at hu
  obtain ⟨he,hdist⟩ := sub_applied ((b.visits.number a d hd w k n l).2 z) hu
  exact ⟨he,hdist.trans_le (hb'.trans (half_le_self (dyadic_pos _).le))⟩

theorem image_step (ha : (counts a).index ≤ i) (hs : InBox (i+1) a)
    (hl : b.degrees.J i < d) (hu : d ≤ b.degrees.J (i+1)) (hd : Even d) (hk : k ≤ i)
    (l : Cutoffs.Mixed n) (hw : l.length ≤ i) (z : Cutoffs.Sample n)
    (hz : sampleSize c.hbar z ≤ i) :
    dist (b.images k a (b.degrees.J i) n l z) (b.images k a d n l z) ≤
      Cutoffs.dyadic (i+1) := by
  have h := (b.step_charge ha hs hl hu hd).2
  have h₁ := Nat.le_succ i
  obtain ⟨u,hu',hb⟩ := h.graph (P.basis a) (hw.trans h₁)
    (sample_bounded _ (hz.trans (Nat.cast_le.mpr h₁)) l) (hk.trans h₁)
  have hi := (b.degrees.increasing.id_le i).trans hl.le
  have hg := (b.image_wall ((b.degrees.increasing.monotone ha).trans hl.le)
    (hs.mono (Nat.succ_le_succ (b.degrees.stage_ge hl.le))) hd ⟨1,by norm_num⟩
    (hk.trans hi) l (hw.trans hi) z (hz.trans (Nat.cast_le.mpr hi))).1
  exact (sub_applied hg hu').2.trans_le (hb.trans (half_le_self (dyadic_pos _).le))

end TestedSeries
end QG.Approximation
