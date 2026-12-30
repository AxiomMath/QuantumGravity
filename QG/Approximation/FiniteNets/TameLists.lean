import QG.Approximation.FiniteNets.GridAccuracy

/-! Take all admissible lengths at one stage together. The matrix is fixed before choosing a label or time from a test set. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar} {L : LabelLists}
    {k j : ℕ} {v : Fin k → H.E} {Z : Cutoffs.Values H}

def Pulse.entry : Pulse → ProductLetter
  | .move z => .displacement z
  | .field z => .field z

theorem Pack.enter {K : Set Label} {n : ℕ} {u : List Pulse} (h : Pack K n u) (j : ℕ) :
    InList K j n (u.map Pulse.entry) := by
  refine ⟨by rw [List.length_map]; exact h.1,fun l hl => ?_⟩
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
  cases a <;> exact ⟨h.2 _ ha,trivial⟩

theorem column_enter (D : Dynamics H c.hbar) (x : H.E) (u : List Pulse) :
    column D x (u.map Pulse.entry) = (current D).act u x := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.map_cons,column,ih]
    cases a <;> rfl

structure TameLists (D : Dynamics H c.hbar) (L : LabelLists) : Prop where
  stable : Preserved (current D) (regularSet D.energy)
  tested : ∀ j n, n ≤ j → Controlled D (L.sets n j) 0 n

def CanResolve (D : Dynamics H c.hbar) (S : ℂ → Set H.E) :=
  ∀ t > 0, t ≤ 1 → ∀ X, TotallyBounded X →
    ∃ k, ∃ (d : Levels k) (v : Fin k → H.E), GridLines D.energy t d v ∧
    v d.base = D.S.vacuum ∧ (∀ i, v i ∈ S (d.sign i)) ∧ Aims v t X

namespace TameLists

variable (h : TameLists D L)
include h

theorem compact (j : ℕ) {x : H.E} (hx : x ∈ regularSet D.energy) :
    TotallyBounded (⋃ n ∈ Iic j, testedSet D x (L.sets n j) j n) := by
  apply (totallyBounded_biUnion (finite_Iic _)).mpr
  intro n hn
  obtain ⟨_,hc⟩ := (h.tested j n hn).columns hx j
  exact hc.compact

theorem small (j : ℕ) (hv : ∀ i, v i ∈ regularSet D.energy) :
    SmallTable (current D) v L j := by
  apply (totallyBounded_iUnion.mpr (fun i => h.compact j (hv i))).subset
  rintro _ ⟨⟨⟨u,hu⟩,i⟩,rfl⟩
  obtain ⟨n,hn,hw⟩ := hu
  exact mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr ⟨n,hn, u.map Pulse.entry,hw.enter j,column_enter D _ _⟩⟩

theorem compresses {S : ℂ → Set H.E} (hr : CanResolve D S) (hz : Cutoffs.Runs D Z) :
    Compresses c (current D) Z L S := by
  intro j _ ε hε
  have hv := column_vacuum D
  have all : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ n ∈ Iic j, ∀ {k} {d : Levels k} {v : Fin k → H.E},
      GridLines D.energy t d v → v d.base = D.S.vacuum →
      Aims v t (testedSet D D.S.vacuum (L.sets n j) j n) →
      ∀ w, InList (L.sets n j) j n w →
      dist (d.run (current D) v w) (column D D.S.vacuum w) ≤ ε := by
    apply (eventually_all_finite (finite_Iic _)).mpr
    intro n hn
    obtain ⟨η,hη,hm⟩ := (h.tested _ _ hn).accuracy hv j hε
    exact ((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).mono fun _ ht => hm ht.le
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,hall⟩ := (hpos.and
    (((eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds).and all)).exists
  obtain ⟨k,d,v,hg,hv',hs,hb⟩ := hr t ht h₁.le _ (h.compact j hv)
  refine ⟨k,d,v,fun i => h.stable.ready (hg.regular i), h.small j hg.regular,
    hg.orthogonal,hs,fun n w z htest => ?_⟩
  obtain ⟨m,hm,hw,hl⟩ := L.accepts htest
  rw [← column_value hz]
  exact hall m hm hg hv' (fun x hx => hb _ (mem_iUnion₂.mpr ⟨m,hm,hx⟩)) _ ⟨hw,hl⟩

end TameLists
end QG.Approximation
