import QG.Cutoffs.RightFactor

/-! At step i+1 the input exponent is 1/(i+1). The wall at degree
d has its own exponent 1/d. Each comparison uses operator norm. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction

variable {c : Constants} {p : Plan c} {k g s j n : ℕ}

/-- Finite differences only. The unwalled products obey right
composition, as follows for actual products from RightFactor.ofGraphs. -/
structure RootTests (V : Visits p) (k : ℕ) where
  bare : ∀ a, ℕ → Decay → Products (p.H a)
  factor : ∀ a d n (w : Mixed n) z,
    RightFactor c.quantum (p.coordinates a) (fun β => bare a d β n w z)
  tests : ∀ g s j, 1 ≤ j → ∀ n (w : Mixed n) K, IsCompact K → ∃ N,
    ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ i ≥ N,
      Even (V.schedule.cut (i+1)) ∧
      ∀ d, V.schedule.cut i < d → d ≤ V.schedule.cut (i+1) → Even d → ∀ z ∈ K,
        dist (bare a (V.schedule.cut i) (reciprocal i) n w z)
          (bare a d (reciprocal i) n w z) ≤ dyadic (i+1) ∧
        ∀ t, dist (bare a d (reciprocal (d-1)) n w z)
          (V.damped a (d,t) (reciprocal (d-1)) k n w z) ≤ dyadic d

namespace RootTests

variable {V : Visits p} (G : RootTests V k) (β : Decay)

def limit (a : Site) : Products (p.H a) :=
  fun n w => blockLimit V.schedule (fun d => G.bare a d β n w)

theorem bounds (g s j : ℕ) (hj : 1 ≤ j) (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j →
      BlockBounds V.schedule (fun d => G.bare a d β n w)
        (fun m => V.damped a m β k n w) K N := by
  obtain ⟨N,hN⟩ := G.tests g s j hj n w K hK
  obtain ⟨M,hM⟩ := reciprocalSmall β
  refine ⟨max N M,fun a hg hs ha => ?_⟩
  have h := hN a hg hs ha
  constructor
  · exact fun i hi => (h i (le_of_max_le_left hi)).1
  · intro i hi d hd hD he z hz
    have hc := ((h i (le_of_max_le_left hi)).2 d hd hD he z hz).1
    exact ((G.factor a _ n w z).dist_le (G.factor a d n w z)
      (hM i (le_of_max_le_right hi))).trans hc
  · intro i hi d hd hD he t z hz
    have hc := ((h i (le_of_max_le_left hi)).2 d hd hD he z hz).2 t
    have hlt : M < d :=
      lt_of_le_of_lt ((le_of_max_le_right hi).trans (V.schedule.grows.id_le i)) hd
    exact ((G.factor a d n w z).dist_le (V.rightFactor a he t k w z)
      (hM (d-1) (by omega))).trans hc

theorem uniform (a : Site) (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun m => V.damped a m β k n w) (G.limit β a n w)
      (degreeTail a p.series) K := by
  obtain ⟨j,hj,ha⟩ := someBox a
  obtain ⟨_,h⟩ := G.bounds β a.g a.s j hj w K hK
  exact (h a rfl rfl ha).uniform a

theorem uniformInput (a : Site) (v : (p.H a).E) (w : Mixed n)
    (K : Set (Sample n)) (hK : IsCompact K) :
    TendstoUniformlyOn (fun m => atInput (V.damped a m β k) v n w) (atInput (G.limit β a) v n w)
      (degreeTail a p.series) K := by
  let e := ContinuousLinearMap.apply ℂ (p.H a).E v
  exact e.uniformContinuous.comp_tendstoUniformlyOn (G.uniform β a w K hK)

theorem point (a : Site) (v : (p.H a).E) (w : Mixed n) (z : Sample n) :
    Tendsto (fun m => V.damped a m β k n w z v) (degreeTail a p.series)
      (𝓝 (G.limit β a n w z v)) :=
  (G.uniformInput β a v w {z} isCompact_singleton).tendsto_at rfl

theorem box (hj : 1 ≤ j) (w : Mixed n) (K : Set (Sample n)) (hK : IsCompact K) :
    Tendsto (fun i => dist (G.limit β i.a n w i.z) (V.damped i.a i.m β k n w i.z))
      (boxTail g s j K) (𝓝 0) := by
  obtain ⟨N,hN⟩ := G.bounds β g s j hj w K hK
  refine (boxTendsto fun _ => dist_nonneg).mpr fun ε hε => ?_
  obtain ⟨D,hD⟩ := blockThreshold V.schedule N hε
  refine ⟨D,fun a hg hs ha d hd he t z hz => ?_⟩
  obtain ⟨_,hi,h₁,h₂,h₃⟩ := hD d hd
  exact ((hN a hg hs ha).error hi h₁ h₂ he t hz).trans_lt h₃

theorem terms (hj : 1 ≤ j) (L : Terms n) (K : Set (Sample n)) (hK : IsCompact K) :
    Tendsto (fun i => dist (combineOp (G.limit β i.a) L i.z)
      (combineOp (V.damped i.a i.m β k) L i.z)) (boxTail g s j K) (𝓝 0) :=
  sumTermsLimit (E := fun i : BoxSample (Sample n) => Op (p.H i.a))
    (X := fun i w => G.limit β i.a n w i.z) (Y := fun i w => V.damped i.a i.m β k n w i.z)
    L fun w => G.box β hj w K hK

end RootTests
end QG.Cutoffs
