import QG.Cutoffs.Counts
import QG.Approximation.Symbols.Schedule

/-! Volume I, `sp:I:ct:products`. Successive endpoint tests determine one limit on every
sample. A late wall adds exactly one error at its own degree. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel

def dyadic (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem dyadicZero : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dyadicTail {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {f : ℕ → E} {N : ℕ}
    (h : ∀ i ≥ N, dist (f i) (f (i+1)) ≤ dyadic (i+1)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) ∧
    ∀ i ≥ N, dist (f i) (limUnder atTop f) ≤ 2 * dyadic (i+1) := by
  have shifted (i : ℕ) (hi : N ≤ i) (k : ℕ) :
      dist (f (k+i)) (f (k+1+i)) ≤ dyadic (i+1) * (1/2 : ℝ)^k := by
    rw [dyadic, ← pow_add, show i+1+k = k+i+1 by omega, show k+1+i = k+i+1 by omega]
    exact h (k+i) (by omega)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/2)
    (dyadic (N+1)) (f := fun k => f (k+N)) (by norm_num) (shifted N le_rfl))
  have ht := (tendsto_add_atTop_iff_nat N).mp hx
  rw [ht.limUnder_eq]
  refine ⟨ht, fun i hi => ?_⟩
  have hh := dist_le_of_le_geometric_of_tendsto (1/2) (dyadic (i+1))
    (f := fun k => f (k+i)) (by norm_num) (shifted i hi)
    ((tendsto_add_atTop_iff_nat i).mpr ht) 0
  rw [zero_add, pow_zero, mul_one] at hh
  convert hh using 1
  ring

variable {b : Series} {S : Schedule b}

/-- Use the actual indexing and the endpoints of the single series. At a fixed pair it is
the index of that pair, independent of the shapes. -/
def ofDegrees (q : Approximation.Degrees) (h : b.threshold = q.threshold) : Schedule b where
  index := Approximation.countIndex
  covers g s hg _ := (min_le_left _ _).trans (Approximation.le_countIndex g s hg).1
  cut := q.J
  grows := q.increasing
  threshold g s _ _ := by rw [h]; rfl

theorem blockOwner (q : Approximation.Degrees) (h : b.threshold = q.threshold)
    {d i : ℕ} (hl : (ofDegrees q h).cut i < d) (hr : d ≤ (ofDegrees q h).cut (i+1)) :
    q.owner d = i+1 ∧ Even ((ofDegrees q h).cut (i+1)) :=
  ⟨q.owner_succ hl hr, q.even _⟩

/-- The preceding endpoint is well defined even at an endpoint degree. -/
theorem Schedule.block (S : Schedule b) {d k : ℕ} (h : S.cut k < d) :
    ∃ i ≥ k, S.cut i < d ∧ d ≤ S.cut (i+1) := by
  have hx : ∃ i, d ≤ S.cut (i+1) :=
    ⟨d, le_trans (Nat.le_succ d) (S.grows.id_le _)⟩
  let i := Nat.find hx
  have hdi : d ≤ S.cut (i+1) := Nat.find_spec hx
  have hk : k ≤ i := by
    by_contra! he
    exact (not_le_of_gt h) (hdi.trans (S.grows.monotone he))
  refine ⟨i,hk,?_,hdi⟩
  by_cases hz : i = 0
  · rwa [show i = k by omega]
  exact lt_of_not_ge fun he => Nat.find_min hx (m := i-1) (show i-1 < i by omega)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)])

variable {Z E : Type*} [MetricSpace E]

/-- One finite set of tests in a number graph, with the product norm
when both the vector and its image are tested. Only differences at finite
degrees occur in these hypotheses. -/
structure BlockBounds (S : Schedule b) (p : ℕ → Z → E) (x : ℕ × Wall → Z → E)
    (K : Set Z) (N : ℕ) : Prop where
  even : ∀ i ≥ N, Even (S.cut (i+1))
  step : ∀ i ≥ N, ∀ d, S.cut i < d → d ≤ S.cut (i+1) → Even d →
    ∀ z ∈ K, dist (p (S.cut i) z) (p d z) ≤ dyadic (i+1)
  wall : ∀ i ≥ N, ∀ d, S.cut i < d → d ≤ S.cut (i+1) → Even d →
    ∀ s z, z ∈ K → dist (p d z) (x (d,s) z) ≤ dyadic d

variable [CompleteSpace E] [Nonempty E] {K : Set Z} {N : ℕ}
    {p : ℕ → Z → E} {x : ℕ × Wall → Z → E}

def blockLimit (S : Schedule b) (p : ℕ → Z → E) (z : Z) : E :=
  limUnder atTop (fun i => p (S.cut i) z)

theorem BlockBounds.endpoint (h : BlockBounds S p x K N) {z : Z} (hz : z ∈ K) :
    Tendsto (fun i => p (S.cut i) z) atTop (𝓝 (blockLimit S p z)) ∧
    ∀ i ≥ N, dist (p (S.cut i) z) (blockLimit S p z) ≤ 2 * dyadic (i+1) :=
  dyadicTail fun i hi => h.step i hi _ (S.grows (Nat.lt_succ_self _)) le_rfl
    (h.even i hi) _ hz

/-- At Jᵢ < D ≤ Jᵢ₊₁, the two geometric tails and the one temporary wall. -/
theorem BlockBounds.error (h : BlockBounds S p x K N) {i d : ℕ} (hi : N ≤ i)
    (hd : S.cut i < d) (hD : d ≤ S.cut (i+1)) (he : Even d) (s : Wall)
    {z : Z} (hz : z ∈ K) :
    dist (blockLimit S p z) (x (d,s) z) ≤ dyadic d + 3 * dyadic (i+1) := by
  have ht := (h.endpoint hz).2 i hi
  rw [dist_comm] at ht
  apply le_trans (dist_triangle4 _ (p (S.cut i) z) (p d z) _)
  linarith [h.step i hi d hd hD he _ hz, h.wall i hi d hd hD he s _ hz]

theorem blockThreshold (S : Schedule b) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, ∀ d ≥ D, ∃ i ≥ N, S.cut i < d ∧ d ≤ S.cut (i+1) ∧
      dyadic d + 3 * dyadic (i+1) < ε := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (dyadicZero.eventually (gt_mem_nhds
    (show 0 < ε/4 by positivity)))
  refine ⟨max L (S.cut (max L N) + 1), fun d hd => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hd
  obtain ⟨i,hi,hdi,hid⟩ := S.block h₂
  refine ⟨i,(le_max_right _ _).trans hi,hdi,hid,?_⟩
  linarith [hL d h₁, hL (i+1) (by omega)]

theorem BlockBounds.uniform (h : BlockBounds S p x K N) (a : Site) :
    TendstoUniformlyOn x (blockLimit S p) (degreeTail a b) K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨D,hD⟩ := blockThreshold S N hε
  refine degreeEventually.mpr ⟨D, fun d hd he _ s z hz => ?_⟩
  obtain ⟨_,hi,hd₁,hd₂,ht⟩ := hD d hd
  exact (h.error hi hd₁ hd₂ he s hz).trans_lt ht

variable {c : Constants} {r : Regulator c} {J : Schedule r.series}
    {X : FiniteValues r}

/-- The construction supplies one unwalled endpoint sequence, with finite estimates on each
enlarged box. An earlier count never leaves the comparison. -/
structure BlockTests (r : Regulator c) (J : Schedule r.series) (X : FiniteValues r) where
  bare : ∀ a, ℕ → Values (r.H a)
  tests : ∀ g s j, 1 ≤ j → ∀ n (w : Mixed n) K, IsCompact K → ∃ N,
    ∀ a : Site, a.g = g → a.s = s → InBox a j →
      BlockBounds J (fun d => bare a d n w) (fun m => X a m n w) K N

namespace BlockTests
variable (B : BlockTests r J X)

def limit : LimitValues r := fun a n w => blockLimit J (fun d => B.bare a d n w)

/-- One threshold over an arbitrary shape box at these fixed counts. -/
theorem box (g s j : ℕ) (hj : 1 ≤ j) (n) (w : Mixed n) (K : Set (Sample n))
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ D, Even d →
      ∀ strength z, z ∈ K → dist (B.limit a n w z) (X a (d,strength) n w z) < ε := by
  obtain ⟨N,hN⟩ := B.tests g s j hj n w K hK
  obtain ⟨D,hD⟩ := blockThreshold J N hε
  refine ⟨D, fun a hg hs ha d hd he strength z hz => ?_⟩
  obtain ⟨_,hi,hd₁,hd₂,ht⟩ := hD d hd
  exact ((hN a hg hs ha).error hi hd₁ hd₂ he strength hz).trans_lt ht

theorem raw (a : Site) : RawLimit (F := fun _ => r.H a) (degreeTail a r.series)
    (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E) (X a) (B.limit a) := by
  obtain ⟨j,hj,ha⟩ := someBox a
  intro n w K hK
  obtain ⟨_,hN⟩ := B.tests a.g a.s j hj n w K hK
  exact (hN a rfl rfl ha).uniform a

theorem tendsto (a : Site) {n : ℕ} (w : Mixed n) (z : Sample n) :
    Tendsto (fun m => X a m n w z) (degreeTail a r.series) (𝓝 (B.limit a n w z)) :=
  (B.raw a n w {z} isCompact_singleton).tendsto_at rfl

theorem regular (h : FiniteRuns r X) (a : Site) (n) (w : Mixed n) (K : Set (Sample n))
    (hK : IsCompact K) : ContinuousOn (B.limit a n w) K := by
  let _ := degreeNonempty a r.series
  exact (B.raw a n w K hK).continuousOn
    ((h.eventual a).frequently.mono fun _ hm => hm.regular n w K hK)

end BlockTests
end QG.Cutoffs
