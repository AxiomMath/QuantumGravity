import QG.Cutoffs.BoxTail

/-! The uniform inner comparisons of `sp:I:ct:action` on a fixed pair of counts. Finite
bounds are only needed to multiply columns, and one finite sample of the degree and
strength suffices on each late tail. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel

variable {c : Constants} {r : Regulator c} {J : Schedule r.series}
    {X : FiniteValues r} {g s j n : ℕ} {K : Set (Sample n)}

/-- A bound at one later finite degree and one strength across the
shape box. It may depend on the degree, the box and the compact test. -/
def FiniteBounds (r : Regulator c) (X : FiniteValues r) : Prop :=
  ∀ g s j : ℕ, 1 ≤ j → ∀ n (w : Mixed n) (K : Set (Sample n)), IsCompact K →
    ∀ N, ∃ d ≥ N, Even d ∧ ∃ (t : Wall) (M : ℝ),
    ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ z ∈ K, ‖X a (d,t) n w z‖ ≤ M

/-- Uniform mixed columns in the common space at each site. -/
def BoxComparison (r : Regulator c) (X : FiniteValues r) (Y : LimitValues r) : Prop :=
  ∀ g s j : ℕ, 1 ≤ j → ∀ n (w : Mixed n) (K : Set (Sample n)), IsCompact K →
    ∀ {ε : ℝ}, 0 < ε →
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ N, Even d →
      ∀ t z, z ∈ K → dist (Y a n w z) (X a (d,t) n w z) < ε

namespace BoxComparison
variable {Y : LimitValues r} (B : BoxComparison r X Y) (hj : 1 ≤ j) (hK : IsCompact K)
include B hj hK

theorem terms (L : Terms n) :
    Tendsto (fun i => dist (combine (Y i.a) L i.z) (combine (X i.a i.m) L i.z))
      (boxTail g s j K) (𝓝 0) := by
  apply sumTermsLimit (E := fun i : BoxSample (Sample n) => (r.H i.a).E)
    (X := fun i w => Y i.a n w i.z) (Y := fun i w => X i.a i.m n w i.z) L
  intro w
  exact (boxTendsto fun _ => dist_nonneg).mpr fun _ hε => B g s j hj n w K hK hε

theorem bound (hb : FiniteBounds r X) (L : Terms n) :
    ∃ M : ℝ, ∀ᶠ i in boxTail g s j K, ‖combine (Y i.a) L i.z‖ ≤ M := by
  apply sumTermsBound (E := fun i : BoxSample (Sample n) => (r.H i.a).E)
    (X := fun i w => Y i.a n w i.z) L
  intro w
  obtain ⟨N,hN⟩ := B g s j hj n w K hK zero_lt_one
  obtain ⟨d,hd,he,t,M,hM⟩ := hb g s j hj n w K hK N
  refine ⟨1 + M,boxEventually.mpr ⟨0,fun a hg hs ha _ _ _ _ z hz => ?_⟩⟩
  have h := hN a hg hs ha d hd he t z hz
  rw [dist_eq_norm] at h
  have hl := (norm_sub_norm_le _ _).trans h.le
  change ‖Y a n w z‖ ≤ 1 + M
  linarith [hM a hg hs ha z hz]

theorem inner (hb : FiniteBounds r X) (L M : Terms n) :
    Tendsto (fun i => dist ⟪combine (Y i.a) L i.z, combine (Y i.a) M i.z⟫_ℂ
      ⟪combine (X i.a i.m) L i.z, combine (X i.a i.m) M i.z⟫_ℂ) (boxTail g s j K) (𝓝 0) :=
  movingInner (F := fun i : BoxSample (Sample n) => r.H i.a)
    (B.terms hj hK L) (B.terms hj hK M) (B.bound hj hK hb L) (B.bound hj hK hb M)

theorem columns (hb : FiniteBounds r X) (hx : FiniteRuns r X)
    (hy : ∀ a, Runs (r.law a none).dyn (Y a))
    (w u : Pattern n) (d e : List (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ k ≥ N, Even k → ∀ t z, z ∈ K →
      ColumnClose (r.law a (some (k,t))).dyn (r.law a none).dyn
        (LinearIsometryEquiv.refl ℂ _) w u d e z.1 z.2 ε := by
  let L := derivatives c.hbar w d
  let M := derivatives c.hbar u e
  have hA := (B.terms (g := g) (s := s) hj hK L).eventually (gt_mem_nhds hε)
  have hB := (B.terms (g := g) (s := s) hj hK M).eventually (gt_mem_nhds hε)
  have hC := (B.inner (g := g) (s := s) hj hK hb L (prepend .energy M)).eventually
    (gt_mem_nhds hε)
  obtain ⟨N,hN⟩ := boxEventually.mp (hA.and (hB.and hC))
  refine ⟨max N (r.series.threshold g s),fun a hg hs ha k hk he t z hz => ?_⟩
  subst g s
  obtain ⟨hk,ht⟩ := max_le_iff.mp hk
  obtain ⟨h₁,h₂,h₃⟩ := hN a rfl rfl ha k hk he t z hz
  have hf := hx a k he ht t
  have hi := hy a
  refine ⟨_,_,_,_,_,_,hf.mixed (oscillatorHalfStep _) w d z, hf.mixed (oscillatorHalfStep _) u e z,
    hi.mixed (oscillatorHalfStep _) w d z,hi.mixed (oscillatorHalfStep _) u e z, ?_, ?_,
    hf.pair L M z,hi.pair L M z,?_⟩
  · rw [← dist_eq_norm,dist_comm]; exact h₁
  · rw [← dist_eq_norm,dist_comm]; exact h₂
  · rw [← dist_eq_norm,dist_comm]; exact h₃

end BoxComparison

namespace BlockTests
variable (B : BlockTests r J X) (hj : 1 ≤ j) (hK : IsCompact K)

theorem comparison : BoxComparison r X B.limit := B.box

include hj hK

theorem terms (L : Terms n) :
    Tendsto (fun i => dist (combine (B.limit i.a) L i.z) (combine (X i.a i.m) L i.z))
      (boxTail g s j K) (𝓝 0) :=
  B.comparison.terms hj hK L

theorem bound (hb : FiniteBounds r X) (L : Terms n) :
    ∃ M : ℝ, ∀ᶠ i in boxTail g s j K, ‖combine (B.limit i.a) L i.z‖ ≤ M :=
  B.comparison.bound hj hK hb L

theorem inner (hb : FiniteBounds r X) (L M : Terms n) :
    Tendsto (fun i => dist ⟪combine (B.limit i.a) L i.z, combine (B.limit i.a) M i.z⟫_ℂ
      ⟪combine (X i.a i.m) L i.z, combine (X i.a i.m) M i.z⟫_ℂ) (boxTail g s j K) (𝓝 0) :=
  B.comparison.inner hj hK hb L M

theorem columns (hb : FiniteBounds r X) (hx : FiniteRuns r X)
    (hy : ∀ a, Runs (r.law a none).dyn (B.limit a))
    (w u : Pattern n) (d e : List (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ k ≥ N, Even k → ∀ t z, z ∈ K →
      ColumnClose (r.law a (some (k,t))).dyn (r.law a none).dyn
        (LinearIsometryEquiv.refl ℂ _) w u d e z.1 z.2 ε :=
  B.comparison.columns hj hK hb hx hy w u d e hε

end BlockTests
end QG.Cutoffs
