import QG.Cutoffs.Boxes
import QG.Cutoffs.Columns
import QG.Construction.Convergence

/-! Passage from the local stage tests in Volume I to two rectangular filters. A site has
one identification across every finite degree and infinity. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar}
    {U : Placement r C}

abbrev FiniteValues (r : Regulator c) := ∀ a, ℕ × Wall → Values (r.H a)
abbrev LimitValues (r : Regulator c) := ∀ a, Values (r.H a)

def FiniteRuns (r : Regulator c) (X : FiniteValues r) : Prop :=
  ∀ a d, Even d → r.series.threshold a.g a.s ≤ d → ∀ s,
    Runs (r.law a (some (d,s))).dyn (X a (d,s))

def AtSite (r : Regulator c) (X : FiniteValues r) (a : Site) (Y : Values (r.H a)) : Prop :=
  Runs (r.law a none).dyn Y ∧ RawLimit (F := fun _ => r.H a) (degreeTail a r.series)
    (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E) (X a) Y

variable {X : FiniteValues r} {Y : LimitValues r} {Z : Values C.H} {a : Site}

/-- The stage can grow arbitrarily slowly in the two counts. Every
sample lies in the interior of a test. The errors are needed only on
undifferentiated products and on the eligible shape box. -/
structure StageTests (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C)
    (X : FiniteValues r) (Z : Values C.H) where
  stage : ℕ → ℕ → ℕ
  cofinal : ∀ j, ∃ N, ∀ g s, N ≤ g → N ≤ s → j ≤ stage g s
  test : ∀ n (w : Mixed n) (z : Sample n), ∃ k, ∀ᶠ y in 𝓝 z,
    ∀ a : Site, k ≤ stage a.g a.s → InBox a (stage a.g a.s) →
    ∀ d, Even d → r.series.threshold a.g a.s ≤ d → ∀ s,
      dist (U a (X a (d,s) n w y)) (Z n w y) ≤ (stage a.g a.s : ℝ)⁻¹

theorem InBox.mono {j k : ℕ} (h : InBox a j) (hjk : j ≤ k) : InBox a k :=
  ⟨fun i => (h.1 i).trans (Nat.cast_le.mpr hjk), fun i => (h.2 i).trans (Nat.cast_le.mpr hjk)⟩

namespace StageTests

variable (T : StageTests r C U X Z)

theorem grows (bg bs : ℕ) :
    Tendsto (fun i : Setting bg bs r.series.threshold => T.stage i.g i.s)
      (Setting.removal bg bs r.series.threshold) atTop := by
  refine tendsto_atTop.mpr fun k => Setting.eventually_removal.mpr ?_
  obtain ⟨N,hN⟩ := T.cofinal k
  exact ⟨N, fun i => hN i.g i.s⟩

include T in
theorem uniform (bg bs : ℕ) :
    RawLimit (F := fun i => r.H (site i)) (Setting.removal bg bs r.series.threshold)
      (fun i => U (site i)) (fun i => X (site i) (i.degree,i.wall)) Z := by
  intro n w B hB
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hB,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro z _
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  obtain ⟨k,hk⟩ := T.test n w z
  have hb := (T.grows bg bs).eventually (eventually_ge_atTop (max k (max 1 (max bg bs))))
  have hi : Tendsto (fun i : Setting bg bs r.series.threshold => (T.stage i.g i.s : ℝ)⁻¹)
      (Setting.removal bg bs r.series.threshold) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (T.grows bg bs))
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (hi.comp tendsto_fst)
  filter_upwards [hb.prod_mk (hk.filter_mono nhdsWithin_le_nhds)] with p hp
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hp.1
  rw [dist_comm]
  exact hp.2 (site p.1) h₁ ((settingBox p.1).mono h₂)
    p.1.degree p.1.even p.1.later p.1.wall

end StageTests

theorem FiniteRuns.eventual (h : FiniteRuns r X) (a : Site) :
    ∀ᶠ m in degreeTail a r.series, Runs (r.law a (some m)).dyn (X a m) :=
  degreeEventually.mpr ⟨0, fun d _ => h a d⟩

theorem AtSite.oriented {V : Values (r.H a)} (h : AtSite r X a V) (hx : FiniteRuns r X) :
    UniformColumns (F := fun _ => r.H a) (degreeTail a r.series)
      (fun m => (r.law a (some m)).dyn) (r.law a none).dyn
      (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E) :=
  h.2.columns (hx.eventual a) (fun _ => oscillatorHalfStep _) h.1 (oscillatorHalfStep _)

/-- A finite rectangle controls its entire-degree limit with the same
placement. For each individual site take the degree limit *inside* that
rectangle. No count-uniform degree threshold is needed. -/
theorem entireLimit (hy : ∀ a, AtSite r X a (Y a)) {bg bs : ℕ}
    (h : RawLimit (F := fun i => r.H (site i)) (Setting.removal bg bs r.series.threshold)
      (fun i => U (site i)) (fun i => X (site i) (i.degree,i.wall)) Z) :
    RawLimit (F := fun i => r.H (site i)) (Setting.removal bg bs r.series.threshold)
      (fun i => U (site i)) (fun i => Y (site i)) Z := by
  intro n w B hB
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Setting.eventually_removal.mp
    (Metric.tendstoUniformlyOn_iff.mp (h n w B hB) (ε / 2) (half_pos hε))
  refine Setting.eventually_removal.mpr ⟨N, fun i hg hs z hz => ?_⟩
  let _ := degreeNonempty (site i) r.series
  have hlim : Tendsto (fun m => X (site i) m n w z) (degreeTail (site i) r.series)
      (𝓝 (Y (site i) n w z)) := ((hy (site i)).2 n w B hB).tendsto_at hz
  refine lt_of_le_of_lt (le_of_tendsto ((tendsto_const_nhds (x := Z n w z)).dist
    (((U (site i)).continuous.tendsto _).comp hlim)) ?_) (half_lt_self hε)
  refine degreeEventually.mpr ⟨0, fun d _ he hd s => ?_⟩
  exact (hN {i with degree := d, even := he, later := hd, wall := s} hg hs z hz).le

theorem rectangles {S : Schedule r.series} (F : TrialFamily r S)
    (T : StageTests r C U X Z) (hx : FiniteRuns r X) (hz : Runs C.D Z)
    (hy : ∀ a, AtSite r X a (Y a))
    (hi : ∀ a, (r.law a none).dyn.simple) (bg bs : ℕ) :
    Rectangle r C U bg bs actualLevel ∧ Rectangle r C U bg bs (fun _ => none) := by
  have hf := T.uniform bg bs
  have he := entireLimit hy hf
  have cf := hf.columns (A := fun i => (r.law (site i) (actualLevel i)).dyn)
    (.of_forall fun i => hx (site i) i.degree i.even i.later i.wall)
    (fun i => oscillatorHalfStep _) hz (continuumHalfStep _)
  have ce := he.columns (A := fun i => (r.law (site i) none).dyn)
    (.of_forall fun i => (hy (site i)).1)
    (fun i => oscillatorHalfStep _) hz (continuumHalfStep _)
  exact ⟨⟨F.finiteSimple bg bs, fun n w u d e B hB ε hε =>
    Setting.eventually_removal.mp (cf n w u d e B hB ε hε)⟩,
    ⟨⟨0, fun i _ _ => hi (site i)⟩, fun n w u d e B hB ε hε =>
      Setting.eventually_removal.mp (ce n w u d e B hB ε hε)⟩⟩

/-- The count comparison on an installed continuum. Local errors
alone suffice for `StageTests.uniform` before installing those domains. -/
theorem StageTests.finiteLimit (T : StageTests r C U X Z) (_hz : Runs C.D Z) (bg bs : ℕ) :
    RawLimit (F := fun i => r.H (site i)) (Setting.removal bg bs r.series.threshold)
      (fun i => U (site i)) (fun i => X (site i) (i.degree,i.wall)) Z :=
  T.uniform bg bs

/-- Test either unequal path, and every other path with independent
divergence of the two counts. Degree, shapes and wall can all vary. -/
theorem countPath {ι : Type} {l : Filter ι} {bg bs : ℕ} {J : ℕ → ℕ → ℕ}
    (p : ι → Setting bg bs J) (hg : Tendsto (fun t => (p t).g) l atTop)
    (hs : Tendsto (fun t => (p t).s) l atTop) :
    Tendsto p l (Setting.removal bg bs J) := by
  intro B hB
  obtain ⟨N,hN⟩ := Setting.eventually_removal.mp (show ∀ᶠ i in Setting.removal bg bs J, i ∈ B from hB)
  exact ((hg.eventually (eventually_ge_atTop N)).and
    (hs.eventually (eventually_ge_atTop N))).mono fun t ht => hN _ ht.1 ht.2

end QG.Cutoffs
