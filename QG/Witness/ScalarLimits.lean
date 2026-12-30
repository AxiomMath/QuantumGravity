import QG.Witness.SiteSelection
import QG.Cutoffs.Calibration

/-! A scalar criterion for finite count comparison. Test each mixed
column against a single displaced vacuum at one reference level of
its own site. This retains the phase across all degrees and walls. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Witness
open ScalarModel Recognition Cutoffs

variable {c : Constants} {r : Regulator c} {C : Continuum c.hbar} {H : Hilbert}

def probe (X : Values H) (f : Label) : H.E := X 1 [.disp 0] (waitSample f 0)

theorem probe_eq {hbar : ℝ} {D : Dynamics H hbar} {X : Values H} (h : Runs D X) (f : Label) :
    probe X f = D.displaced f := by
  rw [probe,h.disp,h.start]
  simp only [Dynamics.displaced,labelAt,waitSample,zero_smul,add_zero]

def reference (J : ℕ → ℕ → ℕ) (g s : ℕ) : ℕ × Wall :=
  (J g s + J g s, ⟨1,by norm_num⟩)

variable {bg bs : ℕ} {J : ℕ → ℕ → ℕ}

def atReference (i : Setting bg bs J) : Setting bg bs J :=
  { i with
    degree := (reference J i.g i.s).1
    even := ⟨_,rfl⟩
    later := Nat.le_add_right _ _
    wall := (reference J i.g i.s).2 }

theorem referenceLimit : Tendsto atReference (Setting.removal bg bs J) (Setting.removal bg bs J) := by
  intro B hB
  obtain ⟨N,hN⟩ := Setting.eventually_removal.mp
    (show ∀ᶠ i in Setting.removal bg bs J, i ∈ B from hB)
  exact Setting.eventually_removal.mpr ⟨N,fun i => hN (atReference i)⟩

def placedLimit (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C)
    (X : FiniteValues r) (Z : Values C.H) : Prop :=
  ∀ bg bs, RawLimit (F := fun i => r.H (site i)) (Setting.removal bg bs r.series.threshold)
    (fun i => U (site i)) (fun i => X (site i) (i.degree,i.wall)) Z

def siteProbe (r : Regulator c) (X : FiniteValues r) (a : Site) (f : Label) : (r.H a).E :=
  probe (X a (reference r.series.threshold a.g a.s)) f

structure ScalarTests (r : Regulator c) (C : Continuum c.hbar)
    (X : FiniteValues r) (Z : Values C.H) : Prop where
  norms : ∀ bg bs n (w : Mixed n) K, IsCompact K →
    TendstoUniformlyOn
      (fun i : Setting bg bs r.series.threshold => fun z => ‖X (site i) (i.degree,i.wall) n w z‖)
      (fun z => ‖Z n w z‖) (Setting.removal bg bs r.series.threshold) K
  pairings : ∀ bg bs (f : Label) n (w : Mixed n) K, IsCompact K →
    TendstoUniformlyOn
      (fun i : Setting bg bs r.series.threshold => fun z =>
        ⟪siteProbe r X (site i) f,X (site i) (i.degree,i.wall) n w z⟫_ℂ)
      (fun z => ⟪C.D.displaced f,Z n w z⟫_ℂ) (Setting.removal bg bs r.series.threshold) K

variable {X : FiniteValues r} {Z : Values C.H} (hz : Runs C.D Z)
    {U : Placement r C}
include hz

theorem placedLimit.probes (h : placedLimit r C U X Z) (bg bs : ℕ) (f : Label) :
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      U (site i) (siteProbe r X (site i) f))
      (Setting.removal bg bs r.series.threshold) (𝓝 (C.D.displaced f)) := by
  rw [← probe_eq hz]
  exact ((h bg bs 1 [.disp 0] {waitSample f 0} isCompact_singleton).tendsto_at
    (Set.mem_singleton (waitSample f 0))).comp referenceLimit

theorem placedLimit.scalar (h : placedLimit r C U X Z) : ScalarTests r C X Z := by
  constructor
  · intro bg bs n w K hK
    apply compactUniform hK (hz.regular n w K hK).norm
    intro z hz'
    simpa only [LinearIsometryEquiv.norm_map] using
      (moving (h bg bs n w K hK) (hz.regular n w K hK) hz').norm
  intro bg bs f n w K hK
  apply compactUniform hK (continuousOn_const.inner (hz.regular n w K hK))
  intro z hz'
  simpa only [Function.comp_apply, LinearIsometryEquiv.inner_map_map] using
    ((h.probes hz bg bs f).comp tendsto_fst).inner (𝕜 := ℂ)
      (moving (h bg bs n w K hK) (hz.regular n w K hK) hz')

namespace ScalarTests
variable (h : ScalarTests r C X Z)
include h

theorem gram (bg bs : ℕ) (f g : Label) :
    Tendsto (fun i : Setting bg bs r.series.threshold =>
      ⟪siteProbe r X (site i) f,siteProbe r X (site i) g⟫_ℂ)
      (Setting.removal bg bs r.series.threshold) (𝓝 ⟪C.D.displaced f,C.D.displaced g⟫_ℂ) := by
  rw [← probe_eq hz g]
  exact ((h.pairings bg bs f 1 [.disp 0] {waitSample g 0} isCompact_singleton).tendsto_at
    (Set.mem_singleton (waitSample g 0))).comp referenceLimit

theorem select : ∃ U, placedLimit r C U X Z := by
  obtain ⟨f,hf⟩ := totalLabels r C
  obtain ⟨V,hV⟩ := registerSites (r := r) (C := C) (fun a => siteProbe r X a ∘ f)
    (C.D.displaced ∘ f) (fun g s j k => h.gram hz g s (f j) (f k))
  refine ⟨V,fun bg bs n w K hK => compactUniform hK (hz.regular n w K hK) ?_⟩
  intro z hz'
  apply tendstoOnMovingTotal hf (v := fun p j => V (site p.1) (siteProbe r X (site p.1) (f j)))
  · exact fun j => (hV bg bs j).comp tendsto_fst
  · simp only [LinearIsometryEquiv.norm_map]
    exact moving (h.norms bg bs n w K hK) (hz.regular n w K hK).norm hz'
  · intro j
    simp only [LinearIsometryEquiv.inner_map_map]
    exact moving (h.pairings bg bs (f j) n w K hK)
      (continuousOn_const.inner (hz.regular n w K hK)) hz'

end ScalarTests

theorem scalarIff : ScalarTests r C X Z ↔ ∃ U, placedLimit r C U X Z :=
  ⟨fun h => h.select hz,fun ⟨_,h⟩ => h.scalar hz⟩

end QG.Witness
