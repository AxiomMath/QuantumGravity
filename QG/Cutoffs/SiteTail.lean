import QG.Cutoffs.Counts
import QG.Approximation.Symbols.Rectangles

/-! State preparation tests before a degree schedule exists. A fixed box on sites is
exactly the image of a rectangle of settings, for any lower degree function. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel QG.Approximation

def countTail : Filter Counts := comap (fun A => min A.g A.s) atTop

def siteTail (j : ℕ) : Filter Site :=
  comap (fun a => min a.g a.s) atTop ⊓ 𝓟 {a | InBox a j}

theorem countEventually {P : Counts → Prop} :
    (∀ᶠ A in countTail, P A) ↔ ∃ N, ∀ A : Counts, N ≤ A.g → N ≤ A.s → P A := by
  rw [countTail,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun A hg hs => h _ (le_min hg hs) A rfl⟩
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    rintro _ hl A rfl
    exact h A (hl.trans (min_le_left _ _)) (hl.trans (min_le_right _ _))

theorem siteEventually {P : Site → Prop} {j : ℕ} :
    (∀ᶠ a in siteTail j, P a) ↔ ∃ N, ∀ a : Site, N ≤ a.g → N ≤ a.s → InBox a j → P a := by
  rw [siteTail,eventually_inf_principal,eventually_comap,eventually_atTop]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N,fun a hg hs => h _ (le_min hg hs) a rfl⟩
  · rintro ⟨N,h⟩
    refine ⟨N,?_⟩
    rintro _ hl a rfl
    exact h a (hl.trans (min_le_left _ _)) (hl.trans (min_le_right _ _))

theorem countIndexLimit : Tendsto Counts.index countTail atTop :=
  tendsto_atTop.mpr fun N => countEventually.mpr ⟨N,fun A hg _ =>
    hg.trans (le_countIndex A.g A.s A.hg).1⟩

variable {j bg bs : ℕ} {J : ℕ → ℕ → ℕ}

theorem countsLimit : Tendsto (fun i : Setting bg bs J => counts (site i))
    (Setting.removal bg bs J) countTail :=
  tendsto_comap_iff.mpr tendsto_comap

theorem sitesLimit :
    Tendsto site (Setting.removal bg bs J) (siteTail (max bg bs)) := by
  intro S hS
  obtain ⟨N,h⟩ := siteEventually.mp (show ∀ᶠ a in siteTail (max bg bs), a ∈ S from hS)
  exact Setting.eventually_removal.mpr ⟨N,fun i hg hs => h (site i) hg hs (setting_box i)⟩

theorem siteTail_eq (J : ℕ → ℕ → ℕ) (j : ℕ) :
    map site (Setting.removal j j J) = siteTail j := by
  apply Filter.ext
  intro S
  change (∀ᶠ i in Setting.removal j j J, site i ∈ S) ↔ (∀ᶠ a in siteTail j, a ∈ S)
  rw [siteEventually,Setting.eventually_removal]
  constructor
  · rintro ⟨N,h⟩
    refine ⟨N,fun a hg hs ha => ?_⟩
    let i : Setting j j J :=
      ⟨a.g,a.s,a.hg,a.hs,fun k => ⟨_,abs_le.mp (ha.1 k)⟩,fun k => ⟨_,abs_le.mp (ha.2 k)⟩,
        J a.g a.s + J a.g a.s,⟨_,rfl⟩,Nat.le_add_right _ _,⟨1,by norm_num⟩⟩
    exact h i hg hs
  · rintro ⟨N,h⟩
    exact ⟨N,fun i hg hs => h (site i) hg hs (by simpa only [max_self] using! setting_box i)⟩

theorem assignedEventually :
    ∀ᶠ i in Setting.removal bg bs J, InBox (site i) ((counts (site i)).index+1) :=
  Setting.eventually_removal.mpr ⟨max bg bs,fun i hg hs =>
    (eventually_assigned i (le_of_max_le_left hg) (le_of_max_le_right hs)).mono (Nat.le_succ _)⟩

end QG.Cutoffs
