import QG.Scalar.Scattering.LateTime.Waves.LateSliceProfile
import QG.Scalar.Scattering.Radial.LateMassLocal
import QG.Scalar.Scattering.LateTime.Angles.LateSharedMass

/-! The radial pairing at positive spectator count admits a fixed
mass trim. After trimming, the principal term is exactly zero. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

variable {c : Constants} {x : Realized c} {r s n : ℕ}
  {P : Set (Shell (r+n))} {Q : Set (Shell (s+n))} {z : Shell n} {μ : ℝ}
  {u f : Sector r} {v g : Sector s}

theorem late_shared_disjoint (hr : 2 ≤ r) (hs : 2 ≤ s) (hn : 0 < n) (hard : Hard P Q)
    (hu : LateSliceProfile P z μ u f) (hv : LateSliceProfile Q z μ v g) :
    ∀ k l, total k = total l → symmetrize f k ≠ 0 → symmetrize g l ≠ 0 → False := by
  intro k l he hk hl
  obtain ⟨σ,hσ⟩ := hu.mem hk
  obtain ⟨τ,hτ⟩ := hv.mem hl
  exact shared_spectator_excluded hr hs hn hard k l z he σ τ hσ hτ

theorem late_shared_entry (p : Packets x) (ϑ : Cutoff)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hn : 0 < n) (hard : Hard P Q) :
    ∃ m > (0 : ℝ), ∀ {z : Shell n} {u f : Sector r} {v g : Sector s},
      LateSliceProfile P z m u f → LateSliceProfile Q z m v g →
      ∀ {a : ℝ}, 0 < a → ∀ {w : ℝ}, WidthValid (some w) → ∀ t (K : KernelRS r s),
        RadialForms.active p ϑ (some w) K (lateTimed c a t u) (lateTimed c a t v) =
          RadialForms.active p ϑ (some w) K
            (lateTimed c a t (symmetrize f)) (lateTimed c a t (symmetrize g)) := by
  obtain ⟨m,hm,h⟩ := late_shared_mass_dilate hr hs hn hard (Real.exp 1)
  refine ⟨m,hm,?_⟩
  intro z u f v g hu hv a ha w hw t K
  refine late_mass_local p ϑ hw hr hs K fun k l hsp hkl hlk hk hl => ?_
  obtain ⟨he,hf⟩ := h a ha k l (a • z) (hu.timed_mem ha hk)
    (hv.timed_mem ha hl) hsp hkl hlk
  exact ⟨hu.timed_eq ha t he,hv.timed_eq ha t hf⟩

theorem late_shared_empty (p : Packets x) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (hr : 2 ≤ r) (hs : 2 ≤ s) (K : KernelRS r s)
    (hu : LateSliceProfile P z μ u f)
    (hz : z ∉ (fun q : Shell (r+n) => fun i => q (Fin.natAdd r i)) '' permutedShellSet P)
    (a t : ℝ) (V : Sector s) :
    RadialForms.active p ϑ (some w) K (lateTimed c a t u) V = 0 := by
  have hu₀ : u = 0 := by
    funext q
    by_contra hq
    exact hz ⟨_,(hu q).1 hq, funext fun j => Fin.append_right q z j⟩
  have he : lateTimed c a t u = 0 := by
    funext q i
    simp [lateTimed,labTimedSector,rescalePacket,hu₀]
  rw [he,late_mass_local p ϑ hw hr hs K (u := 0) (v := V) (u' := 0) (v' := 0)
    (fun _ _ _ _ _ h _ => (h.elim (fun h => h rfl) (fun h => h rfl)).elim)]
  simp [RadialForms.active,RadialForms.entry,contraction]

end QG.Scalar.Scattering
