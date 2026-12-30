import QG.Scalar.Scattering.LowerClock.LateBandArity
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSplice
import QG.Scalar.Scattering.SoftLimits.Packets.FastTrialCut

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

/-- At sufficiently small positive dilations, both free trial waves lie in
the lower-clock cut and the insertion derivative reads the physical band
series at their occupations. -/
theorem late_insert_entry {c : Constants} {x : Realized c} {p : Packets x}
    {A : CollisionData} {ϑ : Cutoff} {d : ActiveBands.Data} {B : ℝ}
    (D : LowerClock.Data p A ϑ d B) {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u v, supported P u → supported Q v →
      Ordered (cartesian c u) → Ordered (cartesian c v) → ∀ t : ℝ,
      let U := x.F.free t (p.trial a u)
      let V := x.F.free t (p.trial a v)
      ∃ g f, HasDerivAt (fun r => D.insert.run r U) g 0 ∧
        HasDerivAt (fun r => D.insert.run r V) f 0 ∧
        HasSum (fun j => ∑ n ∈ Finset.range (min r s - 1), RadialForms.lifted x
          (RadialForms.active p ϑ (some (ActiveBands.width d j))
            (ActiveBands.block d A c j (r-n) (s-n))) n U V) ⟪V,g⟫_ℂ ∧
        ⟪U,f⟫_ℂ = -conj ⟪V,g⟫_ℂ := by
  obtain ⟨δ, hδ, hP, hQ, _⟩ := h.2.2
  have hLeft := fastTrial_free_cut p hr h.1 hδ (fun k hk => (hP k hk).1) D.shifts.small.1
  have hRight := fastTrial_free_cut p hs h.2.1 hδ (fun k hk => (hQ k hk).1) D.shifts.small.1
  filter_upwards [hLeft, hRight] with a hLeft hRight
  intro u v hu hv hOrdU hOrdV t U V
  let N := max r s
  have hrN : r ≤ N := le_max_left _ _
  have hsN : s ≤ N := le_max_right _ _
  obtain ⟨_, hU0, hU⟩ := hLeft u hu hOrdU t
  obtain ⟨_, hV0, hV⟩ := hRight v hv hOrdV t
  have hUc := hU N hrN
  have hVc := hV N hsN
  have heU := LowerClock.cut_boundedEnergy x B N U
  have heV := LowerClock.cut_boundedEnergy x B N V
  rw [hUc.2] at heU
  rw [hVc.2] at heV
  obtain ⟨g, hg⟩ := D.insert.core U ⟨N, B, heU, hUc.1⟩
  obtain ⟨f, hf⟩ := D.insert.core V ⟨N, B, heV, hVc.1⟩
  obtain ⟨hUV, hSum⟩ := fastSplice_cut hUc.2 hVc.2
    (D.lifted N B U V g heU heV hUc.1 hVc.1 hg)
  obtain ⟨hVU, hReverse⟩ := fastSplice_cut hVc.2 hUc.2
    (D.lifted N B V U f heV heU hVc.1 hUc.1 hf)
  refine ⟨g, f, hg, hf, hSum.congr_fun fun j =>
    (late_band_arity p A ϑ d j hr hs hrN hsN U V hU0 hV0 (hUV j) (hVU j)).symm, ?_⟩
  exact hReverse.unique (hSum.star.neg.congr_fun fun j => lowerClock_band_skew p A ϑ d j N U V)

end QG.Scalar.Scattering
