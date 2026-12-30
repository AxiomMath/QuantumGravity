import QG.Cutoffs.NumberCompact
import QG.Oscillator.Replacement

/-! Uniform estimates of each mixed column in all fixed number
graphs, including the intervening time factors. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator Spectral

variable {c : Constants} {p : Plan c} {a : Site} {n : ℕ} {Ω : Type}

theorem BoundedPowers.numbers {g s : ℕ} {hbar : ℝ} {hh : 0 < hbar}
    {H : Hilbert} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {ι : Type} {l : Filter ι}
    {d : ι → Occupation (g+s) → ℝ} {Y : ι → Ω → H.E}
    (h : BoundedPowers l (profileSpectrum hh U d) Y)
    (hd : ∀ᶠ i in l, ∀ m, shiftLevel m ≤ d i m) :
    BoundedPowers l (fun _ => number hh U) Y := by
  intro k
  obtain ⟨C,hC,hc⟩ := h k
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,hd] with m hm hstep t
  exact (number_bound_of_weight hh U hstep (hm t)).2

theorem Layers.numbers (L : Layers p a) {Y : ℕ × Wall → Ω → (p.H a).E}
    (h : BoundedPowers (degreeTail a p.series) L.scaleAt Y) :
    BoundedPowers (degreeTail a p.series) (fun _ => number c.quantum (p.coordinates a)) Y := by
  obtain ⟨_,_,ht⟩ := L.steps
  exact BoundedPowers.numbers (d := L.diagonal) h (ht.mono fun _ => And.left)

namespace Visits

variable (V : Visits p) (a : Site) (L : Layers p a)

include L in
theorem numberBounds (u : Mixed n) {K : Set (Sample n)} (hK : IsCompact K) :
    BoundedPowers (degreeTail a p.series) (fun _ => number c.quantum (p.coordinates a))
      (fun m (z : K) => V.values a m n u z) :=
  L.numbers (V.groundPowers L u hK)

include L in
theorem vacuumCluster (f : Ultrafilter (ℕ × Wall)) (hf : ↑f ≤ degreeTail a p.series) :
    ∃ v, Tendsto (fun m => (V.walled a m).dyn.S.vacuum) f (𝓝 v) :=
  (L.numbers (V.vacuumPowers (Ω := Unit) a L)).extract f
    (tendsto_id.mono_right hf) (fun _ => ())

include L in
theorem displacedCluster (f : Ultrafilter (ℕ × Wall)) (hf : ↑f ≤ degreeTail a p.series) :
    DisplacedImages f (V.walled a) c.quantum (p.basis a) (p.coordinates a) := by
  intro u
  let z : Sample 1 := (fun _ => (u,0,⟨0,le_rfl⟩),0)
  have he : labelAt z 0 = u := by simp [labelAt,z]
  obtain ⟨v,hv⟩ := (V.numberBounds a L [.energy,.disp 0] (isCompact_singleton (x := z))).extract
    f (tendsto_id.mono_right hf) (fun _ => ⟨z,rfl⟩)
  refine ⟨fun m => V.values a m 1 [.energy,.disp 0] z,v,?_,hv⟩
  filter_upwards [(evenTail a p.series).filter_mono hf] with m hm
  have hr := V.runs a _ hm m.2
  have hg := hr.step 1 .energy [.disp 0] z
  rw [hr.disp,hr.start,he,(V.model a _ hm m.2).displacement] at hg
  exact hg

/-- Construction of the limiting model without finite word difference estimates. Use one
refinement only for existence. -/
theorem install (a : Site) (L : Layers p a) :
    ∃ A, EntireModel (p.basis a) L.radial (V.band a) A := by
  let _ := degreeNonempty a p.series
  let f := Ultrafilter.of (degreeTail a p.series)
  have hf : ↑f ≤ degreeTail a p.series := Ultrafilter.of_le _
  obtain ⟨v,hv⟩ := V.vacuumCluster a L f hf
  have hp : OnPolynomials f (V.walled a) c.quantum (p.coordinates a)
      (L.series.action c.quantum (p.coordinates a)) := by
    intro q
    obtain ⟨y,hy,ht⟩ := V.onCore a L q
    exact ⟨y,hy.filter_mono hf,ht.mono_left hf⟩
  exact L.radial.install (Nat.add_pos_left a.hg _) hp ((V.tail a).filter_mono hf) hv
    (V.displacedCluster a L f hf)

end Visits
end QG.Cutoffs
