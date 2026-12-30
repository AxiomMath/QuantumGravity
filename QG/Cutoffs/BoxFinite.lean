import QG.Cutoffs.BoxWords
import QG.Cutoffs.Construction

/-! The parameter space at fixed counts. A single finite norm bound
can be obtained at strength one. Bottom errors use their own finite
tests, with no reference to a limiting eigenvalue in the tests. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Construction Oscillator

variable {c : Constants} {r : Regulator c} {X : FiniteValues r} {p : Plan c}
    {g s j : ℕ}

def boxSite (hg : 0 < g) (hs : 0 < s) (θ : Shape j × Shape j) : Site where
  g := g
  s := s
  hg := hg
  hs := hs
  tensor i := θ.1 i
  scalar i := θ.2 i
  tensorBound := ⟨j,fun i => abs_le.mpr (θ.1 i).property⟩
  scalarBound := ⟨j,fun i => abs_le.mpr (θ.2 i).property⟩

theorem boxSite_mem (hg : 0 < g) (hs : 0 < s) (θ : Shape j × Shape j) :
    InBox (boxSite hg hs θ) j :=
  ⟨fun i => abs_le.mpr (θ.1 i).property,fun i => abs_le.mpr (θ.2 i).property⟩

theorem InBox.represents {a : Site} (ha : InBox a j) :
    ∃ θ : Shape j × Shape j, boxSite a.hg a.hs θ = a :=
  ⟨(fun i => ⟨_,abs_le.mp (ha.1 i)⟩, fun i => ⟨_,abs_le.mp (ha.2 i)⟩), rfl⟩

theorem FiniteBounds.ofContinuous
    (h : ∀ {g s j} (hg : 0 < g) (hs : 0 < s), 1 ≤ j → ∀ n (w : Mixed n),
      ∃ N, ∀ d ≥ N, Even d →
        Continuous fun v : (Shape j × Shape j) × Sample n =>
          ‖X (boxSite hg hs v.1) (d,⟨1,by norm_num⟩) n w v.2‖) : FiniteBounds r X := by
  intro g s j hj n w K hK N
  by_cases hc : 0 < g ∧ 0 < s
  · obtain ⟨M,hM⟩ := h hc.1 hc.2 hj n w
    let d := 2 * (N+M)
    have he : Even d := even_two_mul _
    obtain ⟨C,hC⟩ := (isCompact_univ.prod hK).exists_bound_of_continuousOn
      (hM d (by unfold d; omega) he).continuousOn
    refine ⟨d,by unfold d; omega,he,⟨1,by norm_num⟩,C,fun a hg hs ha z hz => ?_⟩
    subst g s
    obtain ⟨θ,hθ⟩ := ha.represents
    have hle := hC (θ,z) ⟨Set.mem_univ _,hz⟩
    simp only [Real.norm_eq_abs,abs_norm] at hle
    rw [show boxSite hc.1 hc.2 θ = a from hθ] at hle
    exact hle
  refine ⟨N+N,by omega,⟨N,rfl⟩,⟨1,by norm_num⟩,0,fun a hg hs => ?_⟩
  exact (hc ⟨hg ▸ a.hg,hs ▸ a.hs⟩).elim

/-- Only the step and wall costs for scalar *finite* bottoms. -/
def BottomTests (V : Visits p) : Prop :=
  ∀ g s j, 1 ≤ j → ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j →
    ∃ b : ℕ → ℝ, BlockBounds V.schedule (fun d (_ : Unit) => b d)
      (fun m _ => (V.walled a m).bottom) Set.univ N

namespace FiniteData
variable (I : FiniteData p)

theorem wallEq (a : Site) {d : ℕ} (he : Even d) (t : Wall) :
    I.regulator.law a (some (d,t)) = I.visits.walled a (d,t) := by
  rw [Visits.walled,dite_eq_left he]
  exact siteLaw_even p I.visits.ref I.infinite a d he t

theorem bottomsOnBox (h : BottomTests I.visits) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ a : Site, a.g = g → a.s = s → InBox a j → ∀ d ≥ N, Even d → ∀ t,
      dist (I.regulator.law a (some (d,t))).bottom (I.regulator.law a none).bottom < ε := by
  obtain ⟨N,hN⟩ := h g s j hj
  obtain ⟨D,hD⟩ := blockThreshold I.visits.schedule N hε
  refine ⟨D,fun a hg hs ha d hd he t => ?_⟩
  let _ := degreeNonempty a p.series
  obtain ⟨b,hb⟩ := hN a hg hs ha
  have hl : Tendsto (fun m => (I.visits.walled a m).bottom) (degreeTail a p.series)
      (𝓝 (I.regulator.law a none).bottom) :=
    (I.degree.bottoms a).congr' (degreeEventually.mpr
      ⟨0,fun _ _ hu _ w => congrArg ScalarModel.Oscillator.bottom (I.wallEq a hu w)⟩)
  have hlim := tendsto_nhds_unique hl ((hb.uniform a).tendsto_at (Set.mem_univ ()))
  obtain ⟨_,hi,h₁,h₂,h₃⟩ := hD d hd
  rw [I.wallEq a he,hlim,dist_comm]
  exact (hb.error hi h₁ h₂ he t (Set.mem_univ ())).trans_lt h₃

end FiniteData
end QG.Cutoffs
