import QG.Scalar.Scattering.Radial.SoftRadialFrom
import QG.Scalar.Scattering.Radial.SoftRadialEnclosure

/-! The actual active pairing on the anisotropic output has finite
angular support in both orders. The support is uniform in the dates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding block transform
open Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {r R : ℝ}

private theorem softRadial_widths (d : Canonical.ActiveBands.Data) {w : ℝ} (hw : 0 < w) :
    ∃ N : ℕ, ∀ j ≥ N, width d (j+1) ≤ w := by
  obtain ⟨_,L,_,_,hL⟩ := d.widths
  have h : Tendsto dyad atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h' : Tendsto (fun k => L * dyad k) atTop (𝓝 0) := by
    simpa only [mul_zero] using h.const_mul L
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    ((h.eventually_le_const hw).and (h'.eventually_le_const hw))
  refine ⟨2*b,fun j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := hb (j/2) (by omega)
  rw [width]
  split
  · exact (hL _).2.1.trans h₂
  exact h₁

/-- Even allowing a step on *each* side, the ordinary term and the
two angular tails vanish on the conserving shell. -/
theorem softRadial_tail (p : Packets x) (A : CollisionData) (d : Canonical.ActiveBands.Data)
    (h : Hard U V) (hr : 0 < r) (R : ℝ) :
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ N : ℕ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ n, n = 0 ∨ N ≤ n →
      ∀ {u : Sector 2} {v : Sector 3}, (∀ k ∉ U, ∀ i, u k i = 0) →
      (∀ k ∉ Q, ∀ j, v k j = 0) →
      ∀ {u' : Sector 2} {v' : Sector 3},
        SoftRadialFrom (width d n) (rescalePacket a u) u' →
        SoftRadialFrom (width d n) (softPacket a v) v' →
        contraction (block d A c n 2 3) u' v' =ᵐ[p.measure 2 3] fun _ => 0 := by
  intro Q
  obtain ⟨w,hw,_,P,W,hPW,hP,hW⟩ := softRadial_hard h hr R
  obtain ⟨e,he,_,hV,_⟩ := h.2.2
  have hf (k) (hk : k ∈ V) : total k ∈ futureCone :=
    ordinary_total_future_of_mass_pos k (he.trans_le (hV k hk).2)
  obtain ⟨Y,hY,hYf,b,hb,B,_,hencl⟩ := softRadial_enclosure h.2.1 hf hr R
  obtain ⟨m,hm⟩ := softBandTail A c d hPW hb B
  obtain ⟨l,hl⟩ := softRadial_widths d hw
  refine ⟨max (2*m) l + 1,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hencl,hm,softBandWindows A c hY hYf hb B]
    with a ha hbox htail hord n hn u v hu hv u' v' hu' hv'
  filter_upwards [(p.coarea 2 3 le_rfl (by decide)).1] with z hz
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hi : u' z.1 i = 0
  · rw [hi,mul_zero]
  by_cases hj : v' z.2 j = 0
  · rw [hj,map_zero,zero_mul,zero_mul]
  obtain ⟨x,hx,s,hs,hs'⟩ := hu'.pair ha.1 hu hz.1 hi
  obtain ⟨k,hk,t,ht,ht'⟩ := hv'.triple ha.1 hv hz.2.1 hj
  obtain ⟨hy,hmark⟩ := hbox t (ht.trans (width_bounds d n).2) k hk.1 hk.2
  let y := softRadialImage a t k
  have heq : total z.1 = total ![a • y 0,a • y 1,a^6 • y 2] := hz.2.2.trans (congrArg total ht')
  have hzero : block d A c n 2 3 z.1 z.2 = 0 := by
    rw [ht']
    cases n with
    | zero =>
      change ordinaryBlock A c z.1 ![a • y 0,a • y 1,a^6 • y 2] = 0
      exact (hord y hy hmark z.1 heq).1
    | succ n =>
      have hw' := hl n (by omega)
      have hq := hW a ⟨ha.1.le,ha.2⟩ t (ht.trans hw') k hk.1 hk.2
      rw [hs'] at heq ⊢
      have ht' := htail _ (hP s (hs.trans hw') x hx) y hq hmark heq (n/2) (by omega)
      rw [block]
      split
      · exact ht' true
      exact ht' false
  rw [hzero]
  simp

end QG.Scalar.Scattering
