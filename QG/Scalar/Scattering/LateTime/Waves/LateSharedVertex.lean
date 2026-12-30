import QG.Scalar.Scattering.LateTime.Waves.LateSharedEntry
import QG.Scalar.Scattering.LateTime.Waves.LateActiveDisjoint
import QG.Scalar.Scattering.LateTime.Waves.LateSliceIntegral

/-! With a shared spectator the full active series is small at late
dates. The proof keeps the PV at each width. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale

variable {c : Constants} {x : Realized c} {m l r s n : ℕ} {B : ℝ}

private theorem late_shared_bound (p : Packets x) (ϑ : Cutoff) (hB : 0 < B)
    (hn : 0 < n) {P : Set (Shell (2+m+n))} {Q : Set (Shell (2+l+n))}
    {F : Set (Sector (2+m+n))} {G : Set (Sector (2+l+n))}
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| → ∀ w, WidthValid (some w) →
      ∀ {K : KernelRS (2+m) (2+l)} (H : LateLift p K B 0),
        ‖RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n
          (x.F.free t (p.trial a u)) (x.F.free t (p.trial a v))‖ ≤
          H.price * (C / (a^8 * N)) := by
  have hr : 2 ≤ 2+m := by omega
  have hs : 2 ≤ 2+l := by omega
  obtain ⟨μ,hμ,hloc⟩ := late_shared_entry p ϑ hr hs hn hard
  obtain ⟨hP,_,δ,hδ,hp,hq,_⟩ := hard_permutedShellSet hard
  let S := (fun q : Shell (2+m+n) => fun i => q (Fin.natAdd (2+m) i)) '' permutedShellSet P
  have hS : IsCompact S := hP.image (continuous_pi fun i => continuous_apply (Fin.natAdd (2+m) i))
  have hleg : ∀ z ∈ S, ∀ i, z i ≠ 0 := by
    rintro _ ⟨q,hq',rfl⟩ i
    exact norm_pos_iff.mp (hδ.trans_le ((hp q hq').1 (Fin.natAdd (2+m) i)))
  obtain ⟨M,hM,hint⟩ := late_slice_integral p ϑ hr hs hS hleg
  obtain ⟨P',F',hP',hp',hF',hU⟩ :=
    late_slice_profile (r := 2+m) (n := n) hard.1 hδ (fun k hk => (hp k hk).1) hF hμ
  obtain ⟨Q',G',hQ',hq',hG',hV⟩ :=
    late_slice_profile (r := 2+l) (n := n) hard.2.1 hδ (fun k hk => (hq k hk).1) hG hμ
  have hmin := lt_min hδ (half_pos hμ)
  obtain ⟨C,hC,h⟩ := late_active_disjoint p ϑ hB hP' hQ' hmin hmin hp' hq' hF' hG'
  refine ⟨M*C,mul_nonneg hM hC,?_⟩
  filter_upwards [eventually_mem_nhdsWithin,h] with a ha he
  intro u hu v hv t N hN ht w hw K H
  have ha' : 0 < a := ha
  have hslice := hint ha' hw t K (hF.1 u hu).2.1 (hG.1 v hv).2.1 (H.price * (C / (a^8*N)))
  refine le_trans (hslice ?_) (le_of_eq (by ring))
  intro j
  filter_upwards [hU u hu,hV v hv] with z hu' hv'
  obtain ⟨ho,f,hf,huf⟩ := hu' j
  obtain ⟨ho',g,hg,hvg⟩ := hv' j
  refine ⟨ordered_cartesian_labTimed c _ (ordered_rescale c a ha' _ ho),
    ordered_cartesian_labTimed c _ (ordered_rescale c a ha' _ ho'),?_⟩
  by_cases hmem : z ∈ S
  · rw [indicator_of_mem hmem,hloc huf hvg ha' hw t K]
    exact he f hf g hg (late_shared_disjoint hr hs hn hard huf hvg) t N hN ht w hw H
  · rw [indicator_of_notMem hmem,late_shared_empty p ϑ hw hr hs K huf hmem,norm_zero]

/-- The entire n-spectator term, at each positive spectator count,
is bounded with the same dilation and time powers as the full vertex. -/
theorem late_shared_vertex (p : Packets x) (A : CollisionData) (d : ActiveBands.Data)
    (ϑ : Cutoff) (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hr : 2 ≤ r) (hs : 2 ≤ s) (hn : 0 < n)
    {P : Set (Shell (r+n))} {Q : Set (Shell (s+n))}
    {F : Set (Sector (r+n))} {G : Set (Sector (s+n))}
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ u ∈ F, ∀ v ∈ G,
      ∀ (t N : ℝ), 1 ≤ N → N^3 ≤ |t/c.hbar| →
      ∃ y, HasSum (fun j => RadialForms.lifted x
        (RadialForms.active p ϑ (some (ActiveBands.width d j)) (ActiveBands.block d A c j r s))
        n (x.F.free t (p.trial a u)) (x.F.free t (p.trial a v))) y ∧
        ‖y‖ ≤ C / (a^8 * N) := by
  obtain ⟨m,rfl⟩ : ∃ m, r = 2+m := ⟨r-2,by omega⟩
  obtain ⟨l,rfl⟩ : ∃ l, s = 2+l := ⟨s-2,by omega⟩
  obtain ⟨B,hB,h⟩ := late_lifts p A d hA hS hrows
  obtain ⟨H,hH⟩ := h B ⟨hB,le_rfl⟩ m l 0
  obtain ⟨C,hC,he⟩ := late_shared_bound p ϑ hB hn hard hF hG
  let R := ∑' j, (H j).price
  have hR : 0 ≤ R := tsum_nonneg fun j => (H j).nonneg
  refine ⟨R*C,mul_nonneg hR hC,?_⟩
  filter_upwards [he] with a ha
  intro u hu v hv t N hN ht
  have hb (j : ℕ) := ha u hu v hv t N hN ht _ (ActiveBands.width_bounds d j) (H j)
  have hs' := hH.mul_right (C / (a^8*N))
  have hnorm := hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  refine ⟨_,hnorm.of_norm.hasSum,(norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  exact (hnorm.tsum_le_tsum hb hs').trans_eq
    ((hH.hasSum.mul_right _).tsum_eq.trans (mul_div_assoc _ _ _).symm)

end QG.Scalar.Scattering
