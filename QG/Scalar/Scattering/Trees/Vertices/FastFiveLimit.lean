import QG.Scalar.Scattering.Trees.Vertices.FastFiveActive
import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
import QG.Scalar.Scattering.Radial.FastRadialUniform

/-! The signed angular series on the hard five-leg packets at arbitrary
fast laboratory dates. No quantitative growth assumption on the scaled
dates enters the radial approximation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms

variable {c : Constants} {x : Realized c} (p : Packets x)

theorem fastDates_both {a : ℕ → ℝ} {t : ℕ → Dates} (ht : fastDates a t) :
    Tendsto (fun n => a n * (t n).incoming) atTop atBot ∧
    Tendsto (fun n => a n * (t n).outgoing) atTop atTop := by
  have ha : ∀ᶠ n in atTop, 0 < a n := ht.1.eventually self_mem_nhdsWithin
  constructor
  · refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp ht.2)
    filter_upwards [ha] with n hn
    change a n * (t n).incoming ≤ -(a n * (t n).length)
    rw [le_neg, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hn.le
  · refine tendsto_atTop_mono' _ ?_ ht.2
    filter_upwards [ha] with n hn
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hn.le

/-- The series in the lower clock has exactly one surviving band.
Its value differs from the signed half-tree by o(a³) uniformly. -/
theorem fastFive_active_limit (A : CollisionData) (ϑ : Cutoff)
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    (h : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hs : ∀ u ∈ F, Canonical.ScalarPair u) (hg : ∀ v ∈ G, Canonical.TensorTriple v)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (out : Bool) (ht : Tendsto (fun n => a n * t n) atTop (times out))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v ∈ G,
      let U := labTimedSector (t n/c.hbar) (rescalePacket (a n) (symmetrize u))
      let V := labTimedSector (t n/c.hbar) (rescalePacket (a n) (symmetrize v))
      let X := active p ϑ (some 1) (ordinaryBlock A c) U V
      Ordered (cartesian c U) ∧ Ordered (cartesian c V) ∧
      (∀ d, HasSum (fun j => active p ϑ (some (width d j)) (block d A c j 2 3) U V) X) ∧
      ‖X + ((if out then Complex.I else -Complex.I)/2) *
        ((a n ^ 3 : ℝ) • bracketTree p u v)‖ < ε * a n ^ 3 := by
  let s (n : ℕ) := t n / c.hbar
  have hs' : Tendsto (fun n => a n * s n) atTop (times out) := by
    simp only [s, ← mul_div_assoc]
    cases out
    · exact (show Tendsto _ _ atBot from ht).atBot_div_const c.quantum
    · exact (show Tendsto _ _ atTop from ht).atTop_div_const c.quantum
  obtain ⟨δ,D,hδ,hd,hD,hpacket⟩ := fastFive_smooth_support h hF hG hs hg
  obtain ⟨m₀,hm,hband⟩ := fastFive_active_bands p A hδ
  have hsmall : ∀ᶠ n in atTop, a n*D ≤ m₀ := by
    have hlim : Tendsto (fun n => a n * D) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_nhds_of_tendsto_nhdsWithin ha).mul_const D
    exact hlim.eventually (ge_mem_nhds hm)
  obtain ⟨r,hr,hP,hQ,_⟩ := h.2.2
  have hp := fun k hk => (hP k hk).1
  have hq := fun k hk => (hQ k hk).1
  obtain ⟨L,hL,hU⟩ := fastTimed_uniform_norm p h.1 hr hp hF
  obtain ⟨R,hR,hV⟩ := fastTimed_uniform_norm p h.2.1 hr hq hG
  obtain ⟨K,hK,hprice⟩ := exists_fastFive_active_price p hδ hd hD hL hR
  let η := ε / 2 / K
  have hη : 0 < η := by unfold η; positivity
  have ha' : ∀ᶠ n in atTop, 0 < a n := ha.eventually self_mem_nhdsWithin
  have hw : WidthValid (some 1) := ⟨one_pos, le_rfl⟩
  have h₁ := timedActiveRadialResidual_uniform p ϑ hw le_rfl h.1 hr hp hF a s ha' out hs' η hη
  have h₂ := timedActiveRadialResidual_uniform p ϑ hw (by decide) h.2.1 hr hq hG a s ha' out hs' η hη
  filter_upwards [ha', hsmall, h₁, h₂, ha.eventually (fastFive_prescribed p A h)]
    with n han hm₀ hleft hright htree u hu v hv
  obtain ⟨hu₀,hu₁⟩ := (hpacket (a n) han).1 u hu
  obtain ⟨hv₀,hv₁⟩ := (hpacket (a n) han).2 v hv
  obtain ⟨hu₂,hu₃⟩ := hU (a n) han u hu
  obtain ⟨hv₂,hv₃⟩ := hV (a n) han v hv
  obtain ⟨he,hb⟩ := hband hu₀ hv₀ (FastMassBound.mono hu₁ hm₀) (FastMassBound.mono hv₁ hm₀)
  have he' := he.symm.trans (htree u v (hF.1 u hu).1 (hG.1 v hv).1)
  let z := if out then Complex.I else -Complex.I
  have hz : conj z = -z := by cases out <;> simp [z]
  have hu₄ := hu₃ (s n)
  have hv₄ := hv₃ (s n)
  have hbound := hprice A ϑ (a n) (s n) han z hz _ _ hu₀ hv₀ hu₁ hv₁
    hu₂ hv₂ hu₄.1 hv₄.1 hu₄.2 hv₄.2 η hη (hleft u hu).le (hright v hv).le
  rw [he'] at hbound
  refine ⟨hu₄.1,hv₄.1,fun d => ?_,hbound.trans_lt ?_⟩
  · exact (hasSum_ite_eq (0 : ℕ) _).congr_fun fun j => hb ϑ d (s n) j
  · have hη' : K * η = ε/2 := mul_div_cancel₀ _ hK.ne'
    rw [hη']
    exact mul_lt_mul_of_pos_right (half_lt_self hε) (pow_pos han _)

end QG.Scalar.Scattering
