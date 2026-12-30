import QG.Scalar.Scattering.Trees.Vertices.FastFiveLimit
import QG.Scalar.Scattering.Trees.Vertices.Bracket
import QG.Scalar.Scattering.SoftLimits.Packets.FastBandLift
import QG.Scalar.Scattering.SoftLimits.Packets.FastTrialCut

/-! On the exact low cut the two total anticommutators cancel.
The physical derivative can therefore be read on the active
angular series, including the reverse orientation. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open Canonical.LogMass
open private totalEntry_value_unique from QG.Scalar.Scattering.LowerClock.LowerClockSpliceEntry

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : Cutoff} {d : Canonical.ActiveBands.Data} {B : ℝ}

theorem fastSplice_cut {T : Op x.H} {N : ℕ} {U V : x.H.E} {z : ℂ}
    (hU : Canonical.LowerClock.cut x B N U = U) (hV : Canonical.LowerClock.cut x B N V = V)
    (h : Canonical.LowerClock.splice p A ϑ d B T N U V z) :
    (∀ j, Canonical.LowerClock.bandDomain p A ϑ d j N U V) ∧
      HasSum (fun j => Canonical.LowerClock.band p A ϑ d j N U V) z := by
  simp only [Canonical.LowerClock.splice,hU,hV] at h
  obtain ⟨a,b,y,ha,hb,hd,hs,he⟩ := h
  rw [totalEntry_value_unique ha hb] at he
  rwa [show z = y by rw [he]; ring, and_iff_right hd]

/-- The derivative on a two-particle preparation reads the single
active form against a pure occupation at count s. -/
theorem fastSplice_derivative (D : Canonical.LowerClock.Data p A ϑ d B)
    {s : ℕ} (hs : 2 ≤ s) (U V : x.H.E) {u : Sector 2} {v : Sector s}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hU : x.F.wave 2 U =ᵐ[volume] cartesian c u)
    (hV : x.F.wave s V =ᵐ[volume] cartesian c v)
    (hU₀ : ∀ m, 2 ≠ m → x.F.wave m U =ᵐ[volume] 0)
    (hV₀ : ∀ m, s ≠ m → x.F.wave m V =ᵐ[volume] 0)
    (hUc : finiteCount x s U ∧ Canonical.LowerClock.cut x B s U = U)
    (hVc : finiteCount x s V ∧ Canonical.LowerClock.cut x B s V = V)
    {y : ℂ} (hy : HasSum (fun j => Canonical.RadialForms.active p ϑ
      (some (Canonical.ActiveBands.width d j)) (Canonical.ActiveBands.block d A c j 2 s) u v) y) :
    ∃ g f, HasDerivAt (fun r => D.insert.run r U) g 0 ∧
      HasDerivAt (fun r => D.insert.run r V) f 0 ∧ ⟪V,g⟫_ℂ = y ∧ ⟪U,f⟫_ℂ = -conj y := by
  have heU := Canonical.LowerClock.cut_boundedEnergy x B s U
  have heV := Canonical.LowerClock.cut_boundedEnergy x B s V
  rw [hUc.2] at heU
  rw [hVc.2] at heV
  obtain ⟨g,hg⟩ := D.insert.core U ⟨s,B,heU,hUc.1⟩
  obtain ⟨f,hf⟩ := D.insert.core V ⟨s,B,heV,hVc.1⟩
  obtain ⟨hUV,hg'⟩ := fastSplice_cut hUc.2 hVc.2
    (D.lifted s B U V g heU heV hUc.1 hVc.1 hg)
  obtain ⟨hVU,hf'⟩ := fastSplice_cut hVc.2 hUc.2
    (D.lifted s B V U f heV heU hVc.1 hUc.1 hf)
  have H : HasSum (fun j => Canonical.LowerClock.band p A ϑ d j s U V) y :=
    hy.congr_fun fun j => fastBand_wave_eq p A ϑ d j hs le_rfl U V hu hv hU hV hU₀ hV₀
      (hUV j) (hVU j)
  exact ⟨g,f,hg,hf,hg'.unique H,hf'.unique (H.star.neg.congr_fun
    fun j => lowerClock_band_skew p A ϑ d j s U V)⟩

/-- The signed half-tree on the derivative of the implemented insertion
flow, uniformly on the smooth compact families at every fast date.
Both entries are at the same physical time. -/
theorem fastFive_insert_limit (D : Canonical.LowerClock.Data p A ϑ d B)
    {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)} {G : Set (Sector 3)}
    (h : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    (hs : ∀ u ∈ F, Canonical.ScalarPair u) (hg : ∀ v ∈ G, Canonical.TensorTriple v)
    {a t : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (out : Bool) (ht : Tendsto (fun n => a n * t n) atTop (times out))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v ∈ G,
      let U := x.F.free (t n) (p.trial (a n) u)
      let V := x.F.free (t n) (p.trial (a n) v)
      let z := (if out then Complex.I else -Complex.I)/2
      ∃ g f, HasDerivAt (fun r => D.insert.run r U) g 0 ∧
        HasDerivAt (fun r => D.insert.run r V) f 0 ∧
        ‖⟪V,g⟫_ℂ + z * ((a n ^ 3 : ℝ) • bracketTree p u v)‖ < ε * a n ^ 3 ∧
        ‖⟪U,f⟫_ℂ + z * ((a n ^ 3 : ℝ) • bracketTree p v u)‖ < ε * a n ^ 3 := by
  obtain ⟨δ,hδ,hP,hQ,_⟩ := h.2.2
  have hB := D.shifts.small.1
  have hleft := fastTrial_free_cut p le_rfl h.1 hδ (fun k hk => (hP k hk).1) hB
  have hright := fastTrial_free_cut p (by decide) h.2.1 hδ (fun k hk => (hQ k hk).1) hB
  have hlim := fastFive_active_limit p A ϑ h hF hG hs hg ha out ht ε hε
  filter_upwards [ha.eventually hleft, ha.eventually hright, hlim]
    with n h₁ h₂ hn u hu v hv
  obtain ⟨hU,hU₀,hUc⟩ := h₁ u (hF.1 u hu).1 (hF.1 u hu).2.1 (t n)
  obtain ⟨hV,hV₀,hVc⟩ := h₂ v (hG.1 v hv).1 (hG.1 v hv).2.1 (t n)
  obtain ⟨ho,hp,hsum,hbound⟩ := hn u hu v hv
  obtain ⟨g,f,hg',hf,hg₁,hf₁⟩ := fastSplice_derivative D (by decide) _ _ ho hp hU hV
    hU₀ hV₀ (hUc 3 (by decide)) (hVc 3 le_rfl) (hsum d)
  refine ⟨g,f,hg',hf,by rw [hg₁]; exact hbound,?_⟩
  rw [hf₁, bracketTree_adjoint p le_rfl (by decide)]
  let z := (if out then Complex.I else -Complex.I)/2
  have hz : conj z = -z := by cases out <;> simp [z, map_ofNat, neg_div]
  have hrev (w b : ℂ) (r : ℝ) :
      ‖-conj w + z * (r • conj b)‖ = ‖w + z * (r • b)‖ := by
    rw [← RCLike.norm_conj (w + z * (r • b)), ← norm_neg (conj (w + z * (r • b)))]
    simp only [Complex.real_smul, map_add, map_mul, hz, Complex.conj_ofReal, neg_add,
      neg_mul, neg_neg]
  exact (hrev _ _ _).trans_lt hbound

end QG.Scalar.Scattering
