import QG.Scalar.Scattering.SoftLimits.Packets.SoftMomentEscape
import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceSigned

/-! The unmarked soft theorem with both ends free to pass independently
through the formation scale. The two signed readings use the same shift. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialRegistration

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B r R : ℝ}
  {U V : Set (Shell 2)} {F : Set (Sector 2)} {a t s : ℕ → ℝ}

theorem softSlice_all (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (hcore : FullCollisionCoreBounds p A)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (hs : Tendsto (fun n => a n * s n) atTop (times out)) :
    let σ := if out then Complex.I else -Complex.I
    SoftSliceSigned L hp F V r R a t s (σ/2) := by
  intro σ ε hε
  by_contra hbad
  obtain ⟨b,hb,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  have hm := hb.tendsto_atTop
  have he : Tendsto (fun n => a (b n) ^ 6 * t (b n)) atTop (cocompact ℝ) := by
    intro W hW
    obtain ⟨K,hK,hKW⟩ := mem_cocompact.mp hW
    have havoid : ∀ᶠ n in atTop, a (b n) ^ 6 * t (b n) ∉ K := by
      by_contra hg
      obtain ⟨q,hq,hsmall⟩ := extraction_of_frequently_atTop (not_eventually.mp hg)
      have hq' := hm.comp hq.tendsto_atTop
      have hz : SoftSliceSigned L hp F V r R (a ∘ b ∘ q) (t ∘ b ∘ q) (s ∘ b ∘ q) (σ/2) :=
        softSlice_bounded L hp hcore hc h hF hr R (ha.comp hq') out (hs.comp hq') hK
          (Eventually.of_forall fun n => not_not.mp (hsmall n))
      obtain ⟨n,hn⟩ := (hz ε hε).exists
      exact hfail (q n) hn
    exact havoid.mono fun _ hn => hKW hn
  have hz : SoftSliceSigned L hp F V r R (a ∘ b) (t ∘ b) (s ∘ b) (σ/2) := by
    refine softSlice_signed L hp hcore hc h hF hr R (ha.comp hm) out (hs.comp hm) ?_
    intro q hq u hu
    exact softSlice_escape p A d ϑ hc h hF hu ((ha.comp hm).comp hq.tendsto_atTop)
      (he.comp hq.tendsto_atTop) _ _
  obtain ⟨n,hn⟩ := (hz ε hε).exists
  exact hfail n hn

/-- Both hard and formed soft readings on the full ordered output balls,
at every pair of fast physical dates on one calibrated lower product. -/
theorem RadialRegistration.Calibrated.soft_formed
    {f : Factors x} {W : RadialDelay.Windows} {start τ : ℝ} {w : Field x} {z : Residues p f w}
    (D : SmoothMixedCollision c A τ) (h : Calibrated p (adjusted A D.adjustment) f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (P : RadialProduct.Data p (adjusted A D.adjustment) f) (hp : LowerClockPrescription P.low)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (m : Ends z) (hUV : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (hR : r < R)
    {t : ℕ → Dates} (ht : fastDates a t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F,
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        hardError m none none u y (a n) (some (t n)) < ε * a n ^ 2) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        ‖transition m none none (rescalePacket (a n) u) (softPacket (a n) v) (some (t n)) /
          ((a n ^ 3 : ℝ) : ℂ) - softRead v (formed c (a n) (some (t n)) u)‖ < ε := by
  obtain ⟨hi,ho⟩ := fastDates_both ht
  exact h.soft_of_signed D he P hp hgain m hUV hF hr hR ht
    (softSlice_all P.low hp h.core D.solution.chargePrice hUV hF hr R ht.1 false hi)
    (softSlice_all P.low hp h.core D.solution.chargePrice hUV hF hr R ht.1 true ho) hε

end QG.Scalar.Scattering
