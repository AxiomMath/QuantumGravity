import QG.Scalar.Scattering.SoftLimits.Packets.SoftSliceCompare
import QG.Scalar.Scattering.Shifts.SoftShiftReduction

/-! Both signed limits on the ordered soft ball. The shift date t and the
insertion date s are independent. Only t enters the angular multiplier. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical RadialRegistration
open private fastDirect_norm_div_sub from QG.Scalar.Scattering.Radial.FastDirectError

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
  {ϑ : LogMass.Cutoff} {d : ActiveBands.Data} {B r R : ℝ}
  {U V : Set (Shell 2)} {F : Set (Sector 2)} {a t s : ℕ → ℝ} {μ : ℂ}

def SoftSliceSigned (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (F : Set (Sector 2)) (V : Set (Shell 2)) (r R : ℝ) (a t s : ℕ → ℝ) (μ : ℂ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ u ∈ F, ∀ v,
    supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
    normSector (cartesian c v) ≤ 1 →
    ‖softSliceDerivative L hp (a n) (t n) (s n) u v +
      μ * softRead v (softIncidentShift c (a n) (t n) u)‖ < ε

theorem softSlice_signed (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (hcore : FullCollisionCoreBounds p A)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (hs : Tendsto (fun n => a n * s n) atTop (times out))
    (hlim : ∀ b : ℕ → ℕ, StrictMono b → ∀ u : ℕ → Sector 2, (∀ n, u n ∈ F) →
      SoftSliceLimit p A d ϑ V (a ∘ b) (t ∘ b) (s ∘ b) u μ) :
    SoftSliceSigned L hp F V r R a t s μ := by
  intro ε hε
  by_contra hbad
  obtain ⟨b,hb,hfail⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  simp only [not_forall,exists_prop] at hfail
  choose u hu v hv hv₁ hlarge using hfail
  choose w hw hw₀ hw₁ hread hd using fun n => softSlice_test L hp h hr (hv n) (hv₁ n)
  have ha' := ha.comp hb.tendsto_atTop
  have hz := softSlice_compare L hp hcore hc h hF hu ha' out (hs.comp hb.tendsto_atTop)
    hr hw hw₀ hw₁ (hlim b hb u hu)
  obtain ⟨n,hn,he⟩ := ((ha'.eventually self_mem_nhdsWithin).and
    (hz.norm.eventually_lt_const (by rwa [norm_zero] : ‖(0:ℂ)‖ < ε))).exists
  apply hlarge n
  rw [hd n (a (b n)) hn,hread n]
  exact he

theorem softSlice_bounded (L : LowerClock.Data p A ϑ d B) (hp : LowerClockPrescription L)
    (hcore : FullCollisionCoreBounds p A)
    (hc : ∃ C ≥ (0 : ℝ), ∀ᶠ y in 𝓝[>] (0 : ℝ),
      |A.u y / y - 1| ≤ C * y * (1 + |Real.log y|))
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (hs : Tendsto (fun n => a n * s n) atTop (times out))
    {K : Set ℝ} (hK : IsCompact K) (ht : ∀ᶠ n in atTop, a n ^ 6 * t n ∈ K) :
    let σ := if out then Complex.I else -Complex.I
    SoftSliceSigned L hp F V r R a t s (σ/2) := by
  intro σ ε hε
  by_contra hbad
  obtain ⟨b,hb,hfail⟩ := extraction_of_frequently_atTop ((not_eventually.mp hbad).and_eventually ht)
  obtain ⟨w,_,l,hl,hw⟩ := hK.tendsto_subseq (fun n => (hfail n).2)
  let m := b ∘ l
  have hm : Tendsto m atTop atTop := (hb.comp hl).tendsto_atTop
  have hz : SoftSliceSigned L hp F V r R (a ∘ m) (t ∘ m) (s ∘ m) (σ/2) := by
    refine softSlice_signed L hp hcore hc h hF hr R (ha.comp hm) out (hs.comp hm) ?_
    intro q hq u hu
    exact softSlice_finite p A d ϑ hc h hF hu ((ha.comp hm).comp hq.tendsto_atTop) out
      ((hs.comp hm).comp hq.tendsto_atTop) (w := w) (hw.comp hq.tendsto_atTop)
  obtain ⟨n,hn⟩ := (hz ε hε).exists
  exact (hfail (l n)).1 hn

private theorem softSlice_halves {L : LowerClock.Data p A ϑ d B} {hp : LowerClockPrescription L}
    {t : Dates} {u : Sector 2} {v : Sector 3} {a ε : ℝ} {z : ℂ}
    (hi : ‖softSliceDerivative L hp a t.incoming t.incoming u v + -Complex.I / 2 * z‖ < ε/2)
    (ho : ‖softSliceDerivative L hp a t.incoming t.outgoing u v + Complex.I / 2 * z‖ < ε/2) :
    let J := delayFreeConjugate x (hardShiftGatedRaising L.shifts.small.1 hp.half) t.incoming
    ‖datedInsertion L.insert t (J (p.trial a u)) (p.inject 3 (softPacket a v)) /
      ((a^3 : ℝ) : ℂ) - z‖ < ε := by
  intro J
  let X := softSliceDerivative L hp a t.incoming t.incoming u v
  let Y := softSliceDerivative L hp a t.incoming t.outgoing u v
  dsimp only [datedInsertion]
  rw [div_right_comm,fastDirect_norm_div_sub,sub_div]
  change ‖X - Y - Complex.I * z‖ < ε
  rw [show X - Y - Complex.I * z = (X + -Complex.I/2*z) - (Y + Complex.I/2*z) by ring]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add hi ho).trans_eq (add_halves ε))

/-- The unmarked hard and soft tests of the actual registered ends use
the two insertion comparisons with one and the same incoming wave. -/
theorem RadialRegistration.Calibrated.soft_of_signed
    {f : Factors x} {W : RadialDelay.Windows} {start τ : ℝ} {w : Field x} {z : Residues p f w}
    (D : SmoothMixedCollision c A τ) (h : Calibrated p (adjusted A D.adjustment) f W start)
    (he : x.energyMap = f.particle.symm.trans f.radial)
    (P : RadialProduct.Data p (adjusted A D.adjustment) f) (hp : LowerClockPrescription P.low)
    (hgain : LowerGainOrdinaryRows p (adjusted A D.adjustment))
    (m : Ends z) (hUV : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (hR : r < R)
    {t : ℕ → Dates} (ht : fastDates a t)
    (hi : SoftSliceSigned P.low hp F V r R a (fun n => (t n).incoming)
      (fun n => (t n).incoming) (-Complex.I/2))
    (ho : SoftSliceSigned P.low hp F V r R a (fun n => (t n).incoming)
      (fun n => (t n).outgoing) (Complex.I/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u ∈ F,
      (∀ y, supported V y → normSector (cartesian c y) ≤ 1 →
        hardError m none none u y (a n) (some (t n)) < ε * a n ^ 2) ∧
      ∀ v, supported {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R} v →
        normSector (cartesian c v) ≤ 1 →
        ‖transition m none none (rescalePacket (a n) u) (softPacket (a n) v) (some (t n)) /
          ((a n ^ 3 : ℝ) : ℂ) - softRead v (formed c (a n) (some (t n)) u)‖ < ε := by
  have h₄ := half_pos (half_pos hε)
  filter_upwards [h.soft_incident_reduction D he P hp hgain m hUV hF hr hR ht (half_pos hε),
    hi _ h₄,ho _ h₄] with n hred hin hout u hu
  obtain ⟨hh,hsoft⟩ := hred u hu
  refine ⟨fun y hy hy₁ => (hh y hy hy₁).trans_le
    (mul_le_mul_of_nonneg_right (half_le_self hε.le) (sq_nonneg _)),?_⟩
  intro v hv hv₁
  have hpair := softSlice_halves (t := t n) (hin u hu v hv hv₁) (hout u hu v hv hv₁)
  exact (norm_le_norm_sub_add _ _).trans_lt
    ((add_lt_add (hsoft v hv hv₁) hpair).trans_eq (add_halves ε))

end QG.Scalar.Scattering
