import QG.Scalar.Scattering.Radial.SoftRadialReading
import QG.Scalar.Scattering.Radial.SoftRadialIncident
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFixedCompact

/-! Both principal values on each fixed marked angular band,
uniformly on the entire ordered output ball at either signed date. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms
open private measurable_lowerClock_weightedMark from QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable

variable {c : Constants} {x : Realized c} {U V : Set (Shell 2)} {F : Set (Sector 2)}
  {r w : ℝ} {a t : ℕ → ℝ}

set_option maxHeartbeats 700000 in
private theorem softRadial_outgoing (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2)
    (d : Canonical.ActiveBands.Data) (o : Bool) (n : ℕ) (ϑ : Cutoff) (hw : WidthValid (some w))
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun m => a m * t m) atTop (times out)) {ε : ℝ} (hε : 0 < ε) :
    let K := weightedMark A c o (d.angular n)
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    let σ := if out then Complex.I else -Complex.I
    ∀ᶠ m in atTop, ∀ u ∈ F, ∀ v : Sector 3, (∀ k ∉ Q, ∀ j, v k j = 0) →
      Ordered (cartesian c v) → normSector (cartesian c v) ≤ 1 →
      let T := labTimedSector (t m) (rescalePacket (a m) (symmetrize u))
      let E := timedActiveRadialResidual ϑ (some w) (t m) σ (softPacket (a m) v)
      readable p K T E → ‖entry p K T E‖ < ε * a m ^ 3 := by
  intro K Q σ
  obtain ⟨e,he,_,hV,_⟩ := h.2.2
  obtain ⟨W,hW,hf,b,hb,B,hB,hencl⟩ := softRadial_enclosure h.2.1
    (fun k hk => ordinary_total_future_of_mass_pos k (he.trans_le (hV k hk).2)) hr R
  let S := {k : Shell 3 | firstTwo k ∈ W ∧ ‖k 2‖ ∈ Icc b B}
  obtain ⟨C,hC,_,hblock⟩ := softFixedBand_bound A c hA d o n (softInput_enclosure h).1 hW hf hb hB
  obtain ⟨_,_,hU⟩ := softAngularInput_smooth h.1 hF
  have hpos : ∀ᶠ m in atTop, 0 < a m := ha.eventually self_mem_nhdsWithin
  by_contra hbad
  obtain ⟨q,hq,hfail⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hbad).and_eventually hpos)
  have hbad' := fun m => (hfail m).1
  simp only [not_forall,exists_prop] at hbad'
  choose u hu v hv ho hn hi hno using hbad'
  have hq' := hq.tendsto_atTop
  obtain ⟨s,g,hs,hg,hmem,hlim⟩ := softFixed_compact A c hA d o n h.1 hW hf hF hb hB
    (ha.comp hq') hu
  let l := q ∘ s
  have hl : Tendsto l atTop atTop := hq'.comp hs.tendsto_atTop
  have h₀ (m) : 0 < a (l m) := (hfail (s m)).2
  let Y m := softZoom (a (l m)) (v (s m))
  have hY (m) : Ordered (cartesian c (Y m)) := softZoom_ordered c (h₀ m) (ho (s m))
  have hL (m) : normSector (cartesian c (Y m)) ≤ Real.sqrt 3 := by
    unfold Y
    rw [softZoom_norm c (h₀ m)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (hn (s m))
  have ha' : Tendsto (a ∘ l) atTop (𝓝[>] 0) := ha.comp hl
  have hdual := softRadial_dual ϑ hw h₀ (tendsto_nhds_of_tendsto_nhdsWithin ha') out
    (ht.comp hl) hY hL hmem hg hlim
  have htest := (hdual.div_const (3:ℂ)).norm
  rw [zero_div,norm_zero] at htest
  obtain ⟨m,hsmall,hstep,hprice⟩ :=
    ((htest.eventually_lt_const hε).and (ha'.eventually (hencl.and hblock))).exists
  have hsteps : ∀ z, |z| ≤ 1 → ∀ k ∈ Q, softRadialImage (a (l m)) z k ∈ S :=
    fun z hz k hk => hstep z hz k hk.1 hk.2
  have heq := softRadial_reading p ϑ hw (h₀ m) (S := S) (fun k hk => hf _ hk.1)
    hsteps (measurable_lowerClock_weightedMark d A c o n) hC hprice (hU _ (hu (s m)))
    (hv (s m)) (ho (s m)) (t (l m)) σ (hi (s m))
  have hdiv : ‖entry p K (labTimedSector (t (l m)) (rescalePacket (a (l m)) (symmetrize (u (s m)))))
      (timedActiveRadialResidual ϑ (some w) (t (l m)) σ (softPacket (a (l m)) (v (s m)))) /
      ((a (l m)^3 : ℝ) : ℂ)‖ < ε := by
    rw [heq]
    exact hsmall
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (pow_pos (h₀ m) 3).le,
    div_lt_iff₀ (pow_pos (h₀ m) 3)] at hdiv
  exact hno (s m) hdiv

/-- At either signed infinity, the two orders of the active form give
the signed stationary half-entry on the original unsymmetrized test. -/
theorem softRadial_band (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2)
    (d : Canonical.ActiveBands.Data) (o : Bool) (n : ℕ) (ϑ : Cutoff) (hw : WidthValid (some w))
    (h : Hard U V) (hF : SmoothPackets c F U) (hr : 0 < r) (R : ℝ)
    (ha : Tendsto a atTop (𝓝[>] 0)) (out : Bool)
    (ht : Tendsto (fun m => a m * t m) atTop (times out)) {ε : ℝ} (hε : 0 < ε) :
    let K := weightedMark A c o (d.angular n)
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    let σ := if out then Complex.I else -Complex.I
    ∀ᶠ m in atTop, ∀ u ∈ F, ∀ v : Sector 3, (∀ k ∉ Q, ∀ j, v k j = 0) →
      Ordered (cartesian c v) → normSector (cartesian c v) ≤ 1 →
      let X := rescalePacket (a m) (symmetrize u)
      let Y := softPacket (a m) v
      readable p K X Y ∧
        ‖active p ϑ (some w) K (labTimedSector (t m) X) (labTimedSector (t m) (symmetrize Y)) +
          σ/2 * entry p K X Y‖ < ε * a m ^ 3 := by
  intro K Q σ
  filter_upwards [softRadial_incident p A hA d o n ϑ hw h hF hr R ha out ht (half_pos hε),
    softRadial_outgoing p A hA d o n ϑ hw h hF hr R ha out ht hε]
    with m hin hout u hu v hv ho hn X Y
  obtain ⟨h₁,h₂,h₃⟩ := hin u hu v hv ho hn
  have h₄ := hout u hu v hv ho hn h₂
  refine ⟨h₁,?_⟩
  let T := labTimedSector (t m) X
  let E := timedActiveRadialResidual ϑ (some w) (t m) σ Y
  refine (norm_le_norm_sub_add _ (entry p K T E / 4)).trans_lt ?_
  rw [norm_div]
  norm_num
  change ‖active p ϑ (some w) K T (labTimedSector (t m) (symmetrize Y)) +
    σ/2 * entry p K X Y - entry p K T E/4‖ < _ at h₃
  change ‖entry p K T E‖ < _ at h₄
  linarith only [h₃,h₄,norm_nonneg (entry p K T E)]

end QG.Scalar.Scattering
