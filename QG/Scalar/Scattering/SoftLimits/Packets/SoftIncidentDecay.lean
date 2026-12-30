import QG.Scalar.Scattering.Clustering.FastCubicCompact
import QG.Scalar.Scattering.Trees.Vertices.SoftTreeMeasurement
import QG.Scalar.Scattering.SoftLimits.Packets.SoftTraceMoving
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandNorm
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandPairing

/-! The incident angular projection in the formed column. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {U V : Set (Shell 2)} {F : Set (Sector 2)} {r R : ℝ}

private theorem softTreeKernel_tendsto {u : ℕ → Sector 2} {g : Sector 2}
    (h : ∀ p i, Tendsto (fun n => u n p i) atTop (𝓝 (g p i)))
    (q : Shell 2) (j : Spins 2) (w : Angle) :
    Tendsto (fun n => softTreeKernel c (u n) q j w) atTop (𝓝 (softTreeKernel c g q j w)) := by
  unfold softTreeKernel symmetrize
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
  refine Tendsto.div_const ?_ _
  exact tendsto_finsetSum _ fun σ _ => h (boostedRestPair (total q) w ∘ σ) (i ∘ σ)

/-- For either direction of escape of the scaled date, the incoming
correction vanishes at each observation, even for moving packets. -/
theorem softIncidentShift_decay (hUV : Hard U V) (hF : SmoothPackets c F U)
    {u : ℕ → Sector 2} (hu : ∀ n, u n ∈ F)
    {a t : ℕ → ℝ} (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (cocompact ℝ))
    (k : Shell 3) (hq : firstTwo k ∈ V) (hl : k 2 ≠ 0) (j : Spins 3) :
    Tendsto (fun n => softIncidentShift c (a n) (t n) (u n) k j) atTop (𝓝 0) := by
  let q := firstTwo k
  have hp := ((softBand_data hUV (norm_pos_iff.mpr hl) (R := ‖k 2‖)).2.2.1 k
    ⟨hq,le_rfl,le_rfl⟩).1
  obtain ⟨C,hC,hB⟩ := softTreeKernel_bound hUV hF
  apply tendsto_of_subseq_tendsto
  intro b hb
  obtain ⟨s,hs,g,hg,_,hlim⟩ := fastCubic_compact hUV.1 hF (u ∘ b) (fun n => hu (b n))
  let m := b ∘ s
  have hm (n) : Measurable (softTreeKernel c (u (m n)) q (firstTwo j)) := by
    have hq' : Measurable (fun w : Angle => (q, w)) := measurable_const.prodMk measurable_id
    have h := (softTreeKernel_measurable c (u := u (m n)) (fun i =>
      ((hF.1 _ (hu _)).2.2 i 0).continuous.measurable) (firstTwo j)).comp hq'
    simpa only [Function.comp_def] using h
  have hpoint (p i) : Tendsto (fun n => u (m n) p i) atTop (𝓝 (g p i)) :=
    fastCubic_compact_moving hg hlim (tendsto_const_nhds (x := p)) i
  have h := softTrace_decay_moving c (total q) hp (k 2) hl (j 2) (a := a ∘ m) (t := t ∘ m)
    (ht.comp (hb.comp hs.tendsto_atTop)) hm hC (fun n => hB _ (hu _) q hq (firstTwo j))
    (softTreeKernel_tendsto hpoint q (firstTwo j))
  refine ⟨s,?_⟩
  simpa only [Function.comp_apply,softIncidentShift,m,q,mul_zero] using
    h.const_mul ((-c.vertex / (2 * ‖k 2‖) : ℝ) : ℂ)

/-- Strong convergence of the actual incident term, uniform on the
smooth family. The test can depend on the scale. -/
theorem softIncidentShift_uniform (hUV : Hard U V) (hF : SmoothPackets c F U)
    (hr : 0 < r) (R : ℝ) {a t : ℕ → ℝ}
    (ht : Tendsto (fun n => a n ^ 6 * t n) atTop (cocompact ℝ)) {ε : ℝ} (hε : 0 < ε) :
    let P := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∀ᶠ n in atTop, ∀ u ∈ F,
      let Z := softIncidentShift c (a n) (t n) u
      normSector (cartesian c (P.indicator Z)) < ε ∧
        ∀ v, supported P v → normSector (cartesian c v) ≤ 1 →
          ‖∫ k, (onShell k : ℂ) * ∑ j, conj (v k j) * Z k j‖ < ε := by
  intro P
  obtain ⟨hP,⟨δ,hδ,hleg⟩,hcone,_⟩ := softBand_data (R := R) hUV hr
  obtain ⟨C,hC,hbound⟩ := softIncidentShift_bound hUV hF hr R
  by_contra hbad
  obtain ⟨s,hs,hw⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  simp only [not_forall, exists_prop] at hw
  choose u hu hlarge using hw
  let w (n : ℕ) := softIncidentShift c (a (s n)) (t (s n)) (u n)
  have hm (n j) : Measurable (fun k => w n k j) :=
    softIncidentShift_measurable c _ _ (u := u n)
      (fun i => ((hF.1 _ (hu n)).2.2 i 0).continuous.measurable) j
  obtain ⟨hlp,hl⟩ := softBand_norm c hP hδ hleg (w := w) (Eventually.of_forall hm)
    hC (Eventually.of_forall fun n k hk => hbound _ _ _ (hu n) k hk.1 hk.2)
  have he := hl ((ae_restrict_mem hP.measurableSet).mono fun k hk =>
    softIncidentShift_decay hUV hF hu (a := a ∘ s) (t := t ∘ s)
      (ht.comp hs.tendsto_atTop) k hk.1 (hcone k hk).2)
  obtain ⟨n,hn,hmem⟩ := ((he.eventually_lt_const hε).and hlp).exists
  exact hlarge n ⟨hn,fun _ hv hv₁ => (softBand_pairing_le c hv hδ hleg hv₁ hmem).trans_lt hn⟩

end QG.Scalar.Scattering
