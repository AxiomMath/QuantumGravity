import QG.Scalar.Scattering.Radial.SoftRadialTail
import QG.Scalar.Scattering.SoftLimits.Packets.SoftLegSchur
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFixedBand

/-! With either order of the principal value, the price on the original
test patch is cubic. The a⁻³ bound on a fixed angular block is paired
with an a⁶ last-leg radius on the exact conserving measure. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel hiding block
open Canonical.ActiveBands Canonical.RadialForms

open private measurable_lowerClock_weightedMark from QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable

variable {c : Constants} {x : Realized c} {P U V : Set (Shell 2)}
  {Q : Set (Shell 3)} {a r R C : ℝ} {K : KernelRS 2 3}

private theorem softLegSchur_on (p : Packets x) :
    ∃ L ≥ (0:ℝ), ∀ (K : KernelRS 2 3) (B D : ℝ), 0 ≤ B → 0 < D →
      (∀ i j, Measurable (fun z : Shell 2 × Shell 3 => K z.1 z.2 i j)) →
      ∀ (u : Sector 2) (v : Sector 3),
        (∀ i, MemLp (fun k => cartesian c u k i) 2 volume) →
        (∀ j, MemLp (fun k => cartesian c v k j) 2 volume) →
        (∀ k l, massShell k → massShell l → total k = total l → ∀ i j,
          u k i ≠ 0 → v l j ≠ 0 → ‖K k l i j‖ ≤ B ∧ ‖l 2‖ ≤ D) →
        readable p K u v ∧
          ‖entry p K u v‖ ≤ L * B * D * normSector (cartesian c u) * normSector (cartesian c v) := by
  obtain ⟨L,hL,h⟩ := softLegSchur p
  refine ⟨L,hL,?_⟩
  intro K B D hB hD hm u v hu hv hpt
  let K' : KernelRS 2 3 := fun k l i j =>
    if ‖K k l i j‖ ≤ B ∧ ‖l 2‖ ≤ D then K k l i j else 0
  have hm' (i j) : Measurable (fun z : Shell 2 × Shell 3 => K' z.1 z.2 i j) := by
    exact Measurable.ite ((measurableSet_le (hm i j).norm measurable_const).inter
      (measurableSet_le ((measurable_pi_apply 2).comp measurable_snd).norm measurable_const))
      (hm i j) measurable_const
  have hb (k l i j) : ‖K' k l i j‖ ≤ B := by
    unfold K'
    split
    · exact ‹_ ∧ _›.1
    rwa [norm_zero]
  have hcut (k l) (hl : D < ‖l 2‖) (i j) : K' k l i j = 0 :=
    ite_eq_right (fun h => hl.not_ge h.2)
  obtain ⟨hi,hle⟩ := h K' B D hB hD hm' hb hcut u v hu hv
  have he : contraction K u v =ᵐ[p.measure 2 3] contraction K' u v := by
    filter_upwards [(p.coarea 2 3 le_rfl (by decide)).1] with z hz
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hi : u z.1 i = 0
    · simp only [hi,mul_zero]
    by_cases hj : v z.2 j = 0
    · simp only [hj,map_zero,zero_mul]
    rw [show K' z.1 z.2 i j = K z.1 z.2 i j from ite_eq_left (hpt _ _ hz.1 hz.2.1 hz.2.2 i j hi hj)]
  exact ⟨hi.congr he.symm, (congrArg norm (integral_congr_ae he)).trans_le hle⟩

private theorem softRadial_point (ha : 0 < a) (hb : SoftAngularBound P Q C a (softScaledBlock K a))
    {p : Shell 2} {q : Shell 3} (h : total p = total q) {b : Shell 2} (hP : b ∈ P)
    {k : Shell 3} (hQ : k ∈ Q) (hk : total (firstTwo k) ∈ futureCone)
    (hn : ‖k 2‖ ≤ R) (hp : p = a • b) (hq : q = ![a • k 0,a • k 1,a^6 • k 2])
    (i j) : ‖K p q i j‖ ≤ C / (Real.sqrt 3 * a^3) ∧ ‖q 2‖ ≤ a^6 * R := by
  rw [← softRecoilShell_scale] at hq
  have ht : total b = total (softRecoilShell a k) := by
    rw [hp,hq,total_smul a ha.le,total_smul a ha.le] at h
    exact smul_right_injective _ ha.ne' h
  obtain ⟨θ,hθ⟩ := pair_has_restAngle b (ht ▸ softRecoilShell_future hk a)
  rw [ht] at hθ
  change b = softPolePair a k θ at hθ
  have ht' := hb.2 k hQ θ (hθ ▸ hP) i j
  have hc : 0 < Real.sqrt 3 * a^3 := by positivity
  rw [← hθ,softScaledBlock,← hp,← hq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le] at ht'
  refine ⟨(le_div_iff₀ hc).mpr (by rwa [mul_comm]),?_⟩
  rw [hq,softRecoilShell_scale]
  change ‖a^6 • k 2‖ ≤ _
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg ha.le 6)]
  exact mul_le_mul_of_nonneg_left hn (pow_nonneg ha.le 6)

/-- One bound for the untransformed, transformed and residual columns,
even when both supports are enlarged by a full radial width. -/
theorem softRadial_price (p : Packets x) (A : CollisionData) (hA : A.Rs ≤ 1/2)
    (d : Canonical.ActiveBands.Data) (o : Bool) (n : ℕ)
    (h : Hard U V) (hr : 0 < r) (R : ℝ) :
    let K := weightedMark A c o (d.angular n)
    let Q := {k : Shell 3 | firstTwo k ∈ V ∧ ‖k 2‖ ∈ Icc r R}
    ∃ L ≥ (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
      ∀ {u : Sector 2} {v : Sector 3}, (∀ k ∉ U, ∀ i, u k i = 0) →
      (∀ k ∉ Q, ∀ j, v k j = 0) →
      ∀ {w : ℝ}, w ≤ 1 → ∀ {u' : Sector 2} {v' : Sector 3},
        SoftRadialFrom w (rescalePacket a u) u' →
        SoftRadialFrom w (softPacket a v) v' →
        (∀ i, MemLp (fun k => cartesian c u' k i) 2 volume) →
        (∀ j, MemLp (fun k => cartesian c v' k j) 2 volume) →
        readable p K u' v' ∧
          ‖entry p K u' v'‖ ≤ L * a^3 * normSector (cartesian c u') * normSector (cartesian c v') := by
  intro K Q
  obtain ⟨e,he,hU,hV,_⟩ := h.2.2
  obtain ⟨δ,hδ,P,hP,_,hbox⟩ := softRadialInterior h.1 (fun k hk =>
    ordinary_total_future_of_mass_pos k (he.trans_le (hU k hk).2))
  obtain ⟨W,hW,hf,b,hb,B,hB,hencl⟩ := softRadial_enclosure h.2.1
    (fun k hk => ordinary_total_future_of_mass_pos k (he.trans_le (hV k hk).2)) hr R
  obtain ⟨C,hC,_,hblock⟩ := softFixedBand_bound A c hA d o n hP hW hf hb hB
  obtain ⟨L,hL,hprice⟩ := softLegSchur_on p
  refine ⟨L * C * B / Real.sqrt 3,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hencl,hblock] with a ha hq hp u v hu hv w hw u' v' hu' hv' h₁ h₂
  have ha' : 0 < a := ha
  have heq : L * C * B / Real.sqrt 3 * a^3 = L * (C / (Real.sqrt 3 * a^3)) * (a^6 * B) := by
    field_simp
  rw [heq]
  apply hprice K _ _ (by positivity) (by positivity) (measurable_lowerClock_weightedMark d A c o n)
    u' v' h₁ h₂
  intro p q h₃ h₄ he i j hi hj
  obtain ⟨x,hx,s,hs,hs'⟩ := hu'.pair ha' hu h₃ hi
  obtain ⟨k,hk,t,ht,ht'⟩ := hv'.triple ha' hv h₄ hj
  have hx' : softRadialPair s x ∈ P :=
    hbox x hx s (hs.trans hw) _ ((dist_self _).trans_le hδ.le)
  obtain ⟨hy,hmark⟩ := hq t (ht.trans hw) k hk.1 hk.2
  exact softRadial_point ha' hp he hx' (k := softRadialImage a t k)
    ⟨hy,hmark⟩ (hf _ hy) hmark.2 hs' ht' i j

end QG.Scalar.Scattering
