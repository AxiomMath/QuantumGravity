import QG.Scalar.Scattering.LateTime.Groups.LateGroupPacket
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSupport

/-! Propagate a regular numerator through a single Cartesian PV.
The variation gain is chosen by α. The error from the two outer arms
can then be made small by η even for arbitrarily narrow bands. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm

set_option synthInstance.maxHeartbeats 120000

variable {c : Constants} {ϑ : Cutoff} {m n : ℕ} {π : SignedPhasePartition (2+m+n)}
    {f : Shell n × Shell (2+m) → ℂ} {t E D L ε δ ρ w : ℝ}

private theorem late_group_pull_eq (c : Constants) (π : SignedPhasePartition (2+m+n)) (t : ℝ)
    (f : Shell n × Shell (2+m) → ℂ) (k : Shell n × Shell (2+m)) :
    (lateGroupDensity c k.2 : ℂ) * lateGroupTerm c π t f k = lateGroupPull c π t f k :=
  mul_left_comm _ _ _

set_option maxHeartbeats 490000 in
private theorem late_group_error_support {z : Shell n} {v : Space3} {q : Shell (2+m)}
    (hq : total q = (1,0)) (he : Real.exp 1 * E ≤ 1)
    (hε : ε ∈ Ioc (0:ℝ) (min c.hbar (min (1/4) (Real.exp (-1)))))
    (hf : LateGroupProfile c E D L f)
    (hg : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k))
    (hw : WidthValid (some w)) (hδ : 0 < δ) (hρ : ρ ∈ Icc δ 1)
    (U : RadialScalarL2)
    (hU : ⇑U =ᵐ[volume] fun y => lateGroupPull c π t f (lateGroupAt c ϑ z v q y)) :
    let g := fun y => lateGroupPull c π t f (lateGroupAt c ϑ z v q y)
    ∀ᵐ x ∂(volume : Measure ℝ), radialFourierOperator ϑ w U x -
      lateGroupHole ϑ δ ρ (fun r => g (x+w*r)) ≠ 0 →
        ‖z‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ massAt ϑ x ∈ Icc (ε^18) 1 := by
  intro g
  filter_upwards [late_group_pv_support ϑ hw hU] with x hx
  intro hn
  obtain ⟨u,hu,hu'⟩ : ∃ u : ℝ, |u| ≤ 1 ∧ g (x+u) ≠ 0 := by
    by_cases hz : radialFourierOperator ϑ w U x = 0
    · have nh : lateGroupHole ϑ δ ρ (fun r => g (x+w*r)) ≠ 0 :=
        fun h => hn (by rw [hz,h,sub_zero])
      obtain ⟨r,hr,hne⟩ := late_group_hole_support hδ hρ.1 nh
      refine ⟨w*r,?_,hne⟩
      rw [abs_mul,abs_of_pos hw.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (hr.trans hρ.2)
    obtain ⟨y,hy,hy'⟩ := hx hz
    exact ⟨y-x,hy,by rwa [add_comm,sub_add_cancel]⟩
  let p := lateGroupAt c ϑ z v q (x+u)
  change signedPhaseFactor c π t (lateGroupLabel p) * ((lateGroupDensity c p.2 : ℂ) * f p) ≠ 0 at hu'
  have hne : f p ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hu')
  obtain ⟨hp,hE⟩ := hf.support p hne
  have hsmall := hε.2.trans (min_le_right _ _)
  have h₁ : ε ≤ 1 := (hsmall.trans (min_le_left _ _)).trans (by norm_num)
  have hr := late_group_margin (hg p hne) ⟨hε.1,h₁⟩ (hε.2.trans (min_le_left _ _)) hE
  have h₃ := pow_le_of_le_one hε.1.le h₁ (by decide : 3 ≠ 0)
  have hs := (late_group_reach (c:=c) (z:=z) (v:=v) (x:=x) (u:=u) (E:=E) ϑ hq hu
    (δ:=ε^3) ⟨pow_pos hε.1 _,h₃.trans hsmall⟩ he hr hE).1
  have hmass := hs.mass
  have hen := hs.energy
  rw [late_group_at_total c ϑ z v hq] at hen hmass
  rw [invariantMass_momentumAt,← pow_mul] at hmass
  have hz : ‖z‖ ≤ 1 := (norm_fst_le p).trans hp
  refine ⟨hz,(momentumAt_future ϑ v x).le.trans hen,hmass,?_⟩
  rw [← invariantMass_momentumAt ϑ v x]
  exact (mass_le_lab_energy (momentumAt ϑ v x) (momentumAt_future ϑ v x)).trans hen

set_option maxHeartbeats 1150000 in
theorem late_group_radial (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ K ≥ (0:ℝ), ∃ b d r : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
    ∀ {E D L t w δ α η : ℝ} {u : LowerClockCartesianL2 m n}
      {π : SignedPhasePartition (2+m+n)} {f : Shell n × Shell (2+m) → ℂ},
    0 ≤ D → 0 ≤ L → Real.exp 1 * E ≤ 1 → Real.exp 1 * E ≤ c.hbar →
    FieldMany π → LateGroupProfile c E D L f →
    (∀ k, f k ≠ 0 → LateGroupGood (lateGroupActive (2+m) n) π ε (lateGroupLabel k)) →
    ⇑u =ᵐ[(volume : Measure (Shell n)).prod volume] lateGroupTerm c π t f →
    WidthValid (some w) → δ ∈ Ioc (0:ℝ) α → α ∈ Ioc (0:ℝ) 1 → η ∈ Ioc (0:ℝ) (ε^r) →
    1 ≤ |t| * α * η^6 → D+L ≤ D*(|t| * η^3) →
    ∃ v, ‖lateGroupScalar c ϑ w m n u - v‖ ≤ C *
      (2*K*((ε^d)⁻¹*(D+L+|t| * D))*δ + 96*K*((ε^d)⁻¹*D)*η/α) / ε^18 ∧
      LateGroupMode c t (Real.exp 1 * E) (2*K*((ε^b)⁻¹*D)*|Real.log δ|)
        (2*K*(2*((ε^b)⁻¹)^2*(D+L+|t| *(Real.exp 1 * α)*D))*|Real.log δ|) v := by
  obtain ⟨C,hC,hprod⟩ := late_group_product c ϑ m n
  obtain ⟨K,hK,hcut⟩ := late_cutoff_price ϑ
  obtain ⟨b,hb⟩ := late_group_sample c m n
  obtain ⟨d,hd⟩ := late_group_fibre c m n
  obtain ⟨r,hr⟩ := late_group_principal (2+m) n
  refine ⟨C,hC,K,hK,b,d,r,?_⟩
  filter_upwards [hb,hd,hr,Ioc_mem_nhdsGT one_pos,
    Ioc_mem_nhdsGT (lt_min c.quantum (lt_min (by norm_num : (0:ℝ) < 1/4) (Real.exp_pos (-1))))]
    with ε hs hline hPV he hε E D L t w δ α η u π f hD hL hE hℏ hp hf hg hu hw hδ hα hη ht hl
  have h₁ : E ≤ 1 := le_of_not_gt fun h =>
    h.not_ge ((le_mul_of_one_le_left (zero_le_one.trans h.le)
      (Real.one_le_exp_iff.mpr zero_le_one)).trans hE)
  have hreg : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k) := fun k hk => (hg k hk).1
  have hspeed := hline (t:=t) hD hL h₁ hf hp hreg ϑ
  let ρ := lateGroupWindow (m:=2+m) (n:=n) π w α
  have hw' := (late_group_window_bounds (m:=2+m) (n:=n) π hw hα).1
  have hρ : ρ ∈ Icc δ 1 := ⟨hδ.2.trans hw'.1,hw'.2⟩
  have hcont := late_group_sample_continuous (m:=2+m) (n:=n) (f:=f) (c:=c) (t:=t) ϑ hp
    (fun z v q hq => by
      let V := (ε^d)⁻¹*(D+L+|t| *D)
      have hv : 0 ≤ V := by unfold V; positivity [he.1]
      apply LipschitzWith.continuous (K:=⟨V,hv⟩)
      apply LipschitzWith.of_dist_le_mul
      intro y y'
      rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
      exact (hspeed z v q hq).2.2 y y') w
  let g := lateGroupPacket c ϑ π t w δ ρ f
  have hprof := late_group_packet_profile (m:=2+m) (n:=n) (ϑ:=ϑ) (t:=t) (π:=π)
    (c:=c) (w:=w) (f:=f) hδ.1 hρ hK (fun r hr => (hcut r hr).1)
    (fun _ hr => hs (t:=t) hD hL hE hℏ hp hf hreg hw hα hr ϑ) hcont
  obtain ⟨v,hv⟩ := hprof.realize (by positivity [he.1,hα.1]) π t
  refine ⟨v,?_,π,hp,g,hprof,hv⟩
  refine hprod hw ⟨pow_pos he.1 18,pow_le_one₀ he.1.le he.2⟩
    (by positivity [he.1,hα.1,hδ.1,hη.1]) (lateGroupTerm c π t f)
    (lateGroupTerm c π t g) u v hu hv ?_
  intro z a q hq hne p U hU
  let k := lateGroupAt c ϑ z a q
  let F (y : ℝ) := (lateGroupDensity c (k y).2 : ℂ) * f (k y)
  let G (y : ℝ) := lateGroupPull c π t f (k y)
  have hU' : ⇑U =ᵐ[volume] G :=
    hU.trans (.of_forall fun y => late_group_pull_eq c π t f (k y))
  obtain ⟨hsize,hlip,hg'⟩ := hspeed z a q hq
  have hl' : (ε^d)⁻¹*(D+L) ≤ (ε^d)⁻¹*D*(|t| *η^3) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (by positivity [he.1])
  have hPV' := hPV (t:=t) (π:=π) (c:=c) (ϑ:=ϑ) (z:=z) (v:=a) (f:=F) hq hp hw hδ hα hη ht hK
    (by positivity [he.1] : 0 ≤ (ε^d)⁻¹*D)
    (by positivity [he.1] : 0 ≤ (ε^d)⁻¹*(D+L+|t| *D)) hcut hsize
    (fun y y' => (hlip y y').trans (mul_le_mul_of_nonneg_right hl' (abs_nonneg _)))
  have heq : lateGroupLine c ϑ z a q = fun y => lateGroupLabel (k y) := rfl
  rw [heq] at hPV'
  have hgood (y : ℝ) (hy : F y ≠ 0) :
      ‖lateGroupLabel (k y)‖ ≤ 1 ∧ LateGroupGood (lateGroupActive (2+m) n)
        π ε (lateGroupLabel (k y)) := by
    have hfy : f (k y) ≠ 0 := right_ne_zero_of_mul hy
    exact ⟨(late_group_label_norm (k y)).trans_le (hf.support (k y) hfy).1,hg (k y) hfy⟩
  have happrox := hPV' hgood hg' U hU'
  have hsupp := late_group_error_support (c:=c) (t:=t) (π:=π) (ϑ:=ϑ) (v:=a) (z:=z) hq hE hε hf hreg hw hδ.1 hρ U hU'
  filter_upwards [happrox,hsupp] with x hx hx'
  have hval : (lateGroupDensity c (p x) : ℂ) * lateGroupTerm c π t g (z,p x) =
      lateGroupHole ϑ δ ρ (fun r => G (x+w*r)) :=
    (late_group_pull_eq c π t g (k x)).trans (late_group_packet_pull (c:=c) (ϑ:=ϑ) (f:=f)
      (w:=w) (δ:=δ) (ρ:=ρ) (t:=t) (z:=z) (v:=a) hp hq hne x)
  dsimp only
  rw [hval]
  exact ⟨hx,hx'⟩

end QG.Scalar.Scattering
