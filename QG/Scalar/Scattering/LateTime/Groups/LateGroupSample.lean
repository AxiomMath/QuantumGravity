import QG.Scalar.Scattering.LateTime.Groups.LateGroupDivided
import QG.Scalar.Scattering.LateTime.Groups.LateGroupWeight
import QG.Scalar.Scattering.LateTime.Groups.LateGroupWindow
import QG.Scalar.Scattering.Radial.RadialEnergyCommute

/-! The Cartesian numerator at a fixed log-mass translation, after
removing the original grouped phase. The translation is small only
when the group frequency can vary along the active line. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private abs_exp_sub_one_le from QG.Scalar.Scattering.Radial.RadialEnergyCommute

variable {c : Constants} {m n : ℕ} {E D L ε t u : ℝ}

def lateGroupChange (c : Constants) (π : SignedPhasePartition (m+n)) (a : ℝ)
    (k : Shell n × Shell m) : ℝ :=
  lateGroupFrequency π (lateGroupLabel (lateGroupPoint c a k)) -
    lateGroupFrequency π (lateGroupLabel k)

def lateGroupSample (c : Constants) (π : SignedPhasePartition (m+n)) (t u : ℝ)
    (f : Shell n × Shell m → ℂ) : Shell n × Shell m → ℂ :=
  lateGroupWeight t (fun k => (lateGroupRatio c (Real.exp u) k.2 : ℂ))
    (lateGroupChange c π (Real.exp u)) (lateGroupPoint c (Real.exp u)) f

theorem late_group_change_zero (ϑ : Cutoff) {π : SignedPhasePartition (m+n)}
    (hp : FieldMany π) (h : ∃ a ∈ π, lateGroupActive m n ⊆ a.1)
    {k : Shell n × Shell m} (hk : total (c.hbar • k.2) ∈ futureCone) (u : ℝ) :
    lateGroupChange c π (Real.exp u) k = 0 := by
  obtain ⟨v,q,y,hq,he⟩ := late_group_coords c ϑ k hk
  obtain ⟨g,hg,_⟩ := hp
  unfold lateGroupChange
  rw [he,late_group_point_at c ϑ _ _ hq]
  exact sub_eq_zero.mpr (late_group_constant c ϑ _ v hq hg h (y+u) y)

theorem late_group_sample_support (ϑ : Cutoff) {π : SignedPhasePartition (2+m+n)}
    {f : Shell n × Shell (2+m) → ℂ} (hf : LateGroupProfile c E D L f)
    (hg : ∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k))
    (hE : Real.exp 1 * E ≤ 1) (he : Real.exp 1 * E ≤ c.hbar)
    (hε : ε ∈ Ioc (0:ℝ) (min c.hbar (min (1/4) (Real.exp (-1)))))
    (hu : |u| ≤ 1) {k : Shell n × Shell (2+m)} (hk : lateGroupSample c π t u f k ≠ 0) :
    ‖k‖ ≤ 1 ∧ (freeTotal c.hbar (lateGroupLabel k)).1 ≤ Real.exp 1*E ∧
      (Real.exp u,k) ∈ lateGroupZone c (2+m) n (ε^18) := by
  let a := Real.exp u
  let p := lateGroupPoint c a k
  have hne : f p ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hk)
  have hd : lateGroupDensity c k.2 ≠ 0 := by
    have hw : (lateGroupRatio c a k.2 : ℂ) ≠ 0 := left_ne_zero_of_mul hk
    intro hz
    exact hw (by rw [lateGroupRatio,hz,div_zero,Complex.ofReal_zero])
  obtain ⟨v,q,y,hq,hy⟩ := late_group_coords c ϑ k (late_group_density_future hd)
  have hshift : p = lateGroupAt c ϑ k.1 v q (y+u) :=
    (congrArg (lateGroupPoint c (Real.exp u)) hy).trans (late_group_point_at c ϑ k.1 v hq y u)
  have hsmall := hε.2.trans (min_le_right _ _)
  have h₁ : ε ≤ 1 := (hsmall.trans (min_le_left _ _)).trans (by norm_num)
  have h₃ := pow_le_of_le_one hε.1.le h₁ (by decide : 3 ≠ 0)
  have hreg := hg p hne
  have hc := (hf.support p hne).2
  have hr := late_group_margin hreg ⟨hε.1,h₁⟩ (hε.2.trans (min_le_left _ _)) hc
  have hu₁ := abs_le.mp hu
  have hsafe : E ≤ 1 := le_of_not_gt fun h =>
    h.not_ge ((le_mul_of_one_le_left (zero_le_one.trans h.le)
      (Real.one_le_exp_iff.mpr zero_le_one)).trans hE)
  have hout := late_group_reach (c:=c) (z:=k.1) (v:=v) (x:=y) ϑ hq hu
    (δ:=ε^3) ⟨pow_pos hε.1 _,h₃.trans hsmall⟩ hE
    (by rwa [← hshift])
    (by change (freeTotal c.hbar (lateGroupLabel (lateGroupAt c ϑ k.1 v q (y+u)))).1 ≤ E
        rwa [← hshift])
  have hk' : (freeTotal c.hbar (lateGroupLabel k)).1 ≤ Real.exp 1*E := by
    rw [hy]
    exact hout.2
  have hpow := pow_le_of_le_one hε.1.le h₁ (by decide : 18 ≠ 0)
  refine ⟨late_group_label_unit c (hk'.trans he),hk',⟨⟨Real.exp_le_exp.mpr hu₁.1,
    Real.exp_le_exp.mpr hu₁.2⟩,?_,?_,hr.weaken
      (pow_le_pow_of_le_one hε.1.le h₁ (by decide : 3 ≤ 18)) hsafe⟩,?_,?_⟩
  · exact (le_max_left _ _).trans (show ‖p‖ ≤ 1 from (hf.support p hne).1)
  · rw [hy,show 18 = 3*6 by decide,pow_mul]
    exact hout.1
  · exact fun B hB => hpow.trans (hreg.1 B hB)
  · exact fun B C hB hC hBC => hpow.trans (hreg.2 B C hB hC hBC)

theorem late_group_power {b : ℕ} (hb : b ≠ 0) :
    Tendsto (fun ε : ℝ => ε^b) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hcont : Continuous (fun ε : ℝ => ε^b) := continuous_id.pow b
    simpa only [zero_pow hb] using
      (hcont.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  filter_upwards [Ioc_mem_nhdsGT one_pos] with ε he
  exact pow_pos he.1 _

set_option maxHeartbeats 850000 in
theorem late_group_sample (c : Constants) (m n : ℕ) :
    ∃ b : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {E D L t w α r : ℝ}
      {π : SignedPhasePartition (2+m+n)} {f : Shell n × Shell (2+m) → ℂ},
    0 ≤ D → 0 ≤ L → Real.exp 1 * E ≤ 1 → Real.exp 1 * E ≤ c.hbar →
    FieldMany π → LateGroupProfile c E D L f →
    (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
    WidthValid (some w) → α ∈ Ioc (0:ℝ) 1 → |r| ≤ lateGroupWindow (m:=2+m) (n:=n) π w α →
    ∀ _ : Cutoff,
    LateGroupProfile c (Real.exp 1*E) ((ε^b)⁻¹*D)
      (2*((ε^b)⁻¹)^2*(D+L+|t| *(Real.exp 1 * α)*D)) (lateGroupSample c π t (w*r) f) := by
  let S := lateGroupZone c (2+m) n
  have hs : ∀ ε, S ε ⊆ lateGroupRegion c (2+m) n ε := fun _ _ h => h.1
  let A (z : ℝ × Shell n × Shell (2+m)) := (lateGroupRatio c z.1 z.2.2 : ℂ)
  have ha : LateLocal S (fun _ z => A z) := ((LateLocal.group_ratio c (2+m) n).restrict hs).contraction
    Complex.ofReal (fun x y => by rw [← Complex.ofReal_sub,Complex.norm_real])
  have h₁ := (LateLocal.group_point c (2+m) n).restrict hs
  obtain ⟨a,ha'⟩ := (h₁.pair ha).grow
  let P := {π : SignedPhasePartition (2+m+n) // IsSignedPhasePartition π}
  obtain ⟨d,hd⟩ := late_local_uniform (S:=S) (f:=fun π : P => fun _ z =>
    lateGroupQuotient c π.val z) fun π => LateLocal.group_quotient c π.property
  let b := max a d
  have hlim := late_group_power (by decide : 18 ≠ 0)
  refine ⟨18*b,?_⟩
  filter_upwards [hlim.eventually (ha' b (le_max_left _ _)),hlim.eventually (hd b (le_max_right _ _)),
    Ioc_mem_nhdsGT (lt_min c.quantum (lt_min (by norm_num : (0:ℝ) < 1/4) (Real.exp_pos (-1)))),
    Ioc_mem_nhdsGT one_pos] with ε hA hQ hε he E D L t w α r π f hD hL hE hℏ hp hf hg hw hα hr ϑ
  have hu : |w*r| ≤ 1 := by
    rw [abs_mul,abs_of_pos hw.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans
      (hr.trans (late_group_window_bounds (m:=2+m) (n:=n) π hw hα).1.2)
  have hS := fun k hk => late_group_sample_support (π:=π) (t:=t) ϑ hf hg hE hℏ hε hu (k:=k) hk
  let T := ((ε^18)^b)⁻¹
  have hT : 1 ≤ T := (one_le_inv₀ (pow_pos (pow_pos he.1 _) _)).mpr
    (pow_le_one₀ (by positivity [he.1]) (pow_le_one₀ he.1.le he.2))
  let a' := Real.exp (w*r)
  let p := lateGroupPoint (m:=2+m) (n:=n) c a'
  let φ := lateGroupChange (m:=2+m) (n:=n) c π a'
  let V := lateGroupSample c π t (w*r) f
  have hs₁ (k) (hk : V k ≠ 0) (l) (hl : ‖k-l‖ ≤ T⁻¹) :
      ‖p k-p l‖ ≤ T*‖k-l‖ ∧ LateSecant T ‖k-l‖ (A (a',k)) (A (a',l)) ∧
        (V l ≠ 0 → |φ k - φ l| ≤ Real.exp 1 * α * T * ‖k-l‖) := by
    have hz := (hS k hk).2.2
    have hn : ‖(a',k)-(a',l)‖ = ‖k-l‖ := by
      rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,max_eq_right (norm_nonneg _)]
    have hd' : ‖(a',k)-(a',l)‖ ≤ (ε^18)^b := by
      rw [hn]
      simpa only [T,inv_inv] using hl
    have hval : LateSecant T ‖k-l‖ (p k,A (a',k)) (p l,A (a',l)) :=
      hn ▸ hA (a',k) hz (a',l) hd'
    have hdiff := hval.diff
    rw [Prod.norm_def] at hdiff
    refine ⟨(le_max_left _ _).trans hdiff,⟨(le_max_right _ _).trans hval.left,
      (le_max_right _ _).trans hval.right,(le_max_right _ _).trans hdiff⟩,?_⟩
    intro hl'
    have hpos := pow_pos he.1 18
    have hx := hz.1.2.2.1.future hpos
    have hy := (hS l hl').2.2.1.2.2.1.future hpos
    by_cases hb : ∃ x ∈ π, lateGroupActive (2+m) n ⊆ x.1
    · rw [show φ k = 0 from late_group_change_zero ϑ hp hb hx _,
        show φ l = 0 from late_group_change_zero ϑ hp hb hy _,sub_zero,abs_zero]
      positivity [hα.1]
    have hα' : |w*r| ≤ α := by
      rw [abs_mul,abs_of_pos hw.1]
      exact (mul_le_mul_of_nonneg_left hr hw.1.le).trans
        ((late_group_window_bounds (m:=2+m) (n:=n) π hw hα).2.2
          (fun x h h' => hb ⟨x,h,h'⟩))
    have ha₀ : |a'-1| ≤ Real.exp 1 * α :=
      (abs_exp_sub_one_le 1 hu).trans (mul_le_mul_of_nonneg_left hα' (Real.exp_pos _).le)
    obtain ⟨g,hg',_⟩ := hp
    have hq := (hQ ⟨π,hg'.1⟩ (a',k) hz (a',l) hd').diff
    rw [hn,Real.norm_eq_abs] at hq
    unfold φ lateGroupChange
    rw [late_group_quotient c π (Real.exp_pos _) hx,late_group_quotient c π (Real.exp_pos _) hy,
      ← mul_sub,abs_mul,mul_assoc (Real.exp 1 * α)]
    exact mul_le_mul ha₀ hq (abs_nonneg _) (by positivity [hα.1])
  obtain ⟨hsize,hlip⟩ := late_group_weight (t:=t) (A:=fun k => A (a',k)) (p:=p) (φ:=φ)
    hL hD hT (mul_nonneg (Real.exp_pos _).le hα.1.le) hf.size hf.lip hs₁
  rw [pow_mul]
  exact ⟨hsize,fun k hk => ⟨(hS k hk).1,(hS k hk).2.1⟩,hlip⟩

end QG.Scalar.Scattering
