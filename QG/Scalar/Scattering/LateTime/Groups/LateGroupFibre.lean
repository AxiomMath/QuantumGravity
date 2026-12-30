import QG.Scalar.Scattering.LateTime.Groups.LateGroupDensity
import QG.Scalar.Scattering.LateTime.Groups.LateGroupProfile
import QG.Scalar.Scattering.LateTime.Groups.LateGroupReach
import QG.Scalar.Scattering.LateTime.Groups.LateSphereCancel

/-! Polynomial bounds on the full log-mass fibre of a separated profile. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

set_option synthInstance.maxHeartbeats 100000

private theorem fibre_mul_sub_le (a b u v : ℂ) :
    ‖a*u - b*v‖ ≤ ‖a‖*‖u-v‖ + ‖a-b‖*‖v‖ := by
  rw [show a*u-b*v = a*(u-v)+(a-b)*v by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul])

private def fibreFrequencyBound (n : ℕ) : ℝ :=
  (Fintype.card (Finset (Fin n) × Bool) : ℝ) * (n : ℝ)

private theorem fibre_frequency_bound {n : ℕ} (π : SignedPhasePartition n)
    (k l : Shell n) :
    |lateGroupFrequency π k - lateGroupFrequency π l| ≤ fibreFrequencyBound n * ‖k-l‖ := by
  classical
  have hblock (B : Finset (Fin n)) :
      |‖lateGroupVector B k‖ - ‖lateGroupVector B l‖| ≤ (n : ℝ)*‖k-l‖ := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [lateGroupVector,lateGroupVector,← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ B, ‖(k-l) i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ B, ‖k-l‖ := Finset.sum_le_sum fun i _ => norm_le_pi_norm (k-l) i
      _ = (B.card : ℝ)*‖k-l‖ := by simp [nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa only [Fintype.card_fin] using B.card_le_univ : B.card ≤ n)) (norm_nonneg _)
  rw [← Real.norm_eq_abs,lateGroupFrequency,lateGroupFrequency,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ π, ‖‖lateGroupVector a.1 k‖ - ‖lateGroupVector a.1 l‖‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ π, (n : ℝ)*‖k-l‖ := Finset.sum_le_sum fun a _ => by
      simpa only [Real.norm_eq_abs] using hblock a.1
    _ = (π.card : ℝ)*((n : ℝ)*‖k-l‖) := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [fibreFrequencyBound,mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast π.card_le_univ) (by positivity)

private theorem fibre_phase_bound {g n : ℕ} {π : SignedPhasePartition n}
    (hp : FieldBlocks g π) (c : Constants) (t : ℝ) (k l : Shell n) :
    ‖signedPhaseFactor c π t k - signedPhaseFactor c π t l‖ ≤
      |t| * fibreFrequencyBound n * ‖k-l‖ := by
  rw [late_group_factor hp,late_group_factor hp]
  refine (late_cis_difference _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_neg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (fibre_frequency_bound π k l) (abs_nonneg _)

private theorem fibre_phase_profile {m n : ℕ} {c : Constants} {E D L t : ℝ}
    {f : Shell n × Shell m → ℂ} {π : SignedPhasePartition (m+n)}
    (hf : LateGroupProfile c E D L f) (hp : FieldMany π) :
    LateGroupProfile c E D (L + |t| * fibreFrequencyBound (m+n) * D) (lateGroupTerm c π t f) := by
  obtain ⟨_,hblocks,_,_⟩ := hp
  refine ⟨fun k => ?_,fun k hk => hf.support k (right_ne_zero_of_mul hk),fun k l => ?_⟩
  · simpa only [lateGroupTerm,norm_mul,signedPhaseFactor_norm,one_mul] using hf.size k
  unfold lateGroupTerm
  refine (fibre_mul_sub_le _ _ _ _).trans ?_
  rw [signedPhaseFactor_norm,one_mul]
  have hb : 0 ≤ fibreFrequencyBound (m+n) := by unfold fibreFrequencyBound; positivity
  have hp' := fibre_phase_bound hblocks c t (lateGroupLabel k) (lateGroupLabel l)
  rw [late_group_label_sub] at hp'
  calc
    _ ≤ L*‖k-l‖ + (|t| * fibreFrequencyBound (m+n) * ‖k-l‖)*D :=
      add_le_add (hf.lip k l) (mul_le_mul hp' (hf.size l) (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem fibre_density_local (c : Constants) (m n : ℕ) :
    ∃ d : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ k : Shell n × Shell (2+m), ‖k‖ ≤ 1 →
      LateLabRegion (ε^3) 1 (c.hbar • k.2) →
      ∀ l : Shell n × Shell (2+m), ‖k-l‖ ≤ ε^(3*d) →
        LateSecant (ε^(3*d))⁻¹ ‖k-l‖ (lateGroupDensity c k.2) (lateGroupDensity c l.2) := by
  let S (δ : ℝ) : Set (Shell n × Shell (2+m)) :=
    {k | ‖k‖ ≤ 1 ∧ LateLabRegion δ 1 (c.hbar • k.2)}
  have hid : LateLocal S (fun _ k => k) := LateLocal.input (M := 1) (fun _ _ hk => hk.1)
  have h := LateLocal.group_density c hid.snd (fun _ _ hk => hk.2)
  obtain ⟨d,hd⟩ := h
  have hpow : Tendsto (fun ε : ℝ => ε^3) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont : Continuous (fun ε : ℝ => ε^3) := continuous_id.pow 3
      simpa only [zero_pow (by decide : (3:ℕ) ≠ 0)] using
        (hcont.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε he
      exact pow_pos he.1 _
  refine ⟨d,?_⟩
  filter_upwards [hpow.eventually hd] with ε hε k hk hr l hl
  simpa only [← pow_mul] using hε k ⟨hk,hr⟩ l (by simpa only [← pow_mul] using hl)

private theorem fibre_price {C : ℝ} (hC : 0 < C) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), C * ε ≤ 1 := by
  filter_upwards [Ioc_mem_nhdsGT (inv_pos.mpr hC)] with ε he
  rw [mul_comm,← le_div_iff₀ hC,one_div]
  exact he.2

private theorem fibre_amplitude (c : Constants) (m n : ℕ) :
    ∃ b : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {E D L : ℝ}
      {f : Shell n × Shell (2+m) → ℂ}, 0 ≤ D → 0 ≤ L → E ≤ 1 →
      LateGroupProfile c E D L f →
      (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
      ∀ (ϑ : Cutoff) (z : Shell n) (v : Space3) (q : Shell (2+m)), total q = (1,0) →
      let k := lateGroupAt c ϑ z v q
      let F := fun y => (lateGroupDensity c (k y).2 : ℂ) * f (k y)
      (∀ y, ‖F y‖ ≤ (ε^b)⁻¹*D) ∧
        ∀ y y', ‖F y - F y'‖ ≤ (ε^b)⁻¹*(D+L)*|y-y'| := by
  obtain ⟨d,hd⟩ := fibre_density_local c m n
  let a := 3*d+1
  let C := 2 * Real.exp 1 * ((2+m : ℕ) : ℝ)
  let H := C+2
  have hC : 0 < C := by dsimp only [C]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  refine ⟨3*d+a+1,?_⟩
  filter_upwards [hd,Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT c.quantum,fibre_price hH]
    with ε hδ he hc hHε E D L f hD hL hE hf hregular ϑ z v q hq
  dsimp only
  let k := lateGroupAt c ϑ z v q
  let r := fun y => (lateGroupDensity c (k y).2 : ℂ)
  let F := fun y => r y * f (k y)
  let P := (ε^(3*d))⁻¹
  let B := (ε^(3*d+a+1))⁻¹
  change (∀ y, ‖F y‖ ≤ B*D) ∧ ∀ y y', ‖F y - F y'‖ ≤ B*(D+L)*|y-y'|
  have hP : 0 ≤ P := by dsimp only [P]; positivity [he.1]
  have hB : 0 ≤ B := by dsimp only [B]; positivity [he.1]
  have hCe : C*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right (show C ≤ H by dsimp only [H]; linarith) he.1.le).trans hHε
  have hCB : C*P ≤ B := by
    dsimp only [B]
    rw [← one_div,le_div_iff₀ (pow_pos he.1 _)]
    rw [show 3*d+a+1 = 3*d+(a+1) by omega, pow_add, ← mul_assoc]
    have hp : P * ε^(3*d) = 1 := inv_mul_cancel₀ (pow_ne_zero _ he.1.ne')
    rw [mul_assoc C P, hp, mul_one]
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using
        (pow_le_pow_of_le_one he.1.le he.2 (show 1 ≤ a+1 by omega))) hC.le).trans hCe
  have hPB : P ≤ B := inv_anti₀ (pow_pos he.1 _) (pow_le_pow_of_le_one he.1.le he.2 (by omega))
  have hfar : 2*P ≤ B*ε^a := by
    have h2 : 2*ε ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show 2 ≤ H by dsimp only [H]; linarith) he.1.le).trans hHε
    dsimp only [P,B]
    rw [show 3*d+a+1 = (3*d+1)+a by omega,pow_add,mul_inv, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ he.1.ne'),mul_one,pow_succ,mul_inv]
    have h2' : 2 ≤ ε⁻¹ := by rwa [← one_div,le_div_iff₀ he.1]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2' hP
  have hsupport (y : ℝ) (hy : f (k y) ≠ 0) :
      ‖k y‖ ≤ 1 ∧ LateLabRegion (ε^3) 1 (c.hbar • (k y).2) :=
    ⟨(hf.support _ hy).1,
      (late_group_margin (hregular _ hy) he hc.2 (hf.support _ hy).2).weaken le_rfl hE⟩
  have hsize (y : ℝ) : ‖F y‖ ≤ P*D := by
    by_cases hy : f (k y) = 0
    · simp only [F,hy,mul_zero,norm_zero]
      exact mul_nonneg hP hD
    obtain ⟨hn,hr⟩ := hsupport y hy
    have hs := (hδ (k y) hn hr (k y) (by simpa only [sub_self,norm_zero] using
      (pow_nonneg he.1.le (3*d)))).left
    simp only [F,norm_mul,r,Complex.norm_real]
    exact mul_le_mul hs (hf.size _) (norm_nonneg _) hP
  have hclose (y y' : ℝ) (hy : f (k y) ≠ 0) (hnear : |y-y'| ≤ ε^a) :
      ‖F y - F y'‖ ≤ B*(D+L)*|y-y'| := by
    obtain ⟨hn,hr⟩ := hsupport y hy
    have hu : |y'-y| ≤ 1 := by
      rw [abs_sub_comm]
      exact hnear.trans (pow_le_one₀ he.1.le he.2)
    have hline : ‖lateGroupLine c ϑ z v q y‖ ≤ 1 :=
      (late_group_label_norm (k y)).trans_le hn
    have hm := late_group_line_motion c ϑ z v hq hu hline
    rw [show y+(y'-y) = y' by ring,abs_sub_comm y' y] at hm
    change ‖lateGroupLabel (k y') - lateGroupLabel (k y)‖ ≤ C*|y-y'| at hm
    rw [late_group_label_sub,norm_sub_rev] at hm
    have hdist : ‖k y-k y'‖ ≤ ε^(3*d) := by
      calc
        _ ≤ C*ε^a := hm.trans (mul_le_mul_of_nonneg_left hnear hC.le)
        _ = (C*ε)*ε^(3*d) := by dsimp only [a]; rw [pow_succ]; ring
        _ ≤ _ := mul_le_of_le_one_left (pow_nonneg he.1.le _) hCe
    have hdens := hδ _ hn hr _ hdist
    have hleft : ‖r y‖ ≤ P := by simpa only [r,Complex.norm_real] using hdens.left
    have hdiff : ‖r y-r y'‖ ≤ P*‖k y-k y'‖ := by
      simpa only [r,← Complex.ofReal_sub,Complex.norm_real] using hdens.diff
    refine (fibre_mul_sub_le _ _ _ _).trans ?_
    calc
      _ ≤ P*(L*‖k y-k y'‖) + (P*‖k y-k y'‖)*D :=
        add_le_add (mul_le_mul hleft (hf.lip _ _) (norm_nonneg _) hP)
          (mul_le_mul hdiff (hf.size _) (norm_nonneg _) (by positivity))
      _ = P*(D+L)*‖k y-k y'‖ := by ring
      _ ≤ P*(D+L)*(C*|y-y'|) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (C*P)*(D+L)*|y-y'| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCB (by positivity)) (abs_nonneg _)
  refine ⟨fun y => (hsize y).trans (mul_le_mul_of_nonneg_right hPB hD),?_⟩
  intro y y'
  by_cases hnear : |y-y'| ≤ ε^a
  · by_cases hy : f (k y) = 0
    · by_cases hy' : f (k y') = 0
      · simp only [F,hy,hy',mul_zero,sub_zero,norm_zero]
        positivity
      · rw [norm_sub_rev,abs_sub_comm]
        exact hclose y' y hy' (by rwa [abs_sub_comm])
    exact hclose y y' hy hnear
  calc
    _ ≤ ‖F y‖ + ‖F y'‖ := norm_sub_le _ _
    _ ≤ P*D + P*D := add_le_add (hsize y) (hsize y')
    _ = (2*P)*D := by ring
    _ ≤ (B*|y-y'|)*(D+L) := mul_le_mul
      (hfar.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hnear) hB))
      (le_add_of_nonneg_right hL) hD (by positivity)
    _ = _ := by ring

theorem late_group_fibre (c : Constants) (m n : ℕ) :
    ∃ b : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {E D L t : ℝ} {f : Shell n × Shell (2+m) → ℂ}
        {π : SignedPhasePartition (2+m+n)},
      0 ≤ D → 0 ≤ L → E ≤ 1 → LateGroupProfile c E D L f → FieldMany π →
      (∀ k, f k ≠ 0 → LateGroupRegular ε (lateGroupLabel k)) →
      ∀ (ϑ : Cutoff) (z : Shell n) (v : Space3) (q : Shell (2+m)), total q = (1,0) →
      let k := lateGroupAt c ϑ z v q
      let F := fun y => (lateGroupDensity c (k y).2 : ℂ) * f (k y)
      let G := fun y => signedPhaseFactor c π t (lateGroupLabel (k y)) * F y
      (∀ y, ‖F y‖ ≤ (ε^b)⁻¹*D) ∧
      (∀ y y', ‖F y - F y'‖ ≤ (ε^b)⁻¹*(D+L)*|y-y'|) ∧
      ∀ y y', ‖G y - G y'‖ ≤ (ε^b)⁻¹*(D+L+|t| * D)*|y-y'| := by
  obtain ⟨b,hb⟩ := fibre_amplitude c m n
  let K := fibreFrequencyBound (2+m+n)
  let H := max 1 K
  have hK : 0 ≤ K := by dsimp only [K,fibreFrequencyBound]; positivity
  have hH : 0 < H := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨b+1,?_⟩
  filter_upwards [hb,Ioc_mem_nhdsGT one_pos,fibre_price hH]
    with ε hε he hHε E D L t f π hD hL hE hf hπ hreg ϑ z v q hq
  dsimp only
  have hbase := hε hD hL hE hf hreg ϑ z v q hq
  have hphase := hε hD (show 0 ≤ L+|t| * K*D by positivity) hE
    (fibre_phase_profile hf hπ)
    (fun k hk => hreg k (right_ne_zero_of_mul hk)) ϑ z v q hq
  have hP : 0 ≤ (ε^b)⁻¹ := by positivity [he.1]
  have hle : (ε^b)⁻¹ ≤ (ε^(b+1))⁻¹ :=
    inv_anti₀ (pow_pos he.1 _) (pow_le_pow_of_le_one he.1.le he.2 (by omega))
  refine ⟨fun y => (hbase.1 y).trans (mul_le_mul_of_nonneg_right hle hD),
    fun y y' => (hbase.2 y y').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity)) (abs_nonneg _)),
    fun y y' => ?_⟩
  let k := lateGroupAt c ϑ z v q
  have hcomm (s : ℝ) :
      (lateGroupDensity c (k s).2 : ℂ) * lateGroupTerm c π t f (k s) =
        signedPhaseFactor c π t (lateGroupLabel (k s)) *
          ((lateGroupDensity c (k s).2 : ℂ) * f (k s)) := by
    unfold lateGroupTerm
    rw [mul_left_comm]
  have hs := hphase.2 y y'
  dsimp only at hs
  rw [hcomm y,hcomm y'] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  have hcoeff : D+(L+|t| * K*D) ≤ H*(D+L+|t| * D) := by
    calc
      _ = 1*(D+L) + K*(|t| * D) := by ring
      _ ≤ H*(D+L) + H*(|t| * D) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ (ε^b)⁻¹*(H*(D+L+|t| * D)) := mul_le_mul_of_nonneg_left hcoeff hP
    _ = ((ε^b)⁻¹*H)*(D+L+|t| * D) := by ring
    _ ≤ (ε^(b+1))⁻¹*(D+L+|t| * D) := by
      rw [pow_succ,mul_inv]
      have hHinv : H ≤ ε⁻¹ := by rwa [← one_div,le_div_iff₀ he.1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHinv hP) (by positivity)

end QG.Scalar.Scattering
