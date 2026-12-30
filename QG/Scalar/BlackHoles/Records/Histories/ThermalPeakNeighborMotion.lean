import QG.Scalar.BlackHoles.Records.Histories.ThermalPeakEntropy
import QG.Scalar.BlackHoles.Records.Histories.ThermalRoundDrift

/-! Short-interval motion of the actual numerical score and rounded capacity. -/

noncomputable section

open Filter Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {d : Mesh} {F : Barrier} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

private theorem neighbor_abs_mean_sq {Ω : Type} [Fintype Ω] (p X : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i * |X i|) ^ 2 ≤ (∑ i, p i) * ∑ i, p i * X i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i) * |X i|)
  simpa only [← mul_assoc, Real.mul_self_sqrt (hp _), mul_pow,
    Real.sq_sqrt (hp _), sq_abs] using h

private theorem neighbor_abs_sum {Ω : Type} [Fintype Ω] {ι : Type} (p : Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (I : Finset ι) (X : ι → Ω → ℝ) :
    (∑ π, p π * |∑ i ∈ I, X i π|) ≤ ∑ i ∈ I, ∑ π, p π * |X i π| := by
  calc
    _ ≤ ∑ π, p π * ∑ i ∈ I, |X i π| :=
      Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left
        (Finset.abs_sum_le_sum_abs _ _) (hp π)
    _ = _ := by simp only [Finset.mul_sum]; exact Finset.sum_comm

private theorem neighbor_orthogonal_sum_sq {Ω : Type} [Fintype Ω] {ι : Type}
    [DecidableEq ι] (p : Ω → ℝ) (I : Finset ι) (X : ι → Ω → ℝ)
    (hcross : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (∑ π, p π * (X i π * X j π)) = 0) :
    (∑ π, p π * (∑ i ∈ I, X i π) ^ 2) = ∑ i ∈ I, ∑ π, p π * X i π ^ 2 := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ π, p π * (X i π * X j π) := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun π _ => by ring
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp only [pow_two]
      · intro j hj hji
        exact hcross i hi j hj hji.symm

private theorem neighbor_centered_congr (A B : ℝ) (live : t.Port → ℕ → Prop)
    {r q : Fin t.rounds} (hrq : r < q) {π π' : Path t}
    (hp : ∀ j : t.Port, j.val < t.slots * q.val → π j = π' j) :
    thermalRoundCenteredProjection t A B live r Finset.univ π =
      thermalRoundCenteredProjection t A B live r Finset.univ π' := by
  unfold thermalRoundCenteredProjection
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : (thermalRoundPort t r i).val < t.slots * q.val := by
    rw [thermalRoundPort_val]
    have h := Nat.mul_le_mul_left t.slots (Nat.succ_le_of_lt hrq)
    rw [Nat.mul_succ] at h
    omega
  simp only [thermalRoundCenteredContact, prior_eq_of_prefix_agrees t
    (fun j hj => hp j (hj.trans hu)), hp _ hu]

/-- Chronological orthogonality over any selected completed rounds. -/
theorem thermalPeak_neighbor_centered_secondMoment (hR : 0 < R) (A B : ℝ)
    (live : t.Port → ℕ → Prop) (I : Finset (Fin t.rounds)) :
    (∑ π : Path t, probability t π *
      (∑ r ∈ I, thermalRoundCenteredProjection t A B live r Finset.univ π) ^ 2) =
      ∑ r ∈ I, ∑ π : Path t, probability t π *
        thermalRoundCenteredProjection t A B live r Finset.univ π ^ 2 := by
  let X (r : Fin t.rounds) := thermalRoundCenteredProjection t A B live r Finset.univ
  have hcross (r q : Fin t.rounds) (hrq : r < q) :
      (∑ π : Path t, probability t π * (X r π * X q π)) = 0 :=
    thermalRoundCenteredProjection_weighted_mean_zero t hR A B live q Finset.univ (X r)
      (fun _ _ hp => neighbor_centered_congr t A B live hrq hp)
  apply neighbor_orthogonal_sum_sq
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hcross i j h
  · change (∑ π, probability t π * (X i π * X j π)) = 0
    simpa only [mul_comm (X j _) (X i _)] using hcross j i h

private theorem neighbor_round_variance (d : Mesh) {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    ∃ C ≥ 0, ∀ᶠ R : ℝ in atTop, ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀),
      ∀ r : Fin t.rounds, (∑ π : Path t, probability t π *
        thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π ^ 2) ≤ C := by
  have hr := d.positive.2.2.2.2.2.1
  obtain ⟨C, hC, ρ, _, hsecond⟩ :=
    thermalRoundCenteredProjection_tail_bound d (mul_pos hr ha) A B
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max a⁻¹ (d.rate * a)⁻¹))] with R hR
  have hp : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  intro F s₀ t r
  have hLive (u : t.Port) (s : ℕ) (h : thermalRoundAbove t a u s) :
      s ≠ 0 ∧ ¬ exception t u s ∧ d.rate * a ≤ d.rate * massLevel d R s / R := by
    have hmass : a ≤ massLevel d R s / R := h
    have hne : s ≠ 0 := by
      intro hs
      have hn : massLevel d R s / R = 0 := by simp [hs, massLevel]
      linarith
    have h₁ : 1 ≤ massLevel d R s := by
      have hb : a⁻¹ ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
      have hb' : 1 ≤ a * R := by
        have hh := mul_le_mul_of_nonneg_left hb ha.le
        rw [mul_inv_cancel₀ ha.ne'] at hh
        exact hh
      exact hb'.trans ((le_div_iff₀ hp).mp hmass)
    have h₂ : 1 ≤ (d.rate * a) * R := by
      have hb : (d.rate * a)⁻¹ ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
      have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg hr.le ha.le)
      rwa [mul_inv_cancel₀ (mul_pos hr ha).ne'] at hh
    have he : ¬ exception t u s := by
      intro he
      have hrate : 1 ≤ d.rate * massLevel d R s :=
        h₂.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mp hmass) hr.le)
      have hd := he.2.2.2
      change ⌊Real.exp (d.rate * massLevel d R s ^ 2)⌋₊ = 1 at hd
      have hsq : 1 ≤ d.rate * massLevel d R s ^ 2 := by
        rw [pow_two, ← mul_assoc]
        exact hrate.trans (le_mul_of_one_le_right (zero_le_one.trans hrate) h₁)
      have htwo : (2 : ℝ) ≤ Real.exp (d.rate * massLevel d R s ^ 2) :=
        (by linarith [Real.add_one_le_exp (d.rate * massLevel d R s ^ 2)] :
          (2 : ℝ) ≤ Real.exp (d.rate * massLevel d R s ^ 2))
      have hfloor : 2 ≤ ⌊Real.exp (d.rate * massLevel d R s ^ 2)⌋₊ :=
        (Nat.le_floor_iff (Real.exp_nonneg _)).mpr (by exact_mod_cast htwo)
      omega
    exact ⟨hne, he, by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hmass hr.le⟩
  have h := hsecond t hp r 0 (thermalRoundAbove t a) hLive (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => rfl)
  simpa only [Finset.filter_true_of_mem (fun _ _ => Nat.zero_le _),
    pow_zero, one_mul, mul_one, path_probability_sum t hp] using h

/-- The expected absolute martingale error on any interval with at most
linearly many rounds is small after dividing by the radius. -/
theorem thermalPeak_eventually_neighbor_centered (d : Mesh) {a H ε : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (A B : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {F : Barrier} {s₀ : ℕ} (t : Schedule F d R s₀),
      ∀ I : Finset (Fin t.rounds), (I.card : ℝ) ≤ H * R →
        (∑ π : Path t, probability t π *
          |∑ r ∈ I, thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π|) / R ≤ ε := by
  obtain ⟨C, hC, hvar⟩ := neighbor_round_variance d ha A B
  filter_upwards [eventually_gt_atTop (0 : ℝ), hvar, eventually_ge_atTop (H * C / ε ^ 2)]
    with R hR hvar hlarge F s₀ t I hI
  let X : Path t → ℝ := fun π =>
    ∑ r ∈ I, thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π
  let p := probability t
  have hp := path_probability_nonneg t hR
  have hs : (∑ π, p π * |X π|) ^ 2 ≤ H * R * C := by
    have h := neighbor_abs_mean_sq p X hp
    rw [show (∑ π, p π) = 1 from path_probability_sum t hR, one_mul] at h
    refine h.trans ?_
    dsimp only [X, p]
    rw [thermalPeak_neighbor_centered_secondMoment t hR]
    calc
      _ ≤ ∑ _ ∈ I, C := Finset.sum_le_sum fun r _ => hvar t r
      _ = (I.card : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hI hC
  have hs' : (∑ π, p π * |X π|) ^ 2 ≤ (ε * R) ^ 2 := by
    have hh := (div_le_iff₀ (sq_pos_of_pos hε)).mp hlarge
    calc
      _ ≤ H * R * C := hs
      _ = (H * C) * R := by ring
      _ ≤ (R * ε ^ 2) * R := mul_le_mul_of_nonneg_right hh hR.le
      _ = _ := by ring
  apply (div_le_iff₀ hR).mpr
  exact (sq_le_sq₀ (Finset.sum_nonneg fun π _ => mul_nonneg (hp π) (abs_nonneg _))
    (mul_nonneg hε.le hR.le)).mp hs'

private theorem neighbor_dimension_rounding (d : Mesh) (R : ℝ) (s : ℕ) :
    |Real.log (D d R s : ℝ) - d.rate * massLevel d R s ^ 2| ≤ Real.log 2 := by
  let z := d.rate * massLevel d R s ^ 2
  let n := (D d R s : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr (dim_pos d R s)
  have hn₁ : 1 ≤ n := Nat.one_le_cast.mpr (dim_pos d R s)
  have hfloor : n = (⌊Real.exp z⌋₊ : ℝ) := rfl
  have hup : n ≤ Real.exp z := hfloor ▸ Nat.floor_le (Real.exp_nonneg _)
  have hlow : Real.exp z ≤ 2 * n := by
    have h := Nat.lt_floor_add_one (Real.exp z)
    rw [← hfloor] at h
    linarith
  change |Real.log n - z| ≤ _
  have hlogUp : Real.log n ≤ z := by simpa only [Real.log_exp] using Real.log_le_log hn hup
  have hlogLow : z ≤ Real.log 2 + Real.log n := by
    simpa only [Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn.ne'] using
      Real.log_le_log (Real.exp_pos z) hlow
  rw [abs_of_nonpos (sub_nonpos.mpr hlogUp)]
  linarith

private def neighbor_rounds (l h : ℕ) : Finset (Fin t.rounds) :=
  Finset.univ.filter fun r => l ≤ r.val ∧ r.val < h

private theorem neighbor_rounds_mem {l h : ℕ} {r : Fin t.rounds} :
    r ∈ neighbor_rounds t l h ↔ l ≤ r.val ∧ r.val < h := by
  simp [neighbor_rounds]

private theorem neighbor_rounds_sum {l h : ℕ} (hh : h ≤ t.rounds)
    (f : ℕ → ℝ) :
    (∑ r ∈ neighbor_rounds t l h, f r.val) = ∑ r ∈ Finset.Ico l h, f r := by
  refine Finset.sum_nbij Fin.val (fun r hr => Finset.mem_Ico.mpr ((neighbor_rounds_mem t).mp hr))
    (fun _ _ _ _ hi => Fin.ext hi) ?_ (fun _ _ => rfl)
  intro n hn
  have hn := Finset.mem_Ico.mp hn
  exact ⟨⟨n, hn.2.trans_le hh⟩, (neighbor_rounds_mem t).mpr hn, rfl⟩

private theorem neighbor_rounds_card {l h : ℕ} (hh : h ≤ t.rounds) :
    ((neighbor_rounds t l h).card : ℝ) = (↑(h - l) : ℝ) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] using
    neighbor_rounds_sum t hh (fun _ => 1)

private theorem neighbor_prefix_sum_rounds (f : t.Port → ℝ) {l h : ℕ}
    (hlh : l ≤ h) (hh : h ≤ t.rounds) :
    (∑ u : t.Port, if u.val < t.slots * h then f u else 0) -
      (∑ u : t.Port, if u.val < t.slots * l then f u else 0) =
        ∑ r ∈ neighbor_rounds t l h, ∑ i : Fin t.slots, f (thermalRoundPort t r i) := by
  let g (n : ℕ) : ℝ := if hn : n < t.slots * t.rounds then f ⟨n, hn⟩ else 0
  have hg (u : t.Port) : g u.val = f u := dite_eq_left u.isLt
  have he (r : ℕ) (hr : r ≤ t.rounds) :
      (∑ u : t.Port, if u.val < t.slots * r then f u else 0) =
        ∑ k ∈ Finset.range r, ∑ i : Fin t.slots, g (i.val + t.slots * k) := by
    simp_rw [← hg]
    rw [thermalPrefix_sum_rounds t g _ (Nat.mul_le_mul_left _ hr),
      Nat.mul_div_cancel_left _ t.nonempty, Nat.mul_mod_right, Finset.range_zero,
      Finset.sum_empty, add_zero]
  rw [he h hh, he l (hlh.trans hh), ← Finset.sum_Ico_eq_sub _ hlh, ← neighbor_rounds_sum t hh]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← thermalRoundPort_val, hg]

private def neighbor_level (π : Path t) (m : ℕ) : ℝ :=
  d.δ * (prior t π m : ℝ)

private def neighbor_mass (π : Path t) (m : ℕ) : ℝ :=
  massLevel d R (prior t π m) / R

private def neighbor_surprisal (π : Path t) (m : ℕ) : ℝ :=
  -Real.log (pathLaw t π m)

private def neighbor_capacity (π : Path t) (m : ℕ) : ℝ :=
  Real.log (D d R (prior t π m) : ℝ)

private theorem neighbor_mass_eq (hR : 0 < R) (π : Path t) (m : ℕ) :
    neighbor_mass t π m = neighbor_level t π m / R ^ 2 := by
  unfold neighbor_mass neighbor_level massLevel gap
  field_simp

private theorem neighbor_level_eq_sum (π : Path t) {m : ℕ} (hm : m ≤ t.slots * t.rounds)
    (hπ : probability t π ≠ 0) :
    neighbor_level t π m = d.δ * s₀ +
      ∑ u : t.Port, if u.val < m then contactLevelIncrement t d.δ u (prior t π u.val) (π u)
        else 0 := by
  rw [neighbor_level, stoppedContactSum_level_eq t d.δ 0 π hπ hm
    (fun _ _ => Nat.zero_le _)]
  congr 1
  rw [stoppedContactSum, contactMeanPrefix, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : u.val < m
  · simp only [hu, Nat.zero_le, and_self, ite_true, contactCentered, sub_add_cancel]
  · simp [hu]

private theorem neighbor_projected_increment (A B a : ℝ) (π : Path t)
    (hπ : probability t π ≠ 0) {l h : ℕ} (hlh : l ≤ h) (hh : h ≤ t.rounds)
    (habove : ∀ j ≤ t.slots * h, a ≤ neighbor_mass t π j) :
    A * (neighbor_level t π (t.slots * h) - neighbor_level t π (t.slots * l)) +
      B * (neighbor_surprisal t π (t.slots * h) - neighbor_surprisal t π (t.slots * l)) =
        ∑ r ∈ neighbor_rounds t l h, thermalRoundRawProjection t A B (thermalRoundAbove t a) r π := by
  rw [neighbor_level_eq_sum t π (Nat.mul_le_mul_left _ hh) hπ,
    neighbor_level_eq_sum t π (Nat.mul_le_mul_left _ (hlh.trans hh)) hπ, add_sub_add_left_eq_sub]
  simp only [neighbor_surprisal, pathLaw_neg_log_eq_contactSurprisal t π _ hπ]
  rw [neighbor_prefix_sum_rounds t _ hlh hh, neighbor_prefix_sum_rounds t _ hlh hh]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun i _ => ?_
  have hrh := ((neighbor_rounds_mem t).mp hr).2
  have hport : (thermalRoundPort t r i).val ≤ t.slots * h := by
    rw [thermalRoundPort_val]
    have hh' := Nat.mul_le_mul_left t.slots (Nat.succ_le_of_lt hrh)
    rw [Nat.mul_succ] at hh'
    omega
  have hlive : thermalRoundAbove t a (thermalRoundPort t r i)
      (prior t π (thermalRoundPort t r i).val) := habove _ hport
  simp only [hlive, ite_true, contactCovarianceIncrement]

private theorem neighbor_mass_nonneg (hR : 0 < R) (π : Path t) (m : ℕ) :
    0 ≤ neighbor_mass t π m := by
  rw [neighbor_mass_eq t hR]
  unfold neighbor_level
  have := d.positive.2.1
  positivity

private theorem neighbor_mass_le (hR : 0 < R) {M : ℝ}
    (hcap : massLevel d R s₀ / R ≤ M) (π : Path t) (m : ℕ) :
    neighbor_mass t π m ≤ M := by
  refine le_trans ?_ hcap
  unfold neighbor_mass massLevel gap
  have hδ := d.positive.2.1
  have hprior : prior t π m ≤ s₀ := by unfold prior; omega
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hprior) (div_nonneg hδ.le hR.le)) hR.le

private theorem neighbor_surprisal_bounds (hR : 0 < R) {π : Path t}
    (hπ : probability t π ≠ 0) {l h : ℕ} (hlh : l ≤ h) (hh : h ≤ t.slots * t.rounds) :
    0 ≤ neighbor_surprisal t π h - neighbor_surprisal t π l ∧
      neighbor_surprisal t π h - neighbor_surprisal t π l ≤ -Real.log (probability t π) := by
  have hpos (m : ℕ) : 0 < pathLaw t π m := by
    apply Finset.prod_pos
    intro u _
    by_cases hu : u.val < m
    · rw [ite_eq_left hu]
      exact lt_of_le_of_ne (contactLaw_nonneg t hR u _ _)
        (Ne.symm (Finset.prod_ne_zero_iff.mp hπ u (Finset.mem_univ _)))
    · rw [ite_eq_right hu]
      exact zero_lt_one
  have hle (u : t.Port) : contactLaw t u (prior t π u.val) (π u).val ≤ 1 := by
    rw [← contactLaw_sum t hR u (Nat.sub_le ..)]
    exact Finset.single_le_sum (fun (j : Fin (s₀ + 1)) _ => contactLaw_nonneg t hR u _ j.val) (Finset.mem_univ _)
  have hanti : Antitone (pathLaw t π) := by
    intro i j hij
    apply Finset.prod_le_prod₀
    · exact fun u _ => by split_ifs <;> first | positivity | exact contactLaw_nonneg t hR u _ _
    · intro u _
      by_cases hui : u.val < i
      · simp only [hui, hui.trans_le hij, ite_true, le_refl]
      · by_cases huj : u.val < j
        · simpa only [hui, huj, ite_false, ite_true] using hle u
        · simp only [hui, huj, ite_false, le_refl]
  have hs₀ : 0 ≤ neighbor_surprisal t π l := by
    apply neg_nonneg.mpr
    exact Real.log_nonpos (hpos _).le ((hanti (Nat.zero_le l)).trans (by simp [pathLaw]))
  refine ⟨sub_nonneg.mpr (neg_le_neg (Real.log_le_log (hpos h) (hanti hlh))), ?_⟩
  rw [← pathLaw_full t π]
  exact (sub_le_self _ hs₀).trans (neg_le_neg (Real.log_le_log (hpos _) (hanti hh)))

private theorem neighbor_abs_log_bad {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (p : Ω → ℝ) (hp : ∀ π, 0 ≤ p π) (hp₁ : ∑ π, p π = 1)
    (bad : Ω → Prop) (L : ℝ) :
    (∑ π, if bad π then p π * |Real.log (p π)| else 0) ≤
      (L + Real.log (Fintype.card Ω)) * (∑ π, if bad π then p π else 0) + Real.exp (-L) := by
  let n := (Fintype.card Ω : ℝ)
  let e := Real.exp (-L) / n
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have he : 0 < e := div_pos (Real.exp_pos _) hn
  calc
    _ ≤ ∑ π, ((L + Real.log n) * (if bad π then p π else 0) + e) := by
      refine Finset.sum_le_sum fun π _ => ?_
      by_cases hb : bad π
      · rw [ite_eq_left hb, ite_eq_left hb]
        by_cases hzero : p π = 0
        · simpa only [hzero, zero_mul, mul_zero, zero_add] using he.le
        · have hp' := lt_of_le_of_ne (hp π) (Ne.symm hzero)
          have hone : p π ≤ 1 := by
            rw [← hp₁]
            exact Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ π)
          have hlog := Real.log_le_sub_one_of_pos (div_pos he hp')
          rw [Real.log_div he.ne' hp'.ne', show Real.log e = -L - Real.log n by
            rw [show e = Real.exp (-L) / n from rfl,
              Real.log_div (Real.exp_ne_zero _) hn.ne', Real.log_exp]] at hlog
          have hm := mul_le_mul_of_nonneg_left hlog (hp π)
          simp only [mul_sub, show p π * (e / p π) = e by field_simp, mul_one] at hm
          rw [abs_of_nonpos (Real.log_nonpos (hp π) hone)]
          linarith only [hm, hp π]
      · simpa only [ite_eq_right hb, mul_zero, zero_add] using he.le
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      change (L + Real.log n) * _ + n * e = _
      rw [show n * e = Real.exp (-L) by dsimp only [e]; field_simp]

private theorem neighbor_alphabet_bound (hR : 1 ≤ R) {M B : ℝ}
    (hB : 0 ≤ B) (hcap : massLevel d R s₀ / R ≤ M) (hround : (t.rounds : ℝ) ≤ B * R ^ 2) :
    let P := (d.list.card : ℝ) / d.δ * B + 1
    let S := M / d.δ + 1
    (t.slots * t.rounds + 1 : ℝ) ≤ P * R ^ 4 ∧
      Real.log (Fintype.card (Path t)) ≤ P * S * R ^ 6 := by
  intro P S
  have hp := zero_lt_one.trans_le hR
  have hδ := d.positive.2.1
  have hs : (s₀ : ℝ) + 1 ≤ S * R ^ 2 := by
    have h : (s₀ : ℝ) * d.δ / R ^ 2 ≤ M := by
      convert hcap using 1
      unfold massLevel gap
      field_simp
    have hlevel : (s₀ : ℝ) ≤ M / d.δ * R ^ 2 := by
      have he := (div_le_iff₀ (sq_pos_of_pos hp)).mp h
      calc
        _ ≤ (M * R ^ 2) / d.δ := (le_div_iff₀ hδ).mpr he
        _ = _ := by ring
    exact (add_le_add hlevel (show 1 ≤ R ^ 2 from one_le_pow₀ hR)).trans_eq (by unfold S; ring)
  have hj : (jMax d R : ℝ) ≤ R ^ 2 / d.δ := by
    have hlog := Real.log_le_sub_one_of_pos hp
    exact (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_nonneg hR) (by linarith) _) hδ.le)
  have hslots : (t.slots : ℝ) ≤ (d.list.card : ℝ) / d.δ * R ^ 2 := by
    rw [thermalSlots_card t, Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg _)).trans_eq (by ring)
  have hports : (t.slots * t.rounds + 1 : ℝ) ≤ P * R ^ 4 := by
    have h := mul_le_mul hslots hround (Nat.cast_nonneg _) (by positivity)
    exact (add_le_add h (show 1 ≤ R ^ 4 from one_le_pow₀ hR)).trans_eq (by unfold P; ring)
  refine ⟨hports, ?_⟩
  change Real.log (Fintype.card (t.Port → Fin (s₀ + 1))) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Nat.cast_mul]
  have hlog : Real.log (↑(s₀ + 1) : ℝ) ≤ S * R ^ 2 := by
    push_cast
    exact ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)).trans hs
  exact (mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans hports) hlog
    (Real.log_nonneg (by exact_mod_cast Nat.succ_pos s₀)) (by unfold P; positivity)).trans_eq (by ring)

private def neighbor_bad (m : ℕ) (b ζ : ℝ) (π : Path t) : Prop :=
  ∃ j ≤ m, neighbor_mass t π j < b ∨
    ζ < |neighbor_mass t π j - t.flow (thermalPrefixDate t j)|

private theorem neighbor_tail_tendsto {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun R : ℝ => R ^ (2 * k) * Real.exp (-(c * R ^ 2))) atTop (𝓝 0) := by
  have htop : Tendsto (fun R : ℝ => c * R ^ 2) atTop atTop :=
    tendsto_const_mul_pow_atTop (by decide) hc
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp htop).div_const (c ^ k)
  have he : (fun R : ℝ => ((fun x => x ^ k * Real.exp (-x)) ∘
      (fun R => c * R ^ 2)) R / c ^ k) =
      fun R : ℝ => R ^ (2 * k) * Real.exp (-(c * R ^ 2)) := by
    funext R
    rw [Function.comp_apply, mul_pow, pow_mul]
    field_simp
  rw [he, zero_div] at h
  exact h

private theorem neighbor_eventually_tracking (d : Mesh) (F : Barrier) {M B b ζ ε : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) (hb : 0 < b) (hbθ : b < d.θ)
    (hζ : 0 < ζ) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ m ≤ t.slots * t.rounds, thermalPrefixDate t m ≤ t.endDate →
        (∑ π : Path t, if neighbor_bad t m b ζ π then
          probability t π * (R ^ 2 + |Real.log (probability t π)|) else 0) ≤ ε := by
  obtain ⟨E, W, K, ηmax, hE, _, hK, hηmax, hwindow⟩ :=
    thermalMassWindow_allPrefixes_uniform (F := F) hb hbθ hM hB
  have hθ := d.positive.2.2.2.1.1
  have hM₀ : 0 ≤ M := hθ.le.trans hM
  let η := min ηmax (ζ / (2 * (B * Real.exp W)))
  have hη : 0 < η := lt_min hηmax (by positivity)
  have hηsmall : η * (B * Real.exp W) ≤ ζ / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (B * Real.exp W) by positivity)).mp (min_le_right ηmax
      (ζ / (2 * (B * Real.exp W))))
    dsimp only [η]
    linarith only [show min ηmax (ζ / (2 * (B * Real.exp W))) * (2 * (B * Real.exp W)) =
      2 * (min ηmax (ζ / (2 * (B * Real.exp W))) * (B * Real.exp W)) by ring, h]
  have hscale : ∀ᶠ R : ℝ in atTop, E * Real.exp W ≤ (ζ / 2) * R ^ 2 :=
    (tendsto_const_mul_pow_atTop (by decide) (half_pos hζ)).eventually (eventually_ge_atTop _)
  let c := η ^ 2 * B / (4 * K)
  have hc : 0 < c := by unfold c; positivity
  let P := (d.list.card : ℝ) / d.δ * B + 1
  let S := M / d.δ + 1
  have hP : 0 ≤ P := by have := d.positive.2.1; unfold P; positivity
  have hS : 0 ≤ S := by have := d.positive.2.1; unfold S; positivity
  have hlim := ((neighbor_tail_tendsto hc 5).const_mul (2 * P * (2 + P * S))).add
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [mul_zero, zero_add] at hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ), hwindow, hscale,
    hlim.eventually (gt_mem_nhds hε)] with R hR hwindow hscale hsmall
  have hp := zero_lt_one.trans_le hR
  refine ⟨hR, ?_⟩
  intro s₀ t hcap hround m hm hdate
  have hmθ := (scheduleFlow_mem_massInterval t hcap (thermalPrefixDate_mem t hp le_rfl hdate)).1
  have hclose : (η * (B * R ^ 2) + E) * Real.exp W ≤ ζ * R ^ 2 := by
    have he := mul_le_mul_of_nonneg_right hηsmall (sq_nonneg R)
    linarith only [he, hscale, show (η * (B * R ^ 2) + E) * Real.exp W =
      (η * (B * Real.exp W)) * R ^ 2 + E * Real.exp W by ring]
  have hevent := hwindow t hcap hround hm hdate hmθ hη.le (min_le_left _ _)
  have hbad : pathEventWeight t (neighbor_bad t m b ζ) ≤
      (m + 1 : ℝ) * (2 * Real.exp (-(c * R ^ 2))) := by
    have heq : -(η ^ 2 * (B * R ^ 2) / (4 * K)) = -(c * R ^ 2) := by unfold c; ring
    rw [heq] at hevent
    refine (pathEventWeight_mono t hp ?_).trans hevent
    intro π _ hbad
    obtain ⟨j, hj, h⟩ := hbad
    refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, ?_⟩
    rcases h with hlo | hfar
    · left
      by_contra hn
      have hfloor := (thermalMassFloor_bounds d hb.le hp).1
      have hh : (thermalMassFloor d b R : ℝ) ≤ (prior t π j : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_not_gt hn)
      have hn' : massLevel d R (thermalMassFloor d b R) / R ≤ neighbor_mass t π j := by
        unfold neighbor_mass massLevel gap
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh
          (div_nonneg d.positive.2.1.le hp.le)) hp.le
      exact (not_lt_of_ge (hfloor.trans hn')) hlo
    · right
      refine hclose.trans_lt ?_
      have he : neighbor_mass t π j - t.flow (thermalPrefixDate t j) =
          (neighbor_level t π j - thermalPrefixReference t j) / R ^ 2 := by
        rw [neighbor_mass_eq t hp, thermalPrefixReference]
        field_simp
      rw [he, abs_div, abs_of_pos (sq_pos_of_pos hp)] at hfar
      exact (lt_div_iff₀ (sq_pos_of_pos hp)).mp hfar
  obtain ⟨hports, hcard⟩ := neighbor_alphabet_bound t hR hB.le hcap hround
  let p := probability t
  let bad := neighbor_bad t m b ζ
  have hmass : (∑ π, if bad π then p π else 0) ≤ P * R ^ 4 * (2 * Real.exp (-(c * R ^ 2))) :=
    hbad.trans (mul_le_mul_of_nonneg_right ((by exact_mod_cast Nat.succ_le_succ hm :
      (m : ℝ) + 1 ≤ (t.slots : ℝ) * t.rounds + 1).trans hports) (by positivity))
  have hlog := neighbor_abs_log_bad p (path_probability_nonneg t hp) (path_probability_sum t hp) bad R
  have hsum : (∑ π, if bad π then p π * (R ^ 2 + |Real.log (p π)|) else 0) ≤
      (R ^ 2 + R + Real.log (Fintype.card (Path t))) * (∑ π, if bad π then p π else 0) +
        Real.exp (-R) := by
    calc
      _ = R ^ 2 * (∑ π, if bad π then p π else 0) +
          ∑ π, if bad π then p π * |Real.log (p π)| else 0 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun π _ => by split_ifs <;> ring
      _ ≤ R ^ 2 * (∑ π, if bad π then p π else 0) +
          ((R + Real.log (Fintype.card (Path t))) * (∑ π, if bad π then p π else 0) + Real.exp (-R)) :=
        add_le_add le_rfl hlog
      _ = _ := by ring
  have hfactor : R ^ 2 + R + Real.log (Fintype.card (Path t)) ≤ (2 + P * S) * R ^ 6 := by
    have h₂ : R ^ 2 ≤ R ^ 6 := pow_le_pow_right₀ hR (by decide)
    have h₁ : R ≤ R ^ 6 := (by simpa only [pow_one] using pow_le_pow_right₀ hR (by decide : 1 ≤ 6))
    linarith only [h₂, h₁, hcard, show (2 + P * S) * R ^ 6 = 2 * R ^ 6 + P * S * R ^ 6 by ring]
  have hmass₀ : 0 ≤ ∑ π, if bad π then p π else 0 :=
    Finset.sum_nonneg fun π _ => by split_ifs <;> first | exact path_probability_nonneg t hp π | rfl
  refine hsum.trans ?_
  calc
    _ ≤ ((2 + P * S) * R ^ 6) * (P * R ^ 4 * (2 * Real.exp (-(c * R ^ 2)))) + Real.exp (-R) :=
      add_le_add (mul_le_mul hfactor hmass hmass₀ (by positivity)) le_rfl
    _ = (2 * P * (2 + P * S)) * (R ^ (2 * 5) * Real.exp (-(c * R ^ 2))) +
          Real.exp (-R) := by norm_num; ring
    _ ≤ ε := hsmall.le

private theorem neighbor_period_pos (d : Mesh) : 0 < τ₀ d := by
  have hv : 0 < d.v := by linarith [d.positive.2.2.2.2.1.1]
  exact div_pos (by positivity) (mul_pos hv d.positive.2.1)

private theorem neighbor_date_diff (l h : ℕ) :
    thermalPrefixDate t (t.slots * h) - thermalPrefixDate t (t.slots * l) =
      ((h : ℝ) - (l : ℝ)) * τ₀ d / R ^ 2 := by
  have hs : (t.slots : ℝ) ≠ 0 := (Nat.cast_pos.mpr t.nonempty).ne'
  unfold thermalPrefixDate
  push_cast
  field_simp
  ring

private theorem neighbor_rate_continuous (d : Mesh) (F : Barrier) (A B : ℝ) {b M : ℝ}
    (hb : 0 < b) : ContinuousOn (thermalRoundDriftReference d F A B) (Icc b M) := by
  unfold thermalRoundDriftReference
  apply ContinuousOn.add
  · exact continuousOn_const.mul (continuousOn_const.mul ((drift_continuousOn d F).mono
      (fun _ hx => hb.trans_le hx.1)))
  · exact continuousOn_const.mul (continuousOn_const.mul ((production_continuousOn d F).mono
      (fun _ hx => hb.trans_le hx.1)))

private theorem neighbor_round_drift_mask (hR : 0 < R) (b a A B : ℝ) (I : Finset (Fin t.rounds))
    (e : ℝ)
    (he : (∑ r : Fin t.rounds, ∑ π : Path t,
      (probability t π * (if b ≤ thermalRoundMass t r π 0 then 1 else 0)) *
        |thermalRoundDriftError t A B a r π|) / R ≤ e) :
    (∑ r ∈ I, ∑ π : Path t,
      (probability t π * (if b ≤ thermalRoundMass t r π 0 then 1 else 0)) *
        |thermalRoundDriftError t A B a r π|) / R ≤ e := by
  refine (div_le_div_of_nonneg_right ?_ hR.le).trans he
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro r _ _
  refine Finset.sum_nonneg fun π _ => mul_nonneg
    (mul_nonneg (path_probability_nonneg t hR π) ?_) (abs_nonneg _)
  split_ifs <;> norm_num

private theorem neighbor_round_error_good (hR : 0 < R)
    (A B a b ζ : ℝ) {l h : ℕ} (hlh : l ≤ h) (hh : h ≤ t.rounds)
    {x e : ℝ} (π : Path t) (hπ : probability t π ≠ 0)
    (hab : a ≤ b) (hgood : ¬neighbor_bad t (t.slots * h) b ζ π)
    (hclose : ∀ r ∈ neighbor_rounds t l h,
      |thermalRoundDriftReference d F A B (thermalRoundMass t r π 0) -
        thermalRoundDriftReference d F A B x| ≤ e) :
    let I := neighbor_rounds t l h
    let C := fun r : Fin t.rounds =>
      thermalRoundCenteredProjection t A B (thermalRoundAbove t a) r Finset.univ π
    let E := fun r : Fin t.rounds => (if b ≤ thermalRoundMass t r π 0 then 1 else 0) *
      |thermalRoundDriftError t A B a r π|
    |(A * (neighbor_level t π (t.slots * h) - neighbor_level t π (t.slots * l)) +
      B * (neighbor_surprisal t π (t.slots * h) - neighbor_surprisal t π (t.slots * l))) / R -
      ((I.card : ℝ) / R) * thermalRoundDriftReference d F A B x| ≤
        (|∑ r ∈ I, C r| + (∑ r ∈ I, E r) + (I.card : ℝ) * e) / R := by
  intro I C E
  have hm (j : ℕ) (hj : j ≤ t.slots * h) : b ≤ neighbor_mass t π j :=
    le_of_not_gt (fun hn => hgood ⟨j, hj, Or.inl hn⟩)
  rw [neighbor_projected_increment t A B a π hπ hlh hh
    (fun j hj => hab.trans (hm j hj))]
  rw [div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hR]
  apply div_le_div_of_nonneg_right _ hR.le
  have hmass (r : Fin t.rounds) (hr : r ∈ I) : b ≤ thermalRoundMass t r π 0 :=
    (by simpa only [thermalRoundMass, Nat.add_zero, neighbor_mass] using
      hm (t.slots * r.val) (Nat.mul_le_mul_left _ ((neighbor_rounds_mem t).mp hr).2.le))
  have hE (r : Fin t.rounds) (hr : r ∈ I) :
      |thermalRoundDriftError t A B a r π| = E r := by simp only [E, hmass r hr, ite_true, one_mul]
  let V := thermalRoundDriftReference d F A B
  have hraw : (∑ r ∈ I, thermalRoundRawProjection t A B (thermalRoundAbove t a) r π) -
      (I.card : ℝ) * V x = (∑ r ∈ I, C r) +
        ∑ r ∈ I, (thermalRoundDriftError t A B a r π + (V (thermalRoundMass t r π 0) - V x)) := by
    rw [← Finset.sum_add_distrib, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by
      rw [thermalRoundRawProjection_eq]
      dsimp only [C, thermalRoundDriftError, V]
      ring
  change |(∑ r ∈ I, _) - (I.card : ℝ) * V x| ≤ _
  rw [hraw]
  rw [add_assoc]
  apply (abs_add_le _ _).trans
  apply add_le_add le_rfl
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ r ∈ I, (E r + e) := Finset.sum_le_sum fun r hr =>
      (abs_add_le _ _).trans (add_le_add (hE r hr).le (hclose r hr))
    _ = (∑ r ∈ I, E r) + (I.card : ℝ) * e := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

private theorem neighbor_round_error_bad (hR : 1 ≤ R) {M H C : ℝ}
    (hcap : massLevel d R s₀ / R ≤ M) (hM : 0 ≤ M)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (A B a₀ : ℝ) (ha₀ : |a₀| ≤ C)
    (π : Path t) (hπ : probability t π ≠ 0) {l h : ℕ} (hlh : l ≤ h) (hh : h ≤ t.rounds)
    (hI : ((neighbor_rounds t l h).card : ℝ) ≤ H * R) :
    |(A * (neighbor_level t π (t.slots * h) - neighbor_level t π (t.slots * l)) +
      B * (neighbor_surprisal t π (t.slots * h) - neighbor_surprisal t π (t.slots * l))) / R -
      (((neighbor_rounds t l h).card : ℝ) / R) * a₀| ≤
      (|A| * M + |B| + H * C) * (R ^ 2 + |Real.log (probability t π)|) := by
  have hp := zero_lt_one.trans_le hR
  have hlev : |neighbor_level t π (t.slots * h) - neighbor_level t π (t.slots * l)| ≤ M * R ^ 2 := by
    have hh₀ := neighbor_mass_nonneg t hp π (t.slots * h)
    have hl₀ := neighbor_mass_nonneg t hp π (t.slots * l)
    have hh₁ := neighbor_mass_le t hp hcap π (t.slots * h)
    have hl₁ := neighbor_mass_le t hp hcap π (t.slots * l)
    simp only [neighbor_mass_eq t hp] at hh₀ hl₀ hh₁ hl₁
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [(le_div_iff₀ (sq_pos_of_pos hp)).mp hh₀,
        (div_le_iff₀ (sq_pos_of_pos hp)).mp hl₁]
    · linarith [(le_div_iff₀ (sq_pos_of_pos hp)).mp hl₀,
        (div_le_iff₀ (sq_pos_of_pos hp)).mp hh₁]
  obtain ⟨hs₀, hs⟩ := neighbor_surprisal_bounds t hp hπ (Nat.mul_le_mul_left _ hlh)
    (Nat.mul_le_mul_left _ hh)
  have hs' : |neighbor_surprisal t π (t.slots * h) - neighbor_surprisal t π (t.slots * l)| ≤
      |Real.log (probability t π)| :=
    (abs_of_nonneg hs₀).le.trans (hs.trans (neg_le_abs _))
  have habs :
      |A * (neighbor_level t π (t.slots * h) - neighbor_level t π (t.slots * l)) +
        B * (neighbor_surprisal t π (t.slots * h) - neighbor_surprisal t π (t.slots * l))| ≤
      |A| * (M * R ^ 2) + |B| * |Real.log (probability t π)| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hlev (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hs' (abs_nonneg _))
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul, abs_div, abs_of_pos hp, abs_of_nonneg
    (show (0 : ℝ) ≤ (neighbor_rounds t l h).card from Nat.cast_nonneg _)]
  have hx : |A| * M * R ^ 2 + |B| * |Real.log (probability t π)| ≤
      (|A| * M + |B|) * (R ^ 2 + |Real.log (probability t π)|) := by
    nlinarith only [mul_nonneg (mul_nonneg (abs_nonneg A) hM) (abs_nonneg (Real.log (probability t π))),
      mul_nonneg (abs_nonneg B) (sq_nonneg R)]
  have hy : H * C ≤ H * C * (R ^ 2 + |Real.log (probability t π)|) :=
    le_mul_of_one_le_right (mul_nonneg hH hC)
      ((show 1 ≤ R ^ 2 from one_le_pow₀ hR).trans (le_add_of_nonneg_right (abs_nonneg _)))
  calc
    _ ≤ (|A| * (M * R ^ 2) + |B| * |Real.log (probability t π)|) + H * C := by
      refine add_le_add ((div_le_self (abs_nonneg _) hR).trans habs) ?_
      exact mul_le_mul ((div_le_iff₀ hp).mpr hI) ha₀ (abs_nonneg _) hH
    _ ≤ _ := by
      rw [show |A| * (M * R ^ 2) = |A| * M * R ^ 2 by ring, add_mul]
      exact add_le_add hx hy

set_option maxHeartbeats 1000000 in
private theorem neighbor_eventually_projected (d : Mesh) (F : Barrier) {M B H ε : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) (hH : 0 ≤ H) (hε : 0 < ε) (A T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ {l k h : ℕ}, l ≤ k → k ≤ h → h ≤ t.rounds →
      thermalPrefixDate t (t.slots * h) ≤ t.endDate →
      ((neighbor_rounds t l h).card : ℝ) ≤ H * R →
      let x := t.flow (thermalPrefixDate t (t.slots * k))
      (∑ π : Path t, probability t π *
        |(A * (neighbor_level t π (t.slots * h) - neighbor_level t π (t.slots * l)) +
          T * (neighbor_surprisal t π (t.slots * h) - neighbor_surprisal t π (t.slots * l))) / R -
          (((neighbor_rounds t l h).card : ℝ) / R) * thermalRoundDriftReference d F A T x|) ≤ ε := by
  have hθ := d.positive.2.2.2.1.1
  let a := d.θ / 4
  let b := d.θ / 2
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := half_pos hθ
  have hab : a < b := by unfold a b; linarith
  have hbθ : b < d.θ := by unfold b; linarith
  have hM₀ := hθ.le.trans hM
  let V := thermalRoundDriftReference d F A T
  let e := ε / (4 * (H + 1))
  have he : 0 < e := by unfold e; positivity
  have hcont := neighbor_rate_continuous d F A T (M := M) hb
  obtain ⟨δ, hδ, hmod⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hcont) e he
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc b M).Nonempty from ⟨b, le_rfl, hbθ.le.trans hM⟩) hcont.abs
  let C := |V x₀|
  have hC : 0 ≤ C := abs_nonneg _
  have hV (x : ℝ) (hx : x ∈ Icc b M) : |V x| ≤ C := hmax hx
  let U := |A| * M + |T| + H * C
  have hU : 0 ≤ U := by unfold U; positivity
  let εbad := ε / (4 * (U + 1))
  have hεbad : 0 < εbad := by unfold εbad; positivity
  obtain ⟨G, hG, hflow⟩ := scheduleFlow_uniform_bound (F := F) hM
  have hstep : ∀ᶠ R : ℝ in atTop, G * (H * τ₀ d) / R < δ / 2 := by
    have hd : Tendsto (fun R : ℝ => G * (H * τ₀ d) / R) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using
        tendsto_inv_atTop_zero.const_mul (G * (H * τ₀ d))
    exact hd.eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hstep,
    thermalPeak_eventually_neighbor_centered d ha (show 0 < ε / 4 by positivity) A T,
    thermalRoundDriftError_accumulated_sublinear d F (H := B) ha hab (hbθ.le.trans hM)
      (show 0 < ε / 4 by positivity) A T,
    neighbor_eventually_tracking d F hM hB hb hbθ (half_pos hδ) hεbad]
    with R hR hstep hcenter ⟨_, hdrift⟩ ⟨_, htrack⟩
  have hp := zero_lt_one.trans_le hR
  intro s₀ t hcap hround l k h hlk hkh hh hdate hlen x
  let I := neighbor_rounds t l h
  let p := probability t
  let bad := neighbor_bad t (t.slots * h) b (δ / 2)
  let w (r : Fin t.rounds) (π : Path t) : ℝ := if b ≤ thermalRoundMass t r π 0 then 1 else 0
  let X (π : Path t) := ∑ r ∈ I,
    thermalRoundCenteredProjection t A T (thermalRoundAbove t a) r Finset.univ π
  let Y (π : Path t) := ∑ r ∈ I, w r π * |thermalRoundDriftError t A T a r π|
  let Z (π : Path t) := if bad π then R ^ 2 + |Real.log (probability t π)| else 0
  have hw (r : Fin t.rounds) (π : Path t) : w r π ∈ Icc (0 : ℝ) 1 := by
    unfold w
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hwpre (r : Fin t.rounds) (π π' : Path t)
      (hj : ∀ j : t.Port, j.val < t.slots * r.val → π j = π' j) : w r π = w r π' := by
    unfold w
    refine if_congr ?_ rfl rfl
    rw [thermalRoundMass, thermalRoundMass, Nat.add_zero, prior_eq_of_prefix_agrees t hj]
  have hwband (r : Fin t.rounds) (π : Path t) (hwne : w r π ≠ 0) :
      thermalRoundMass t r π 0 ∈ Icc b M := by
    have hlow : b ≤ thermalRoundMass t r π 0 := by by_contra hn; exact hwne (ite_eq_right hn)
    exact ⟨hlow, by simpa only [thermalRoundMass, Nat.add_zero, neighbor_mass] using
      neighbor_mass_le t hp hcap π (t.slots * r.val)⟩
  have hd := neighbor_round_drift_mask t hp b a A T I (ε / 4)
    (hdrift t hcap hround w hw hwpre hwband)
  have hY : (∑ π, p π * Y π) / R ≤ ε / 4 := by
    simpa only [Y, Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := I), ← mul_assoc] using hd
  have hxdate := thermalPrefixDate_mem t hp (Nat.mul_le_mul_left _ hkh) hdate
  have hxband : x ∈ Icc b M := ⟨hbθ.le.trans (scheduleFlow_mem_massInterval t hcap hxdate).1,
    (scheduleFlow_mem_massInterval t hcap hxdate).2⟩
  have hnear (r : Fin t.rounds) (hr : r ∈ I) :
      |t.flow (thermalPrefixDate t (t.slots * r.val)) - x| < δ / 2 := by
    have hri := (neighbor_rounds_mem t).mp hr
    have hrd := thermalPrefixDate_mem t hp (Nat.mul_le_mul_left _ hri.2.le) hdate
    have hhspan : ((h : ℝ) - (l : ℝ)) ≤ H * R := by
      rwa [neighbor_rounds_card t hh, Nat.cast_sub (hlk.trans hkh)] at hlen
    have habs : |(r.val : ℝ) - (k : ℝ)| ≤ (h : ℝ) - (l : ℝ) := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have hrlo : (l : ℝ) ≤ r.val := by exact_mod_cast hri.1
        have hkhi : (k : ℝ) ≤ h := by exact_mod_cast hkh
        linarith
      · have hrhi : (r.val : ℝ) ≤ h := by exact_mod_cast hri.2.le
        have hklo : (l : ℝ) ≤ k := by exact_mod_cast hlk
        linarith
    refine (scheduleFlow_abs_sub_le t hcap hflow hxdate hrd).trans_lt ?_
    rw [neighbor_date_diff t, abs_div, abs_mul, abs_of_pos (neighbor_period_pos d),
      abs_of_nonneg (sq_nonneg R)]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (habs.trans hhspan) (neighbor_period_pos d).le) (sq_nonneg R))
      hG.le).trans_lt ?_
    convert hstep using 1
    field_simp
  have hclose (π : Path t) (hgood : ¬bad π) (r : Fin t.rounds) (hr : r ∈ I) :
      |V (thermalRoundMass t r π 0) - V x| ≤ e := by
    have hri := (neighbor_rounds_mem t).mp hr
    have hj := Nat.mul_le_mul_left t.slots hri.2.le
    have hbad₀ : b ≤ neighbor_mass t π (t.slots * r.val) :=
      le_of_not_gt (fun hn => hgood ⟨_, hj, Or.inl hn⟩)
    have hbad₁ : |neighbor_mass t π (t.slots * r.val) -
        t.flow (thermalPrefixDate t (t.slots * r.val))| ≤ δ / 2 :=
      le_of_not_gt (fun hn => hgood ⟨_, hj, Or.inr hn⟩)
    have hband : neighbor_mass t π (t.slots * r.val) ∈ Icc b M :=
      ⟨hbad₀, neighbor_mass_le t hp hcap π _⟩
    have hn : dist (neighbor_mass t π (t.slots * r.val)) x < δ := by
      rw [Real.dist_eq]
      calc
        _ ≤ |neighbor_mass t π (t.slots * r.val) - t.flow (thermalPrefixDate t (t.slots * r.val))| +
          |t.flow (thermalPrefixDate t (t.slots * r.val)) - x| := abs_sub_le _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add_of_le_of_lt hbad₁ (hnear r hr)
        _ = δ := by ring
    have hmod' := (hmod _ hband _ hxband hn).le
    rw [Real.dist_eq] at hmod'
    simpa only [thermalRoundMass, Nat.add_zero, neighbor_mass] using hmod'
  have hZ : (∑ π, p π * Z π) ≤ εbad := by
    simpa only [Z, p, mul_ite, mul_zero] using
      htrack t hcap hround _ (Nat.mul_le_mul_left _ hh) hdate
  have hbound :
      (∑ π : Path t, p π *
        |(A * (neighbor_level t π (t.slots * h) - neighbor_level t π (t.slots * l)) +
          T * (neighbor_surprisal t π (t.slots * h) - neighbor_surprisal t π (t.slots * l))) / R -
          ((I.card : ℝ) / R) * V x|) ≤
      (∑ π, p π * ((|X π| + Y π + (I.card : ℝ) * e) / R + U * Z π)) := by
    refine Finset.sum_le_sum fun π _ => ?_
    by_cases hpzero : p π = 0
    · simp only [hpzero, zero_mul, le_refl]
    · apply mul_le_mul_of_nonneg_left _ (path_probability_nonneg t hp π)
      by_cases hbπ : bad π
      · rw [show Z π = R ^ 2 + |Real.log (probability t π)| from ite_eq_left hbπ]
        refine (neighbor_round_error_bad t hR hcap hM₀ hH hC A T (V x) (hV x hxband) π
          hpzero (hlk.trans hkh) hh hlen).trans (le_add_of_nonneg_left ?_)
        have hY₀ : 0 ≤ Y π := Finset.sum_nonneg fun r _ =>
          mul_nonneg (hw r π).1 (abs_nonneg _)
        exact div_nonneg (add_nonneg (add_nonneg (abs_nonneg _) hY₀)
          (mul_nonneg (Nat.cast_nonneg _) he.le)) hp.le
      · rw [show Z π = 0 from ite_eq_right hbπ, mul_zero, add_zero]
        exact neighbor_round_error_good t hp A T a b (δ / 2) (hlk.trans hkh) hh π
          hpzero hab.le hbπ (hclose π hbπ)
  refine hbound.trans ?_
  have hX : (∑ π, p π * |X π|) / R ≤ ε / 4 := hcenter t I hlen
  have hI : (I.card : ℝ) / R ≤ H := (div_le_iff₀ hp).mpr hlen
  have heH : H * e ≤ ε / 4 := by
    dsimp only [e]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 4 * (H + 1) by positivity)).mpr
    linarith [hε]
  have hUbad : U * εbad ≤ ε / 4 := by
    dsimp only [εbad]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 4 * (U + 1) by positivity)).mpr
    linarith [hε]
  have heq :
      (∑ π, p π * ((|X π| + Y π + (I.card : ℝ) * e) / R + U * Z π)) =
        (∑ π, p π * |X π|) / R + (∑ π, p π * Y π) / R + (I.card : ℝ) / R * e +
          U * (∑ π, p π * Z π) := by
    simp only [add_div, mul_add, Finset.sum_add_distrib, Finset.sum_div, mul_div_assoc]
    rw [show (∑ π, p π * ((I.card : ℝ) * (e / R))) = (I.card : ℝ) / R * e by
      rw [← Finset.sum_mul, show (∑ π, p π) = 1 from path_probability_sum t hp, one_mul]
      ring]
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun π _ => by ring
  rw [heq]
  linarith only [hX, hY, (mul_le_mul_of_nonneg_right hI he.le).trans heH,
    (mul_le_mul_of_nonneg_left hZ hU).trans hUbad]

private theorem neighbor_rounded_offset (hR : 0 < R) (l h : ℕ) (u : ℝ)
    (hd : |thermalPrefixDate t (t.slots * h) - thermalPrefixDate t (t.slots * l) - u / R| ≤
      τ₀ d / R ^ 2) :
    |((h : ℝ) - l) / R - u / τ₀ d| ≤ 1 / R := by
  have hτ := neighbor_period_pos d
  rw [neighbor_date_diff t] at hd
  have he : ((h : ℝ) - l) * τ₀ d / R ^ 2 - u / R =
      (((h : ℝ) - l) / R - u / τ₀ d) * (τ₀ d / R) := by
    field_simp
  rw [he, abs_mul, abs_of_pos (div_pos hτ hR)] at hd
  apply le_of_mul_le_mul_right _ (div_pos hτ hR)
  exact hd.trans_eq (by field_simp)

private theorem neighbor_eventually_signed_projected (d : Mesh) (F : Barrier) {M B U ε : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) (hU : 0 ≤ U) (hε : 0 < ε) (A T : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ c n : ℕ, c ≤ t.rounds → n ≤ t.rounds →
      thermalPrefixDate t (t.slots * c) ≤ t.endDate →
      thermalPrefixDate t (t.slots * n) ≤ t.endDate →
      ∀ u : ℝ, |u| ≤ U →
      |thermalPrefixDate t (t.slots * n) - thermalPrefixDate t (t.slots * c) - u / R| ≤
        τ₀ d / R ^ 2 →
      let x := t.flow (thermalPrefixDate t (t.slots * c))
      (∑ π : Path t, probability t π *
        |(A * (neighbor_level t π (t.slots * n) - neighbor_level t π (t.slots * c)) +
          T * (neighbor_surprisal t π (t.slots * n) - neighbor_surprisal t π (t.slots * c))) / R -
          (u / τ₀ d) * thermalRoundDriftReference d F A T x|) ≤ ε := by
  have hτ := neighbor_period_pos d
  let H := U / τ₀ d + 1
  have hH : 0 ≤ H := by unfold H; positivity
  have hθ := d.positive.2.2.2.1.1
  let V := thermalRoundDriftReference d F A T
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc d.θ M).Nonempty from ⟨d.θ, le_rfl, hM⟩)
    (neighbor_rate_continuous d F A T hθ).abs
  let C := |V x₀|
  have hC : 0 ≤ C := abs_nonneg _
  have hV (x : ℝ) (hx : x ∈ Icc d.θ M) : |V x| ≤ C := hmax hx
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C / (ε / 2)),
    neighbor_eventually_projected d F hM hB hH (half_pos hε) A T]
    with R hR hCsize hproj
  have hp := zero_lt_one.trans_le hR
  intro s₀ t hcap hround c n hc hn hdc hdn u hu hoff x
  let q := ((n : ℝ) - (c : ℝ)) / R
  have hq : |q - u / τ₀ d| ≤ 1 / R := neighbor_rounded_offset t hp c n u hoff
  have hqH : |q| ≤ H := by
    calc
      _ ≤ |q - u / τ₀ d| + |u / τ₀ d| := by
        simpa only [sub_add_cancel] using abs_add_le (q - u / τ₀ d) (u / τ₀ d)
      _ ≤ 1 / R + U / τ₀ d := by
        rw [abs_div, abs_of_pos hτ]
        exact add_le_add hq (div_le_div_of_nonneg_right hu hτ.le)
      _ ≤ H := by
        have hh : 1 / R ≤ 1 := (div_le_iff₀ hp).mpr (by simpa only [one_mul] using hR)
        unfold H
        linarith
  have hx := scheduleFlow_mem_massInterval t hcap (thermalPrefixDate_mem t hp le_rfl hdc)
  have hrounding : |q * V x - (u / τ₀ d) * V x| ≤ ε / 2 := by
    rw [← sub_mul, abs_mul]
    calc
      _ ≤ (1 / R) * C := mul_le_mul hq (hV x hx) (abs_nonneg _) (by positivity)
      _ = C / R := by ring
      _ ≤ ε / 2 := (div_le_iff₀ hp).mpr
        (by simpa only [mul_comm] using (div_le_iff₀ (half_pos hε)).mp hCsize)
  let inc (π : Path t) :=
    (A * (neighbor_level t π (t.slots * n) - neighbor_level t π (t.slots * c)) +
      T * (neighbor_surprisal t π (t.slots * n) - neighbor_surprisal t π (t.slots * c))) / R
  have hcut : (∑ π : Path t, probability t π * |inc π - q * V x|) ≤ ε / 2 := by
    rcases le_total c n with hcn | hnc
    · have hq' : ((neighbor_rounds t c n).card : ℝ) / R = q := by
        rw [neighbor_rounds_card t hn, Nat.cast_sub hcn]
      have hlen : ((neighbor_rounds t c n).card : ℝ) ≤ H * R := by
        apply (div_le_iff₀ hp).mp
        rw [hq']
        exact (le_abs_self q).trans hqH
      have h := hproj t hcap hround (l := c) (k := c) (h := n) le_rfl hcn hn hdn hlen
      rwa [hq'] at h
    · have hq' : ((neighbor_rounds t n c).card : ℝ) / R = -q := by
        rw [neighbor_rounds_card t hc, Nat.cast_sub hnc]
        unfold q
        ring
      have hqneg : q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hnc)) hp.le
      have hlen : ((neighbor_rounds t n c).card : ℝ) ≤ H * R := by
        apply (div_le_iff₀ hp).mp
        rwa [hq', ← abs_of_nonpos hqneg]
      have h := hproj t hcap hround (l := n) (k := c) (h := c) hnc le_rfl hc hdc hlen
      rw [hq'] at h
      refine le_trans ?_ h
      refine Finset.sum_le_sum fun π _ => ?_
      apply mul_le_mul_of_nonneg_left _ (path_probability_nonneg t hp π)
      have heq : -(inc π - q * V x) =
          (A * (neighbor_level t π (t.slots * c) - neighbor_level t π (t.slots * n)) +
            T * (neighbor_surprisal t π (t.slots * c) - neighbor_surprisal t π (t.slots * n))) /
            R - -q * V x := by
        unfold inc
        ring
      exact le_of_eq ((abs_neg (inc π - q * V x)).symm.trans (congrArg abs heq))
  calc
    _ ≤ ∑ π : Path t, probability t π * (|inc π - q * V x| + ε / 2) := by
      refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_
        (path_probability_nonneg t hp π)
      exact (abs_sub_le _ (q * V x) _).trans (add_le_add le_rfl hrounding)
    _ ≤ ε := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, path_probability_sum t hp, one_mul]
      linarith

private theorem neighbor_eventually_mass_close (d : Mesh) (F : Barrier) {M B ε : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ m ≤ t.slots * t.rounds, thermalPrefixDate t m ≤ t.endDate →
        (∑ π : Path t, probability t π *
          |neighbor_mass t π m - t.flow (thermalPrefixDate t m)|) ≤ ε := by
  have hθ := d.positive.2.2.2.1.1
  have hM₀ := hθ.le.trans hM
  let η := ε / (2 * (M + 1))
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [neighbor_eventually_tracking d F hM hB (half_pos hθ)
    (show d.θ / 2 < d.θ by linarith) (half_pos hε) hη] with R ⟨hR, htrack⟩
  intro s₀ t hcap hround m hm hdate
  have hp := zero_lt_one.trans_le hR
  let x := t.flow (thermalPrefixDate t m)
  let bad := neighbor_bad t m (d.θ / 2) (ε / 2)
  let Z (π : Path t) := if bad π then
    probability t π * (R ^ 2 + |Real.log (probability t π)|) else 0
  have hx := scheduleFlow_mem_massInterval t hcap (thermalPrefixDate_mem t hp le_rfl hdate)
  have hZ : (∑ π, Z π) ≤ η := htrack t hcap hround m hm hdate
  have hηM : M * η ≤ ε / 2 := by
    unfold η
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2 * (M + 1) by positivity)).mpr
    linarith only [hε]
  calc
    _ ≤ ∑ π : Path t, (probability t π * (ε / 2) + M * Z π) := by
      refine Finset.sum_le_sum fun π _ => ?_
      have hp₀ := path_probability_nonneg t hp π
      by_cases hb : bad π
      · have hbound : |neighbor_mass t π m - x| ≤ M := by
          exact abs_le.mpr ⟨by linarith only [neighbor_mass_nonneg t hp π m, hx.2],
            by linarith only [neighbor_mass_le t hp hcap π m, hθ.le.trans hx.1]⟩
        have hcost : 1 ≤ R ^ 2 + |Real.log (probability t π)| :=
          (show 1 ≤ R ^ 2 from one_le_pow₀ hR).trans (le_add_of_nonneg_right (abs_nonneg _))
        have hcost' := le_mul_of_one_le_right (mul_nonneg hp₀ hM₀) hcost
        rw [show Z π = probability t π * (R ^ 2 + |Real.log (probability t π)|) from ite_eq_left hb,
          ← mul_assoc, mul_comm M (probability t π)]
        exact (mul_le_mul_of_nonneg_left hbound hp₀).trans (hcost'.trans
          (le_add_of_nonneg_left (mul_nonneg hp₀ (half_pos hε).le)))
      · rw [show Z π = 0 from ite_eq_right hb, mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left (le_of_not_gt (fun hn => hb ⟨m, le_rfl, Or.inr hn⟩)) hp₀
    _ ≤ ε := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, path_probability_sum t hp, one_mul, ← Finset.mul_sum]
      linarith only [(mul_le_mul_of_nonneg_left hZ hM₀).trans hηM]

private theorem neighbor_capacity_error (hR : 0 < R) {M x f u : ℝ}
    (hcap : massLevel d R s₀ / R ≤ M) (c n : ℕ) (π : Path t) :
    |(neighbor_capacity t π n - neighbor_capacity t π c) / R + 2 * d.rate * x * f * u| ≤
      2 * Real.log 2 / R + (2 * d.rate * M) *
        |(neighbor_level t π n - neighbor_level t π c) / R + f * u| +
      d.rate * |f * u| * (|neighbor_mass t π n - x| + |neighbor_mass t π c - x|) := by
  let m₀ := neighbor_mass t π c
  let m₁ := neighbor_mass t π n
  let z := (neighbor_level t π n - neighbor_level t π c) / R
  let Q (j : ℕ) := d.rate * massLevel d R (prior t π j) ^ 2
  have hr := d.positive.2.2.2.2.2.1.le
  have hQ : (Q n - Q c) / R = d.rate * (m₁ + m₀) * z := by
    have hm (j : ℕ) : massLevel d R (prior t π j) = neighbor_mass t π j * R := by
      unfold neighbor_mass
      field_simp
    have hz : z = (m₁ - m₀) * R := by
      unfold z m₁ m₀
      simp only [neighbor_mass_eq t hR]
      field_simp
    rw [hz]
    simp only [Q, hm, m₁, m₀]
    field_simp
    ring
  have herr : |(neighbor_capacity t π n - neighbor_capacity t π c) / R - (Q n - Q c) / R| ≤
      2 * Real.log 2 / R := by
    rw [← sub_div, abs_div, abs_of_pos hR]
    apply div_le_div_of_nonneg_right _ hR.le
    rw [show neighbor_capacity t π n - neighbor_capacity t π c - (Q n - Q c) =
      (neighbor_capacity t π n - Q n) - (neighbor_capacity t π c - Q c) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add (neighbor_dimension_rounding d R (prior t π n))
      (neighbor_dimension_rounding d R (prior t π c)))
  have hmasssum : 0 ≤ m₁ + m₀ ∧ m₁ + m₀ ≤ 2 * M := by
    exact ⟨add_nonneg (neighbor_mass_nonneg t hR π n) (neighbor_mass_nonneg t hR π c),
      (add_le_add (neighbor_mass_le t hR hcap π n) (neighbor_mass_le t hR hcap π c)).trans_eq
        (by ring)⟩
  have hlin :
      |(Q n - Q c) / R + 2 * d.rate * x * f * u| ≤
      (2 * d.rate * M) * |z + f * u| +
        d.rate * |f * u| * (|m₁ - x| + |m₀ - x|) := by
    rw [hQ, show d.rate * (m₁ + m₀) * z + 2 * d.rate * x * f * u =
      d.rate * (m₁ + m₀) * (z + f * u) - d.rate * (f * u) * ((m₁ - x) + (m₀ - x)) by ring]
    refine (abs_sub _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg hr, abs_of_nonneg hmasssum.1]
    exact add_le_add
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hmasssum.2 hr).trans_eq (by ring)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (abs_add_le _ _)
        (mul_nonneg hr (mul_nonneg (abs_nonneg f) (abs_nonneg u))))
  calc
    _ ≤ |(neighbor_capacity t π n - neighbor_capacity t π c) / R - (Q n - Q c) / R| +
        |(Q n - Q c) / R + 2 * d.rate * x * f * u| := by
      simpa only [sub_neg_eq_add] using abs_sub_le
        ((neighbor_capacity t π n - neighbor_capacity t π c) / R)
        ((Q n - Q c) / R) (-(2 * d.rate * x * f * u))
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add herr hlin

set_option maxHeartbeats 1200000 in
/-- Uniformly over feasible completed-round cuts, bounded signed offsets
rounded by at most one period have the frozen capacity and same-path score
increments on the fluctuation scale. The capacity uses the actual integer
dimension at each prefix. -/
theorem thermalPeak_eventually_neighbor_motion {d : Mesh} {F : Barrier} {M B U ε : ℝ}
    (hM : d.θ ≤ M) (hB : 0 < B) (hU : 0 ≤ U) (hε : 0 < ε) :
    ∀ᶠ R : ℝ in atTop, ∀ {s₀ : ℕ} (t : Schedule F d R s₀),
      massLevel d R s₀ / R ≤ M → (t.rounds : ℝ) ≤ B * R ^ 2 →
      ∀ c n : ℕ, c ≤ t.rounds → n ≤ t.rounds →
      thermalPrefixDate t (t.slots * c) ≤ t.endDate →
      thermalPrefixDate t (t.slots * n) ≤ t.endDate →
      ∀ u : ℝ, |u| ≤ U →
      |thermalPrefixDate t (t.slots * n) - thermalPrefixDate t (t.slots * c) - u / R| ≤
        τ₀ d / R ^ 2 →
      let x := t.flow (thermalPrefixDate t (t.slots * c))
      let a := 2 * d.rate * x * drift d F x
      let b := production d F x
      |(thermalPeakMeanCapacity t (t.slots * n) - thermalPeakMeanCapacity t (t.slots * c)) / R +
        a * u| ≤ ε ∧
      thermalPeakScoreShiftError t (t.slots * c) (t.slots * n) ((a + b) * u) ≤ ε := by
  have hθ := d.positive.2.2.2.1.1
  have hM₀ := hθ.le.trans hM
  have hτ := neighbor_period_pos d
  have hr := d.positive.2.2.2.2.2.1
  obtain ⟨G, hG, hflow⟩ := scheduleFlow_uniform_bound (F := F) hM
  let T := 2 * d.rate * M
  let C := d.rate * G * U
  have hT : 0 ≤ T := by unfold T; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  let e := ε / (16 * (1 + T + C))
  have he : 0 < e := by unfold e; positivity
  have heT : T * e ≤ ε / 16 := by
    unfold e
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 16 * (1 + T + C) by positivity)).mpr
    nlinarith only [hε, mul_nonneg hε.le hC]
  have heC : C * e ≤ ε / 16 := by
    unfold e
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 16 * (1 + T + C) by positivity)).mpr
    nlinarith only [hε, mul_nonneg hε.le hT]
  have hvan (K v : ℝ) (hv : 0 < v) : ∀ᶠ R : ℝ in atTop, K / R ≤ v := by
    have h : Tendsto (fun R : ℝ => K / R) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_inv_atTop_zero.const_mul K
    exact h.eventually (ge_mem_nhds hv)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hvan (2 * Real.log 2) (ε / 8) (by positivity),
    hvan (G * (U + τ₀ d)) e he, neighbor_eventually_mass_close d F hM hB he,
    neighbor_eventually_signed_projected d F hM hB hU he 1 0,
    neighbor_eventually_signed_projected d F hM hB hU (half_pos hε) 0 1]
    with R hR hrounding hvariation hmass hlevel hsurp
  have hp := zero_lt_one.trans_le hR
  intro s₀ t hcap hround c n hc hn hdc hdn u hu hoff x a b
  let m := t.slots * c
  let j := t.slots * n
  let L (π : Path t) := (neighbor_capacity t π j - neighbor_capacity t π m) / R
  let Z (π : Path t) := (neighbor_level t π j - neighbor_level t π m) / R
  let S (π : Path t) := (neighbor_surprisal t π j - neighbor_surprisal t π m) / R
  let f := drift d F x
  let p := probability t
  have hmc : (∑ π, p π * |neighbor_mass t π m - x|) ≤ e :=
    hmass t hcap hround m (Nat.mul_le_mul_left _ hc) hdc
  have hxdate := thermalPrefixDate_mem t hp le_rfl hdc
  have hjdate := thermalPrefixDate_mem t hp le_rfl hdn
  have hdateclose : |thermalPrefixDate t j - thermalPrefixDate t m| ≤ (U + τ₀ d) / R := by
    calc
      _ ≤ |thermalPrefixDate t j - thermalPrefixDate t m - u / R| + |u / R| := by
        simpa only [sub_add_cancel] using abs_add_le
          (thermalPrefixDate t j - thermalPrefixDate t m - u / R) (u / R)
      _ ≤ τ₀ d / R ^ 2 + U / R := by
        rw [abs_div, abs_of_pos hp]
        exact add_le_add hoff (div_le_div_of_nonneg_right hu hp.le)
      _ ≤ _ := by
        rw [add_div, add_comm]
        apply add_le_add le_rfl
        rw [pow_two, ← div_div]
        exact div_le_self (div_nonneg hτ.le hp.le) hR
  have hxmove : |t.flow (thermalPrefixDate t j) - x| ≤ e :=
    (scheduleFlow_abs_sub_le t hcap hflow hxdate hjdate).trans
      ((mul_le_mul_of_nonneg_left hdateclose hG.le).trans
        (by rwa [← mul_div_assoc]))
  have hmj : (∑ π, p π * |neighbor_mass t π j - x|) ≤ 2 * e := by
    calc
      _ ≤ ∑ π, p π * (|neighbor_mass t π j - t.flow (thermalPrefixDate t j)| + e) := by
        refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_
          (path_probability_nonneg t hp π)
        exact (abs_sub_le _ (t.flow (thermalPrefixDate t j)) _).trans
          (add_le_add le_rfl hxmove)
      _ ≤ 2 * e := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [show (∑ π, p π) = 1 from path_probability_sum t hp, one_mul, two_mul]
        exact add_le_add (hmass t hcap hround j (Nat.mul_le_mul_left _ hn) hdn) le_rfl
  have hlev : (∑ π, p π * |Z π + f * u|) ≤ e := by
    have hh := hlevel t hcap hround c n hc hn hdc hdn u hu hoff
    simp only [thermalRoundDriftReference, one_mul, zero_mul, add_zero] at hh
    change (∑ π, p π * |Z π - u / τ₀ d * (-τ₀ d * f)|) ≤ e at hh
    have heq : u / τ₀ d * (-τ₀ d * f) = -(f * u) := by field_simp
    simpa only [heq, sub_neg_eq_add] using hh
  have hsur : (∑ π, p π * |S π - b * u|) ≤ ε / 2 := by
    have hh := hsurp t hcap hround c n hc hn hdc hdn u hu hoff
    simp only [thermalRoundDriftReference, one_mul, zero_mul, zero_add] at hh
    change (∑ π, p π * |S π - u / τ₀ d * (τ₀ d * b)|) ≤ ε / 2 at hh
    have heq : u / τ₀ d * (τ₀ d * b) = b * u := by field_simp
    simpa only [heq] using hh
  have hcoef : d.rate * |f * u| ≤ C := by
    rw [abs_mul, show C = d.rate * (G * U) by unfold C; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hflow x (scheduleFlow_mem_massInterval t hcap hxdate)) hu (abs_nonneg _) hG.le)
      hr.le
  have hcapL : (∑ π, p π * |L π + a * u|) ≤ ε / 2 := by
    calc
      _ ≤ ∑ π, p π * (2 * Real.log 2 / R + T * |Z π + f * u| +
          C * (|neighbor_mass t π j - x| + |neighbor_mass t π m - x|)) := by
        refine Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left ?_
          (path_probability_nonneg t hp π)
        exact (neighbor_capacity_error t hp hcap m j π).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef (by positivity)))
      _ = 2 * Real.log 2 / R + T * (∑ π, p π * |Z π + f * u|) +
          C * ((∑ π, p π * |neighbor_mass t π j - x|) +
            (∑ π, p π * |neighbor_mass t π m - x|)) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · rw [← Finset.sum_mul, show (∑ π, p π) = 1 from path_probability_sum t hp, one_mul]
          congr 1
          exact Finset.sum_congr rfl fun π _ => by ring
        · congr 1 <;> exact Finset.sum_congr rfl fun π _ => by ring
      _ ≤ ε / 2 := by
        have h := mul_le_mul_of_nonneg_left (add_le_add hmj hmc) hC
        linarith only [hε, hrounding, (mul_le_mul_of_nonneg_left hlev hT).trans heT,
          h, heC, show C * (2 * e + e) = 3 * (C * e) by ring]
  refine ⟨?_, ?_⟩
  · have heq : (thermalPeakMeanCapacity t j - thermalPeakMeanCapacity t m) / R + a * u =
        ∑ π, p π * (L π + a * u) := by
      simp only [thermalPeakMeanCapacity, L, neighbor_capacity, sub_div, mul_sub,
        Finset.sum_div, Finset.sum_sub_distrib, mul_div_assoc, mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, show (∑ π, p π) = 1 from path_probability_sum t hp, one_mul]
    change |(thermalPeakMeanCapacity t j - thermalPeakMeanCapacity t m) / R + a * u| ≤ ε
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (hcapL.trans (by linarith : ε / 2 ≤ ε))
    apply le_of_eq
    exact Finset.sum_congr rfl fun π _ => by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ p π from path_probability_nonneg t hp π)]
  · have heq (π : Path t) :
        (thermalPeakScore t j 0 π - thermalPeakScore t m 0 π) / R - (a + b) * u =
          (S π - b * u) - (L π + a * u) := by
      simp only [thermalPeakScore, S, L, neighbor_surprisal, neighbor_capacity]
      ring
    change (∑ π, p π * |(thermalPeakScore t j 0 π - thermalPeakScore t m 0 π) / R -
      (a + b) * u|) ≤ ε
    simp_rw [heq]
    calc
      _ ≤ ∑ π, p π * (|S π - b * u| + |L π + a * u|) :=
        Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (abs_sub _ _)
          (path_probability_nonneg t hp π)
      _ ≤ ε := by
        simp only [mul_add, Finset.sum_add_distrib]
        linarith only [hsur, hcapL]

end QG.Scalar.Records
