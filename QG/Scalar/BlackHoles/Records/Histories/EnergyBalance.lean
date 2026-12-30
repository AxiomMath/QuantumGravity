import QG.Scalar.BlackHoles.Records.Histories.TapeMoment

/-! A supported path pays for each emitted quantum at the scheduled price.
The same cumulative payment is a diagonal reading of the received tape. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BodyLaunch Canonical.GuideOffset

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
variable (t : Schedule F d R s₀)

private theorem sum_port_prefix_succ {G : Type*} [AddCommMonoid G]
    (f : t.Port → G) (u : t.Port) :
    (∑ j, if j.val < u.val + 1 then f j else 0) =
      (∑ j, if j.val < u.val then f j else 0) + f u := by
  have hterm (j : t.Port) : (if j.val < u.val + 1 then f j else 0) =
      (if j.val < u.val then f j else 0) + if j = u then f u else 0 := by
    rcases lt_trichotomy j u with h | rfl | h
    · have hh := Fin.lt_def.mp h
      simp [hh, Nat.lt_succ_of_lt hh, h.ne]
    · simp
    · have hh := Fin.lt_def.mp h
      simp [Nat.not_lt.mpr hh.le, Nat.not_lt.mpr hh, h.ne']
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem path_spend_le (π : Path t) (hπ : Driven.probability t π ≠ 0) :
    ∀ m ≤ t.slots * t.rounds,
      (∑ u : t.Port, if u.val < m then (π u).val * t.freq u else 0) ≤ s₀ := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    let u : t.Port := ⟨m, hm⟩
    have hpre := ih (Nat.le_of_succ_le hm)
    have hcontact : contactLaw t u (prior t π m) (π u).val ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hπ u (Finset.mem_univ _)
    have hcost := contactLaw_support t u hcontact
    unfold prior at hcost
    change (∑ j : t.Port, if j.val < u.val+1 then (π j).val*t.freq j else 0) ≤ s₀
    rw [sum_port_prefix_succ, show u.val = m from rfl]
    have hcost' := (Nat.le_sub_iff_add_le hpre).mp hcost
    simpa only [Nat.add_comm] using hcost'

def prefixPayment (m : ℕ) (n : t.Port → ℕ) : ℝ :=
  ∑ u, if u.val < m then price t u * (n u : ℝ) else 0

theorem prefixPayment_balance (π : Path t) (hπ : Driven.probability t π ≠ 0)
    {m : ℕ} (hm : m ≤ t.slots * t.rounds) :
    prefixPayment t m (fun u => (π u).val) + massLevel d R (prior t π m) =
      massLevel d R s₀ := by
  have hs := path_spend_le t π hπ m hm
  have hsum : prefixPayment t m (fun u => (π u).val) =
      (↑(∑ u : t.Port, if u.val < m then (π u).val * t.freq u else 0) : ℝ) * gap d R := by
    simp only [prefixPayment, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u.val < m
    · rw [ite_eq_left hu, ite_eq_left hu, Nat.cast_mul]
      unfold price massLevel
      ring
    · simp [hu]
  rw [hsum, prior, massLevel, massLevel, Nat.cast_sub hs]
  ring

theorem schedule_date_strictMono (hR : 0 < R) : StrictMono t.date := by
  have hv : 0 < d.v := by linarith [d.positive.2.2.2.2.1.1]
  have hτ : 0 < τ₀ d := div_pos (by positivity) (mul_pos hv d.positive.2.1)
  intro u v huv
  have huv' : (u.val : ℝ) < v.val := by exact_mod_cast Fin.lt_def.mp huv
  have hslots : (0 : ℝ) < t.slots := by exact_mod_cast t.nonempty
  have hu : (u.val : ℝ) + 1 < (v.val : ℝ) + 1 := by linarith only [huv']
  have hscaled := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hu hτ) hR) hslots
  unfold Schedule.date
  linarith only [hscaled]

theorem schedule_date_prefix (hR : 0 < R) (q : ℝ) (u : t.Port) :
    t.date u ≤ q ↔ u.val < (Finset.univ.filter fun v => t.date v ≤ q).card := by
  let S : Finset t.Port := Finset.univ.filter fun v => t.date v ≤ q
  have hmono := (schedule_date_strictMono t hR).monotone
  constructor
  · intro hu
    have hsub : Finset.Iic u ⊆ S := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono (Finset.mem_Iic.mp hv)).trans hu⟩
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hc
    exact hc
  · intro hu
    by_contra hn
    have hsub : S ⊆ Finset.Iio u := by
      intro v hv
      apply Finset.mem_Iio.mpr
      by_contra! hv'
      exact hn ((hmono hv').trans (Finset.mem_filter.mp hv).2)
    have hc := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hc
    exact (not_lt_of_ge hc) hu

/-- The classical mean remaining mass is the initial mass less the cumulative
mean of the scheduled payments, including at boundary dates. -/
theorem meanEnergy_payment (hR : 0 < R) (q : ℝ) :
    meanEnergy t q + ∑ π : Path t, Driven.probability t π *
      (∑ u, if t.date u ≤ q then price t u * ((π u).val : ℝ) else 0) =
      massLevel d R s₀ := by
  let S : Finset t.Port := Finset.univ.filter fun v => t.date v ≤ q
  have hm : S.card ≤ t.slots * t.rounds := by
    simpa [Schedule.Port] using S.card_le_univ
  have hpaid (π : Path t) :
      (∑ u, if t.date u ≤ q then price t u * ((π u).val : ℝ) else 0) =
        prefixPayment t S.card (fun u => (π u).val) :=
    Finset.sum_congr rfl fun u _ => if_congr (schedule_date_prefix t hR q u) rfl rfl
  simp_rw [hpaid]
  change (∑ π, Driven.probability t π * massLevel d R (prior t π S.card)) +
    (∑ π, Driven.probability t π * prefixPayment t S.card (fun u => (π u).val)) = _
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ π, Driven.probability t π * massLevel d R s₀ := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← mul_add]
      by_cases hπ : Driven.probability t π = 0
      · rw [hπ, zero_mul, zero_mul]
      · rw [add_comm, prefixPayment_balance t π hπ hm]
    _ = _ := by rw [← Finset.sum_mul, path_probability_sum t hR, one_mul]

variable {t} {L : Route t} {P : Tape}
variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {J : ℝ}
variable {f : Factors x} {B : Canonical.BH.System w f J F} {i : Bool}
variable {A : Canonical.BH.Occupation B} {h : R ≥ A.first} {ε δ : ℝ}
variable (a : Canonical.BH.Driven.Load A i h d s₀ ε δ) (D₀ : Receiver t L P)
    (old : Iso (Dits a.old) (OldRegister D₀)) (W : Window D₀ ε)

/-- The date-prefix payment of the installed number coordinates, averaged
over the stored draw, exactly debits the comparison's remaining mass.
The identity is uniform in the clock offset and the unit incident vector. -/
theorem comparison_meanEnergy_payment (q ρ : ℝ) (v : Letters.E) (hv : ‖v‖ = 1) :
    let pay (b : P.String) : ℝ :=
      ∑ u, if t.date u ≤ q then price t u * (Driven.units D₀ b u : ℝ) else 0
    meanEnergy t q + (uniformAverage fun z =>
      ev v ((comparison a D₀ old W z).read ρ
        (tapeStatistic fun b => (pay b : ℂ)))).re = massLevel d R s₀ := by
  have hR : 0 < R := (zero_lt_one.trans A.floor).trans_le h
  let g (n : t.Port → ℕ) : ℂ :=
    ((∑ u, if t.date u ≤ q then price t u * (n u : ℝ) else 0) : ℝ)
  change meanEnergy t q + (uniformAverage (fun z =>
    ⟪v, (comparison a D₀ old W z).read ρ
      (tapeStatistic (fun b => g (Driven.units D₀ b))) v⟫_ℂ)).re = _
  rw [comparison_statistic_average a old W g, inner_self_eq_norm_sq_to_K, hv,
    RCLike.ofReal_one, one_pow, mul_one, Complex.re_sum]
  have hterm (π : Path t) :
      (g (fun u => (π u).val) * (Driven.probability t π : ℂ)).re =
        Driven.probability t π *
          (∑ u, if t.date u ≤ q then price t u * ((π u).val : ℝ) else 0) := by
    dsimp only [g]
    rw [← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  simp_rw [hterm]
  exact meanEnergy_payment t hR q

end QG.Scalar.Records
