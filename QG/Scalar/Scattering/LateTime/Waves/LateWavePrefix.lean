import QG.Scalar.Scattering.LateTime.Waves.LateWaveStep

/-! Propagate the first-jet budget with independent polynomial mass
floors. An approximation at step i only enters the next norm estimate
through a contraction. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Scattering.LateTable
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ} {T : LateTable p A ϑ d L B R}

theorem prefixJets.mono {M : ℕ → ℕ} {t : ℝ} {u : x.H.E} {i j : ℕ} {ε ε' K K' : ℝ}
    (h : T.prefixJets M t i u ε K) (hj : j ≤ i) (he : ε ≤ ε') (hk : K ≤ K') :
    T.prefixJets M t j u ε' K' := by
  intro l hl
  exact (h l (hl.trans_le hj)).move (by simpa only [sub_self,norm_zero,zero_add] using he) hk

private theorem wave_next_budget {a C D J : ℝ} {b k q : ℕ}
    (ha : a ∈ Ioc (0 : ℝ) 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hJ : 0 ≤ J) :
    C*D*a^k + J*(C*D/a^b)*a^(k+b) = (C+J*C)*D*a^k ∧
    C*D/a^b ≤ (C+J*C)*D/a^(b+(k+b)*q) ∧
    J*(C*D/a^b)/(a^(k+b))^q ≤ (C+J*C)*D/a^(b+(k+b)*q) := by
  have ha₀ := ha.1
  refine ⟨?_,?_,?_⟩
  · rw [pow_add]
    field_simp
  · exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hD)
      (by positivity) (pow_le_pow_of_le_one ha₀.le ha.2 (by omega))
  · rw [← pow_mul,← mul_div_assoc,← div_mul_eq_div_div,← pow_add,← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hD) (by positivity)

/-- The exponent is chosen from the input exponent, desired precision,
local price and length. All steps use the same table and signed date. -/
theorem wave_prefix (x : Realized c) (L k m q : ℕ) {J : ℝ} (hJ : 0 ≤ J) (i : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : Data}
      {B R : ℝ} {T : LateTable p A ϑ d L B R}, T.Small → T.WaveStep q J →
      ∀ {E a D : ℝ}, 0 < E → E < B → a ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      ∀ {u : x.H.E}, LateWave x L E 0 (D/a^m) u → ∀ (M : ℕ → ℕ) (t : ℝ),
        T.prefixJets M t i u (C*D*a^k) (C*D/a^b) ∧
        ∃ v, ‖latePrefix (fun l => ∑ z, T.conserving (M l) t z) i u - v‖ ≤ C*D*a^k ∧
          LateWave x L E 0 (C*D/a^b) v := by
  induction i with
  | zero =>
    refine ⟨m,1,zero_le_one,?_⟩
    intro p A ϑ d B R T _ _ E a D _ _ ha hD u hu M t
    refine ⟨fun j hj => by omega,u,?_,by rwa [one_mul]⟩
    change ‖u-u‖ ≤ _
    rw [sub_self,norm_zero]
    positivity [ha.1]
  | succ i ih =>
    obtain ⟨b,C,hC,h⟩ := ih
    refine ⟨b+(k+b)*q,C+J*C,by positivity,?_⟩
    intro p A ϑ d B R T hs hj E a D hE hB ha hD u hu M t
    let X (l : ℕ) := ∑ z, T.conserving (M l) t z
    let U := latePrefix X i u
    obtain ⟨hpre,v,hv,hv'⟩ := h hs hj hE hB ha hD hu M t
    have ha₀ := ha.1
    obtain ⟨hjet,w,hw,hw'⟩ := hj hE hB
      (show a^(k+b) ∈ Ioc (0 : ℝ) 1 from ⟨pow_pos ha₀ _,pow_le_one₀ ha₀.le ha.2⟩)
      (by positivity) hv' (M i) t
    obtain ⟨he,hK,hK'⟩ := wave_next_budget (b := b) (k := k) (q := q) ha hC hD hJ
    have hc : C*D*a^k ≤ (C+J*C)*D*a^k := by
      rw [← he]
      exact le_add_of_nonneg_right (by positivity)
    refine ⟨?_,w,?_,hw'.mono le_rfl le_rfl hK'⟩
    · intro j hj'
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
      · exact hpre.mono le_rfl hc hK j hlt
      exact hjet.move ((add_le_add hv le_rfl).trans_eq he) hK'
    change ‖X i U - w‖ ≤ _
    have hy : ‖X i U - X i v‖ ≤ C*D*a^k := by
      rw [← map_sub]
      exact ((X i).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (hs (M i) t).2.2.2).trans hv)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (X i v) _).trans
      ((add_le_add hy hw).trans_eq he)

end QG.Scalar.Scattering.LateTable
