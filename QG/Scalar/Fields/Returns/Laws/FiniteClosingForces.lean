import QG.Scalar.Fields.Returns.Laws.ClosingConcatenation
import QG.Scalar.Fields.Returns.Laws.ShortClosedPulse

/-! Finite sums of instantaneous forces are limits of actual canonical
closing histories, with the total duration fixed by a leading idle wait. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private def freePhaseSymbol (t : ℝ) (k : Space3) : ℂ :=
  Complex.exp (-Complex.I * (t * ‖k‖ : ℝ))

private def speedWeight (k : Space3) : ℂ :=
  ((bracket k ^ 2)⁻¹ : ℝ) * (-Complex.I * (‖k‖ : ℂ))

private theorem freePhaseSymbol_ae (t : ℝ) (p : Phase) (i : Component) :
    ⇑(phaseFreeFlight t p i) =ᵐ[volume] fun k => freePhaseSymbol t k * p i k := by
  unfold phaseFreeFlight
  exact mulPhase_ae _ _ _ _

private theorem speedSymbol_ae (t : ℝ) (p : Phase) (i : Component) :
    ⇑(flightSpeed t p i) =ᵐ[volume] fun k => freePhaseSymbol t k * (speedWeight k * p i k) := by
  filter_upwards [show ⇑(flightSpeed t p i) =ᵐ[volume] fun k =>
      (freePhaseSymbol t k * (((bracket k ^ 2)⁻¹ : ℝ) : ℂ)) * (-Complex.I * ‖k‖) * p i k
    from mulPhase_ae _ _ _ _] with k hk
  rw [hk]
  unfold speedWeight
  ring

private theorem phaseFreeFlight_opNorm (t : ℝ) : ‖phaseFreeFlight t‖ ≤ 1 := by
  unfold phaseFreeFlight
  exact mulPhase_opNorm _ _

private theorem phaseFreeFlight_norm_le (t : ℝ) (p : Phase) :
    ‖phaseFreeFlight t p‖ ≤ ‖p‖ := by
  exact ((phaseFreeFlight t).le_opNorm p).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (phaseFreeFlight_opNorm t) (norm_nonneg p))

private theorem freePhaseSymbol_sub_one (t : ℝ) (k : Space3) :
    ‖freePhaseSymbol t k - 1‖ ≤ |t| * ‖k‖ := by
  have he : freePhaseSymbol t k = Complex.exp (Complex.I * (-(t * ‖k‖) : ℝ)) := by
    simp [freePhaseSymbol]
  rw [he]
  simpa only [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg k)] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t * ‖k‖)))

private theorem norm_speedWeight_mul (k : Space3) : ‖speedWeight k‖ * ‖k‖ ≤ 1 := by
  have hp : 0 < bracket k ^ 2 := by unfold bracket; positivity
  have hq : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := by unfold bracket; rw [Real.sq_sqrt (by positivity)]
  simp only [speedWeight, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hp.le), norm_neg, Complex.norm_I, one_mul, abs_of_nonneg (norm_nonneg k)]
  rw [mul_assoc, ← pow_two, inv_mul_eq_div, div_le_one hp, hq]
  linarith

/-- Uniform propagation bound for the order-two to order-zero force
multiplier. The extra ( |k| ) from the time difference is paid by its
order-two denominator. -/
private theorem flightSpeed_short_free (t : ℝ) (p : Phase) :
    ‖phaseFreeFlight t (flightSpeed 0 p) - flightSpeed 0 p‖ ≤ |t| * ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mpr
  intro i
  refine (Lp.norm_le_mul_norm_of_ae_le_mul
    (f := (phaseFreeFlight t (flightSpeed 0 p) - flightSpeed 0 p) i) (g := p i) ?_).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (abs_nonneg _))
  have hz (k : Space3) : freePhaseSymbol 0 k = 1 := by simp [freePhaseSymbol]
  filter_upwards [freePhaseSymbol_ae t (flightSpeed 0 p) i, speedSymbol_ae 0 p i,
    Lp.coeFn_sub (phaseFreeFlight t (flightSpeed 0 p) i) (flightSpeed 0 p i)] with k ht hp hd
  change ‖(phaseFreeFlight t (flightSpeed 0 p) i - flightSpeed 0 p i) k‖ ≤ _
  rw [hd, Pi.sub_apply, ht, hp, hz, one_mul, ← sub_one_mul, norm_mul, norm_mul]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    _ ≤ (|t| * ‖k‖) * ‖speedWeight k‖ :=
      mul_le_mul_of_nonneg_right (freePhaseSymbol_sub_one t k) (norm_nonneg _)
    _ = |t| * (‖speedWeight k‖ * ‖k‖) := by ring
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (norm_speedWeight_mul k) (abs_nonneg _)

theorem initialClosingForce_free_bound {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (z : Label) (t : ℝ) :
    ‖phaseFreeFlight t (initialClosingForce B z) - initialClosingForce B z‖ ≤
      |t| * (‖iteratedDeriv 2 (fun b : ℝ => coordinates 2 (B.grad (b • energyData c z))) 0‖ / 2) := by
  unfold initialClosingForce
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹)]
  exact (mul_le_mul_of_nonneg_left (flightSpeed_short_free t _) (by positivity)).trans_eq (by ring)

private theorem emptyReturn_zero {c : Constants} {x : Realized c}
    (B : Canonical.Background x) {r : Amp} (h : Canonical.ReturnWave B [] r) :
    coordinates 0 (toEnergy c r) = 0 := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  rw [closing_returnWave_coefficient B (takeZeroReturn c) h,
    scaled_history_second_variation B hG hGeq hGid, followSecondVariation, smul_zero]

/-- Any finite list of instantaneous forces can be added in the same
arbitrarily short forward time window to prescribed energy accuracy. -/
theorem finiteClosingForces_short {c : Constants} {x : Realized c} (B : Canonical.Background x)
    (zs : List Label) (hzs : ∀ z ∈ zs, Annular (amplitude c.hbar z))
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ d r, 0 ≤ duration d ∧ duration d < τ ∧ Forward d ∧ closing c d ∧
      ((∀ z ∈ zs, ScalarOnly (amplitude c.hbar z)) → scalarList c d) ∧
      Canonical.ReturnWave B d r ∧
      ‖coordinates 0 (toEnergy c r) - (zs.map (initialClosingForce B)).sum‖ < ε := by
  induction zs generalizing τ ε with
  | nil =>
    obtain ⟨r, hr⟩ := returnWave_of_closing B [] (takeZeroReturn c)
    refine ⟨[], r, ?_, ?_, ?_, takeZeroReturn c, ?_, hr, ?_⟩
    · simp [duration]
    · simpa [duration] using hτ
    · simp [Forward]
    · simp [scalarList]
    · simpa only [List.map_nil, List.sum_nil, emptyReturn_zero B hr, sub_zero, norm_zero] using hε
  | cons z tail ih =>
    let K := ‖iteratedDeriv 2 (fun b : ℝ => coordinates 2 (B.grad (b • energyData c z))) 0‖ / 2
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    let δ := min (τ/2) ((ε/3)/(K+1))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨d₁, r₁, hd₁, hd₁τ, hf₁, hc₁, hs₁, hr₁, he₁⟩ :=
      closingPulse_approx_initial_force B (hzs z List.mem_cons_self)
        (show 0 < τ/2 by positivity) (show 0 < ε/3 by positivity)
    obtain ⟨d₂, r₂, hd₂, hd₂δ, hf₂, hc₂, hs₂, hr₂, he₂⟩ :=
      ih (fun w hw => hzs w (List.mem_cons_of_mem z hw)) hδ (show 0 < ε/3 by positivity)
    obtain ⟨r, hr, hcoef⟩ := closing_append_returnWave B hc₁ hc₂ hr₁ hr₂
    have hd₂τ : duration d₂ < τ/2 := hd₂δ.trans_le (min_le_left _ _)
    have htime : duration d₂ * K < ε/3 := by
      have hle : duration d₂ < (ε/3)/(K+1) := hd₂δ.trans_le (min_le_right _ _)
      have hm := (lt_div_iff₀ (by positivity : 0 < K+1)).mp hle
      nlinarith
    refine ⟨d₁ ++ d₂, r, ?_, ?_, ?_, closing_append hc₁ hc₂, ?_, hr, ?_⟩
    · rw [closing_append_duration]; linarith
    · rw [closing_append_duration]; linarith
    · intro a ha
      exact (List.mem_append.mp ha).elim (hf₁ a) (hf₂ a)
    · intro hs a ha
      exact (List.mem_append.mp ha).elim
        (hs₁ (hs z List.mem_cons_self) a)
        (hs₂ (fun w hw => hs w (List.mem_cons_of_mem z hw)) a)
    · rw [hcoef, List.map_cons, List.sum_cons]
      let V := initialClosingForce B z
      let W := (tail.map (initialClosingForce B)).sum
      let p := coordinates 0 (toEnergy c r₁)
      let q := coordinates 0 (toEnergy c r₂)
      let F := phaseFreeFlight (duration d₂)
      change ‖F p + q - (V + W)‖ < ε
      have hsplit : F p + q - (V + W) = F (p-V) + (F V - V) + (q - W) := by
        rw [map_sub]
        abel
      have hb₁ : ‖F (p-V)‖ < ε/3 := (phaseFreeFlight_norm_le _ _).trans_lt he₁
      have hB := initialClosingForce_free_bound B z (duration d₂)
      rw [abs_of_nonneg hd₂] at hB
      have hb₂ : ‖F V - V‖ < ε/3 := hB.trans_lt htime
      rw [hsplit]
      refine (norm_add_le _ _).trans_lt ?_
      have hm := norm_add_le (F (p-V)) (F V - V)
      change ‖q - W‖ < ε/3 at he₂
      linarith

/-- Leading padding preserves the synthesized coefficient and realizes any
prescribed strictly positive total duration. -/
theorem finiteClosingForces_at_duration {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (zs : List Label) (hzs : ∀ z ∈ zs, Annular (amplitude c.hbar z))
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ d r, duration d = T ∧ Forward d ∧ closing c d ∧
      ((∀ z ∈ zs, ScalarOnly (amplitude c.hbar z)) → scalarList c d) ∧
      Canonical.ReturnWave B d r ∧
      ‖coordinates 0 (toEnergy c r) - (zs.map (initialClosingForce B)).sum‖ < ε := by
  obtain ⟨d, r, _, hdT, hf, hc, hs, hr, hnorm⟩ := finiteClosingForces_short B zs hzs hT hε
  obtain ⟨hF, hD, hC, hS, R, hR, hcoord⟩ :=
    closing_append_padding B hc hf hr (sub_nonneg.mpr hdT.le) (le_refl (0 : ℝ))
  refine ⟨_, R, ?_, hF, hC, fun h => hS (hs h), hR, ?_⟩
  · rw [hD]; ring
  · simpa only [hcoord, phaseFreeFlight_zero] using hnorm


private theorem phaseFreeFlight_add_time (s t : ℝ) (p : Phase) :
    phaseFreeFlight t (phaseFreeFlight s p) = phaseFreeFlight (s+t) p := by
  funext i
  apply Lp.ext
  filter_upwards [freePhaseSymbol_ae t (phaseFreeFlight s p) i, freePhaseSymbol_ae s p i,
    freePhaseSymbol_ae (s+t) p i] with k ht hs hsum
  rw [ht, hs, hsum]
  simp only [freePhaseSymbol, add_mul, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- Two finite momentum-force lists can be synthesized at prescribed
distinct interior dates, with a single canonical history returning at `T`. -/
theorem finiteClosingForces_at_two_dates {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (zs ws : List Label)
    (hzs : ∀ z ∈ zs, Annular (amplitude c.hbar z))
    (hws : ∀ w ∈ ws, Annular (amplitude c.hbar w))
    {t₁ t₂ T ε : ℝ} (ht₁ : 0 < t₁) (ht₂ : t₁ < t₂) (hT : t₂ ≤ T) (hε : 0 < ε) :
    ∃ d r, duration d = T ∧ Forward d ∧ closing c d ∧
      ((∀ z ∈ zs, ScalarOnly (amplitude c.hbar z)) →
        (∀ w ∈ ws, ScalarOnly (amplitude c.hbar w)) → scalarList c d) ∧
      Canonical.ReturnWave B d r ∧
      ‖coordinates 0 (toEnergy c r) -
        (phaseFreeFlight (T-t₁) ((zs.map (initialClosingForce B)).sum) +
          phaseFreeFlight (T-t₂) ((ws.map (initialClosingForce B)).sum))‖ < ε := by
  have hε₂ : 0 < ε/2 := by positivity
  obtain ⟨d₁, r₁, hD₁, hF₁, hC₁, hS₁, hR₁, he₁⟩ :=
    finiteClosingForces_at_duration B zs hzs ht₁ hε₂
  obtain ⟨d₂, r₂, hD₂, hF₂, hC₂, hS₂, hR₂, he₂⟩ :=
    finiteClosingForces_at_duration B ws hws (sub_pos.mpr ht₂) hε₂
  obtain ⟨r₁₂, hR₁₂, hcoef₁₂⟩ := closing_append_returnWave B hC₁ hC₂ hR₁ hR₂
  have hF₁₂ : Forward (d₁ ++ d₂) := fun a ha => (List.mem_append.mp ha).elim (hF₁ a) (hF₂ a)
  obtain ⟨hF, hD, hC, hS, r, hR, hcoef⟩ :=
    closing_append_padding B (closing_append hC₁ hC₂) hF₁₂ hR₁₂
      (le_refl (0 : ℝ)) (sub_nonneg.mpr hT)
  refine ⟨_, r, ?_, hF, hC, ?_, hR, ?_⟩
  · rw [hD, closing_append_duration, hD₁, hD₂]
    ring
  · intro hz hw
    exact hS (fun a ha => (List.mem_append.mp ha).elim (hS₁ hz a) (hS₂ hw a))
  · rw [hcoef, hcoef₁₂, hD₂, map_add, phaseFreeFlight_add_time,
      show t₂ - t₁ + (T - t₂) = T - t₁ by ring, add_sub_add_comm, ← map_sub, ← map_sub]
    refine (norm_add_le _ _).trans_lt ?_
    have h₁ := (phaseFreeFlight_norm_le (T-t₁) _).trans_lt he₁
    have h₂ := (phaseFreeFlight_norm_le (T-t₂) _).trans_lt he₂
    linarith

end QG.Scalar.Fields
