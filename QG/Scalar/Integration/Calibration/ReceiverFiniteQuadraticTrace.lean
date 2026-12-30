import QG.Scalar.Integration.Calibration.ReceiverWindowTaylor
import QG.Scalar.Integration.Calibration.ReceiverOrderedRowBudget
import QG.Scalar.Integration.Calibration.ReceiverQuadraticTrace

/-! The exact narrow and wide receiver readings on the finite physical
aperture, with a cubic window remainder before physical rescaling. -/

noncomputable section

namespace QG.Scalar.Integration

open ScalarModel Recognition QG.Spectral QG.Scalar.Fields
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)
open private chiBB chi_square_partial fit_norm_le from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private receiverMass_pos from QG.Scalar.Integration.Calibration.SelectedReceiverOffScaleRows

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

private theorem receiver_narrowWindow_norm (j : ℕ) (v : x.H.E) :
    ‖freeWindow x (s.χ j) v‖ ≤ ‖v‖ := by
  let f := fun t => (s.χ j (t / c.mass) : ℂ)
  have hbb := chiBB c s j
  have hbound (t : ℝ) : ‖f t‖ ≤ 1 := by
    rw [show ‖f t‖ = |s.χ j (t / c.mass)| by simp [f, Real.norm_eq_abs]]
    by_cases ht : 0 ≤ t / c.mass
    · apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      simpa only [Finset.sum_singleton, sq_abs, one_pow] using
        chi_square_partial s ht {j}
    · have hz : s.χ j (t / c.mass) = 0 := by
        by_contra hχ
        have hr : 0 ≤ r j / 2 := by unfold r; positivity
        exact ht (hr.trans ((s.support j).2.1 (subset_closure hχ)).1)
      simp [hz]
  exact (((x.F.energy.bounded f).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (boundedNorm x.F.energy hbb zero_le_one hbound) (norm_nonneg _))).trans_eq
    (one_mul _)

/-- The radius of the native aperture can grow with the date and
the scale. Its cost is linear in the actual centre. Only the lower
bound enters the derivative estimates. -/
theorem receiverFiniteQuadraticTrace_moving {ι : Type} (h : Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ M : ℝ} (ha₀ : 0 < a₀) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {L a ε : ℝ}, 0 < L → a₀ ≤ a → ε ∈ Set.Icc 0 M →
      ∀ (v u₁ u₂ u₃ : ι → x.H.E) (g : ι → ℝ),
        (∀ i, 0 ≤ g i) → Summable (fun i => g i ^ 2) →
        (∀ i, ‖v i‖ ≤ g i ∧ ‖u₃ i‖ ≤ ε * g i) →
        (∀ i,
          let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
          Graph (x.F.energy.mult d) (v i) (u₁ i) ∧
            Graph (x.F.energy.mult (d ^ 2)) (v i) (u₂ i) ∧
            Graph (x.F.energy.mult (d ^ 3)) (v i) (u₃ i)) →
        let I := receiverDyadicAperture s (L * a / c.mass)
        let narrow (j : ℕ) (i : ι) :=
          receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) a (v i) (u₁ i) (u₂ i)
        let wide (j : ℕ) (i : ι) :=
          receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) a (v i) (u₁ i) (u₂ i)
        let N (j : ℕ) := ∑' i, (ev (narrow j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
        let W (j : ℕ) := ∑' i, (ev (wide j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
        |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (v i)) - r j * (N j - W j))| ≤
          C * a * (∑' i, g i ^ 2) * ε * L ^ 2 := by
  obtain ⟨Cn, Cw, hn, hw, hTaylor⟩ := receiverWindowTaylor_of_centeredGraphs h hSchedule ha₀
  let B := wideWindowSupNorm h
  let A := correctionRatioSup h
  have hB : 0 ≤ B := (abs_nonneg (h.ξ 0)).trans (wideWindow_le_supNorm h 0)
  have hA : 0 ≤ A := (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans
    (correctionRatio_le_sup h (j := s.floor) le_rfl)
  let Kn := (512 : ℝ) * (2 + Cn * M) * Cn
  let Kw := A * (2 * B + Cw * M) * Cw
  have hKn : 0 ≤ Kn := by dsimp [Kn]; positivity
  have hKw : 0 ≤ Kw := by dsimp [Kw]; positivity
  have hmass := receiverMass_pos c
  refine ⟨9 * (16 * (Kn + Kw)), by positivity, ?_⟩
  intro L a ε hLp ha hε v u₁ u₂ u₃ g hg hs hbound hGraphs I narrow wide N W
  have hε₀ : 0 ≤ ε := hε.1
  have hεM : ε ≤ M := hε.2
  have hsum : 0 ≤ ∑' i, g i ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have ha' : 0 < a := ha₀.trans_le ha
  let K := 16 * a / c.mass
  have hK : 0 ≤ K := by unfold K; positivity
  have hRadius (j : ℕ) (hj : j ∈ I) : r j ≤ K * L :=
    (mem_receiverDyadicAperture.mp hj).2.2.trans_eq (by dsimp [K]; ring)
  have hN j (hj : j ∈ I) :
      let u i := freeWindow x (s.χ j) (v i)
      let q i := (ev (u i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
      Summable q ∧ |(∑' i, q i) - N j| ≤ (Kn * ∑' i, g i ^ 2) * ε := by
    intro u q
    have hv i : ‖u i‖ ≤ (1 : ℝ) * g i := by
      rw [one_mul]
      exact (receiver_narrowWindow_norm j (v i)).trans (hbound i).1
    have he i : ‖u i - narrow j i‖ ≤ (Cn * ε) * g i := by
      obtain ⟨h₁, h₂, h₃⟩ := hGraphs i
      refine ((hTaylor hLp ha hj h₁ h₂ h₃).1.trans
        (mul_le_mul_of_nonneg_left (hbound i).2 hn)).trans_eq ?_
      ring
    let T := (h.fit j).bounded (fun t => (h.clip j t : ℂ))
    have hT : ‖T‖ ≤ 512 := fit_norm_le h j (mem_receiverDyadicAperture.mp hj).1
    obtain ⟨hq, _, hErr⟩ := receiverQuadratic_trace_sub T u (narrow j) g hg hs
      zero_le_one (mul_nonneg hn hε.1) hv he
    refine ⟨hq, hErr.trans ?_⟩
    calc
      _ ≤ 512 * (2 * 1 + Cn * M) * (Cn * ε) * (∑' i, g i ^ 2) := by
        gcongr
      _ = _ := by dsimp [Kn]; ring
  have hW j (hj : j ∈ I) :
      let u i := freeWindow x (fun t => h.ξ (t / r j)) (v i)
      let q i := (ev (u i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
      Summable q ∧ |(∑' i, q i) - W j| ≤ (Kw * ∑' i, g i ^ 2) * ε := by
    intro u q
    let T := ((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j
    have hv i : ‖u i‖ ≤ B * g i := by
      let f := fun t => (h.ξ ((t / c.mass) / r j) : ℂ)
      have hf (t : ℝ) : ‖f t‖ ≤ B := by
        simpa only [f, Complex.norm_real, Real.norm_eq_abs] using wideWindow_le_supNorm h ((t / c.mass) / r j)
      exact (((x.F.energy.bounded f).le_opNorm (v i)).trans
        (mul_le_mul_of_nonneg_right (boundedNorm x.F.energy (wideWindow_borel h j) hB hf)
          (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left (hbound i).1 hB)
    have he i : ‖u i - wide j i‖ ≤ (Cw * ε) * g i := by
      obtain ⟨h₁, h₂, h₃⟩ := hGraphs i
      refine ((hTaylor hLp ha hj h₁ h₂ h₃).2.trans
        (mul_le_mul_of_nonneg_left (hbound i).2 hw)).trans_eq ?_
      ring
    have hT : ‖T‖ ≤ A := by
      have hr : 0 < r j := by unfold r; positivity
      unfold T
      rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_pow, ← div_eq_inv_mul]
      exact correctionRatio_le_sup h (mem_receiverDyadicAperture.mp hj).1
    obtain ⟨hq, _, hErr⟩ := receiverQuadratic_trace_sub T u (wide j) g hg hs
      hB (mul_nonneg hw hε.1) hv he
    refine ⟨hq, hErr.trans ?_⟩
    calc
      _ ≤ A * (2 * B + Cw * M) * (Cw * ε) * (∑' i, g i ^ 2) := by
        gcongr
      _ = _ := by dsimp [Kw]; ring
  have H := correctedReceiverAperture_remainder h I v hLp
    (mul_nonneg (mul_nonneg hKn hsum) hε.1) (mul_nonneg (mul_nonneg hKw hsum) hε.1)
    hRadius N W hN hW
  refine H.trans ?_
  have hi : (I.card : ℝ) ≤ 9 := by exact_mod_cast receiverDyadicAperture_card_le s (L * a / c.mass)
  calc
    _ ≤ 9 * (c.mass * K * ((Kn * (∑' i, g i ^ 2)) * ε + (Kw * (∑' i, g i ^ 2)) * ε)) * L ^ 2 := by gcongr
    _ = _ := by
      rw [show c.mass * K = 16 * a by dsimp [K]; field_simp]
      ring

/-- A uniform third-column error `ε` costs order `L² ε` in the full signed
physical trace. The constant is uniform on the native finite aperture
for centers in the given positive compact interval. -/
theorem receiverFiniteQuadraticTrace_budget (h : Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ a₁ M : ℝ} (ha₀ : 0 < a₀) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {L a ε : ℝ}, 0 < L → a ∈ Set.Icc a₀ a₁ → ε ∈ Set.Icc 0 M →
      ∀ (v u₁ u₂ u₃ : ℕ → x.H.E) (g : ℕ → ℝ),
        (∀ i, 0 ≤ g i) → Summable (fun i => g i ^ 2) →
        (∀ i, ‖v i‖ ≤ g i ∧ ‖u₃ i‖ ≤ ε * g i) →
        (∀ i,
          let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
          Graph (x.F.energy.mult d) (v i) (u₁ i) ∧
            Graph (x.F.energy.mult (d ^ 2)) (v i) (u₂ i) ∧
            Graph (x.F.energy.mult (d ^ 3)) (v i) (u₃ i)) →
        let I := receiverDyadicAperture s (L * a / c.mass)
        let narrow (j : ℕ) (i : ℕ) :=
          receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) a (v i) (u₁ i) (u₂ i)
        let wide (j : ℕ) (i : ℕ) :=
          receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) a (v i) (u₁ i) (u₂ i)
        let N (j : ℕ) := ∑' i, (ev (narrow j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
        let W (j : ℕ) := ∑' i, (ev (wide j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
        |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (v i)) - r j * (N j - W j))| ≤
          C * (∑' i, g i ^ 2) * ε * L ^ 2 := by
  obtain ⟨C, hC, h⟩ := receiverFiniteQuadraticTrace_moving (ι := ℕ) h hSchedule ha₀ hM
  refine ⟨C * max 0 a₁, mul_nonneg hC (le_max_left _ _), ?_⟩
  intro L a ε hL ha hε v u₁ u₂ u₃ g hg hs hb hGraphs
  have hsum : 0 ≤ ∑' i, g i ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hε₀ := hε.1
  exact (h hL ha.1 hε v u₁ u₂ u₃ g hg hs hb hGraphs).trans
    (by gcongr; exact ha.2.trans (le_max_right _ _))

/-- On the native aperture the two literal window Taylor remainders give
an inverse-length bound for the signed physical trace. One envelope
controls the entered columns and their third centered insertions. The
fitted clipped operator and the normalized wide correction are unchanged. -/
theorem receiverFiniteQuadraticTrace (h : Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ a₁ M : ℝ} (ha₀ : 0 < a₀) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {L a : ℝ}, 1 ≤ L → a ∈ Set.Icc a₀ a₁ →
      ∀ (v u₁ u₂ u₃ : ℕ → x.H.E) (g : ℕ → ℝ),
        (∀ i, 0 ≤ g i) → Summable (fun i => g i ^ 2) →
        (∀ i, ‖v i‖ ≤ g i ∧ ‖u₃ i‖ ≤ (M / L ^ 3) * g i) →
        (∀ i,
          let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
          Graph (x.F.energy.mult d) (v i) (u₁ i) ∧
            Graph (x.F.energy.mult (d ^ 2)) (v i) (u₂ i) ∧
            Graph (x.F.energy.mult (d ^ 3)) (v i) (u₃ i)) →
        let I := receiverDyadicAperture s (L * a / c.mass)
        let narrow (j : ℕ) (i : ℕ) :=
          receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) a (v i) (u₁ i) (u₂ i)
        let wide (j : ℕ) (i : ℕ) :=
          receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) a (v i) (u₁ i) (u₂ i)
        let N (j : ℕ) := ∑' i, (ev (narrow j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
        let W (j : ℕ) := ∑' i, (ev (wide j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
        |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (v i)) - r j * (N j - W j))| ≤
          C * (∑' i, g i ^ 2) / L := by
  obtain ⟨C, hC, hBudget⟩ := receiverFiniteQuadraticTrace_budget (a₁ := a₁) h hSchedule ha₀ hM
  refine ⟨C * M, mul_nonneg hC hM, ?_⟩
  intro L a hL ha v u₁ u₂ u₃ g hg hs hb hGraphs
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hε : M / L ^ 3 ∈ Set.Icc 0 M := ⟨by positivity, div_le_self hM (one_le_pow₀ hL)⟩
  exact (hBudget hLp ha hε v u₁ u₂ u₃ g hg hs hb hGraphs).trans_eq (by field_simp)

end QG.Scalar.Integration
