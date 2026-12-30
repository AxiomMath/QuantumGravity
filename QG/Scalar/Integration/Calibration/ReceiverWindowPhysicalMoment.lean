import QG.Scalar.Integration.Calibration.ReceiverCenteredMomentColumns
import QG.Scalar.Integration.Calibration.ReceiverFiniteQuadraticTrace

/-! The physical receiver aperture estimated directly by its centered
sixth spectral moment on the same entered columns. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel QG.Scalar.Fields
open QG.ScalarModel.BH hiding Windows corrected
open QG.Canonical.BH (Windows corrected)

variable {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ} {b : Guard.Cut x s J}

/-- A lower bound for the actual centre suffices for both physical
preparations. The index type includes the single fresh vacuum. -/
theorem receiverFiniteQuadraticTrace_movingMoment {ι : Type} (h : Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ C ≥ (0 : ℝ), ∀ {L a : ℝ}, 1 ≤ L → a₀ ≤ a →
      ∀ v : ι → x.H.E, Summable (fun i => ‖v i‖ ^ 2) →
        (∀ i, Integrable (fun t => |t / L - a| ^ 6) (x.F.energy.law (v i))) →
        Summable (fun i => ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i)) →
        let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
        ∃ u₁ u₂ : ι → x.H.E,
          (∀ i, Graph (x.F.energy.mult d) (v i) (u₁ i) ∧
            Graph (x.F.energy.mult (d ^ 2)) (v i) (u₂ i)) ∧
          let I := receiverDyadicAperture s (L * a / c.mass)
          let narrow (j : ℕ) (i : ι) :=
            receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) a (v i) (u₁ i) (u₂ i)
          let wide (j : ℕ) (i : ι) :=
            receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) a (v i) (u₁ i) (u₂ i)
          let N (j : ℕ) := ∑' i, (ev (narrow j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
          let W (j : ℕ) := ∑' i, (ev (wide j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
          |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (v i)) - r j * (N j - W j))| ≤
            C * a * ((∑' i, ‖v i‖ ^ 2) +
              L ^ 6 * ∑' i, ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i)) / L := by
  obtain ⟨C, hC, hTrace⟩ := receiverFiniteQuadraticTrace_moving (ι := ι) h hSchedule ha₀ zero_le_one
  refine ⟨2 * C, by positivity, ?_⟩
  intro L a hL ha v hv hInt hSix d
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hap : 0 < a := ha₀.trans_le ha
  have hε : 1 / L ^ 3 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (one_le_pow₀ hL)⟩
  obtain ⟨u₁, u₂, u₃, g, hg, hs, hbound, hGraphs, hEnvelope⟩ :=
    receiverCentered_envelope x.F.energy v hLp a hv hInt hSix
  refine ⟨u₁, u₂, fun i => ⟨(hGraphs i).1, (hGraphs i).2.1⟩, ?_⟩
  refine (hTrace hLp ha hε v u₁ u₂ u₃ g hg hs hbound hGraphs).trans ?_
  calc
    _ ≤ C * a * (2 * ((∑' i, ‖v i‖ ^ 2) +
        L ^ 6 * ∑' i, ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i))) * (1 / L ^ 3) * L ^ 2 := by
      gcongr
    _ = _ := by field_simp

/-- With third insertion scale `D ≥ 1`, the finite trace error in physical
units costs the sixth-moment budget times `L² / D`. The original signed
rows, fitted clipping and correction all use the same entered columns. -/
theorem receiverFiniteQuadraticTrace_of_scaledMoment (h : Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) :
    ∃ C ≥ (0 : ℝ), ∀ {L a D : ℝ}, 0 < L → a ∈ Set.Icc a₀ a₁ → 1 ≤ D →
      ∀ v : ℕ → x.H.E, Summable (fun i => ‖v i‖ ^ 2) →
        (∀ i, Integrable (fun t => |t / L - a| ^ 6) (x.F.energy.law (v i))) →
        Summable (fun i => ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i)) →
        let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
        ∃ u₁ u₂ : ℕ → x.H.E,
          (∀ i, Graph (x.F.energy.mult d) (v i) (u₁ i) ∧
            Graph (x.F.energy.mult (d ^ 2)) (v i) (u₂ i)) ∧
          let I := receiverDyadicAperture s (L * a / c.mass)
          let narrow (j : ℕ) (i : ℕ) :=
            receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) a (v i) (u₁ i) (u₂ i)
          let wide (j : ℕ) (i : ℕ) :=
            receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) a (v i) (u₁ i) (u₂ i)
          let N (j : ℕ) := ∑' i, (ev (narrow j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
          let W (j : ℕ) := ∑' i, (ev (wide j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
          |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (v i)) - r j * (N j - W j))| ≤
            C * ((∑' i, ‖v i‖ ^ 2) +
              D ^ 2 * ∑' i, ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i)) * (L ^ 2 / D) := by
  obtain ⟨C, hC, hTrace⟩ := receiverFiniteQuadraticTrace_budget (a₁ := a₁) h hSchedule ha₀ zero_le_one
  refine ⟨2 * C, by positivity, ?_⟩
  intro L a D hL ha hD v hv hInt hSix d
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hε : 1 / D ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hDp).mpr hD⟩
  obtain ⟨u₁, u₂, u₃, g, hg, hs, hbound, hGraphs, hEnvelope⟩ :=
    receiverCentered_envelope_scaled x.F.energy v hDp a hv hInt hSix
  refine ⟨u₁, u₂, fun i => ⟨(hGraphs i).1, (hGraphs i).2.1⟩, ?_⟩
  refine (hTrace hL ha hε v u₁ u₂ u₃ g hg hs hbound hGraphs).trans ?_
  calc
    _ ≤ C * (2 * ((∑' i, ‖v i‖ ^ 2) +
        D ^ 2 * ∑' i, ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i))) * (1 / D) * L ^ 2 := by
      gcongr
    _ = _ := by ring

/-- The literal finite receiver trace admits the two quadratic window
columns with an inverse-length error controlled by the sixth spectral
moment and the total column mass. The second spectral insertion is
taken on the same entered column as the first. -/
theorem receiverFiniteQuadraticTrace_of_moment (h : Windows b)
    (hSchedule : ∀ j ≥ s.floor, s.χ j = fun t => normalizedScheduleGate (t / r j))
    {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) :
    ∃ C ≥ (0 : ℝ), ∀ {L a : ℝ}, 1 ≤ L → a ∈ Set.Icc a₀ a₁ →
      ∀ v : ℕ → x.H.E, Summable (fun i => ‖v i‖ ^ 2) →
        (∀ i, Integrable (fun t => |t / L - a| ^ 6) (x.F.energy.law (v i))) →
        Summable (fun i => ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i)) →
        let d (t : ℝ) := ((t / L - a : ℝ) : ℂ)
        ∃ u₁ u₂ : ℕ → x.H.E,
          (∀ i, Graph (x.F.energy.mult d) (v i) (u₁ i) ∧
            Graph (x.F.energy.mult (d ^ 2)) (v i) (u₂ i)) ∧
          let I := receiverDyadicAperture s (L * a / c.mass)
          let narrow (j : ℕ) (i : ℕ) :=
            receiverWindowQuadratic (fun t => s.χ j (L * t / c.mass)) a (v i) (u₁ i) (u₂ i)
          let wide (j : ℕ) (i : ℕ) :=
            receiverWindowQuadratic (fun t => h.ξ ((L * t / c.mass) / r j)) a (v i) (u₁ i) (u₂ i)
          let N (j : ℕ) := ∑' i, (ev (narrow j i) ((h.fit j).bounded (fun t => (h.clip j t : ℂ)))).re
          let W (j : ℕ) := ∑' i, (ev (wide j i) (((((r j)⁻¹ : ℝ) : ℂ) ^ 2) • h.correction j)).re
          |L * c.mass * ∑ j ∈ I, ((∑' i, corrected h j (v i)) - r j * (N j - W j))| ≤
            C * ((∑' i, ‖v i‖ ^ 2) +
              L ^ 6 * ∑' i, ∫ t, |t / L - a| ^ 6 ∂x.F.energy.law (v i)) / L := by
  obtain ⟨C, hC, hTrace⟩ := receiverFiniteQuadraticTrace_of_scaledMoment (a₁ := a₁) h hSchedule ha₀
  refine ⟨C, hC, ?_⟩
  intro L a hL ha v hv hInt hSix d
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨u₁, u₂, hGraphs, hB⟩ := hTrace hLp ha (one_le_pow₀ (n := 3) hL) v hv hInt hSix
  refine ⟨u₁, u₂, hGraphs, hB.trans_eq ?_⟩
  rw [← pow_mul, show L ^ 2 / L ^ 3 = 1 / L by field_simp]
  ring

end QG.Scalar.Integration
