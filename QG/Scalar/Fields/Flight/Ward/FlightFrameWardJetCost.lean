import QG.Scalar.Fields.Flight.Time.FlightFrameTimeUniformCurve

noncomputable section
open Set
namespace QG.Scalar.Fields
open ScalarModel Canonical Canonical.TangentBuffer QG.Scalar.Geometry

set_option autoImplicit false

theorem flight_frame_ward_cost (c : Constants) {ι : Type} (n : ℕ)
    (F : Label → ℕ → ι → ℝ)
    (scale : ∀ a > (0:ℝ), ∀ w k i, F (a • w) k i = a * F w k i)
    (bound : ∀ w : ℝ → Label, SmoothFamily (fun t => energyData c (w t)) univ →
      ∀ k : ℕ, ∃ C ≥ (0:ℝ), ∀ t ∈ Icc (0:ℝ) 4, ∀ i, F (w t) k i ≤ C) :
    ∃ m : ℕ, ∃ A ≥ (0:ℝ), ∀ w : Label, ∀ k ≤ n, ∀ i,
      F w k i ≤ A * xNorm m (energyData c w) := by
  let G (w _u : Label) (j : Fin (n+1) × ι) := F w j.1 j.2
  have hScale (a : ℝ) (ha : 0 < a) (w u : Label) (j : Fin (n+1) × ι) :
      G (a • w) (a • u) j = a * G w u j :=
    scale a ha w j.1 j.2
  have hBound (w u : ℝ → Label) (hw : SmoothFamily (fun t => energyData c (w t)) univ)
      (_hu : SmoothFamily (fun t => energyData c (u t)) univ) :
      ∃ C : ℝ, ∀ t ∈ Icc (0:ℝ) 4, ∀ s ∈ Icc (0:ℝ) 4, ∀ j, G (w t) (u s) j ≤ C := by
    choose C hC hEstimate using fun k : Fin (n+1) => bound w hw k
    refine ⟨∑ k, C k, fun t ht s _ j => ?_⟩
    exact (hEstimate j.1 t ht j.2).trans
      (Finset.single_le_sum (fun k _ => hC k) (Finset.mem_univ j.1))
  obtain ⟨m,C,hC,hEstimate⟩ := flight_frame_time_uniform_curve c G hScale hBound
  refine ⟨m,2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro w k hk i
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := (C+1) / ε
  have ha : 0 < a := div_pos (by linarith only [hC]) hε
  have hPrice : a * ε = C+1 := div_mul_cancel₀ _ hε.ne'
  have h := hEstimate (a • w) (a • w) (⟨k,Nat.lt_succ_of_le hk⟩,i)
  change F (a • w) k i ≤ C * (1 + xNorm m (energyData c (a • w)) +
    xNorm m (energyData c (a • w))) at h
  rw [scale a ha,energyData_smul,xNorm_smul a (CarrierLabels.smoothLabels c w m),abs_of_pos ha] at h
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [h,hPrice]

end QG.Scalar.Fields
