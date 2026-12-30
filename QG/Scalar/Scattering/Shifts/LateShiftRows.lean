import QG.Scalar.Scattering.Shifts.LateSpatialSlot

/-! Return all physical spin rows and their adjoints through one finite
cut. The cost depends on the occupation bound before either date. -/

noncomputable section
open Filter Set MeasureTheory ContinuousLinearMap
open scoped ENNReal Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass Canonical.HardShift

open private lateShiftSum from QG.Scalar.Scattering.Shifts.LateShiftLift

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 140000

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : SFinite sampleMeasure := by unfold sampleMeasure; infer_instance
private local instance : SFinite occupationLegMeasure := by unfold occupationLegMeasure; infer_instance
private local instance : SFinite hardShiftOutgoingFibreMeasure := by
  unfold hardShiftOutgoingFibreMeasure
  infer_instance

variable {c : Constants} {x : Realized c} {J : ℕ} {t E ε D L : ℝ}

private def lateShiftCost (J : ℕ) (P : ℕ → ℝ) (z : ℕ → ℂ) (w : ℂ) :=
  ∑ n ∈ Finset.range (J-2), ‖z n‖ * Fintype.card (Spins n) * ‖w‖ *
    Fintype.card (Spins 3) * Fintype.card (Fin 2) * Fintype.card (Spins 2) * P n

private theorem late_shift_sum (P : ℕ → ℝ) (z : ℕ → ℂ) (w : ℂ)
    (V : ∀ n, Spins n → Spins 3 → Fin 2 → Spins 2 → x.H.E)
    (h : ∀ n ∈ Finset.range (J-2), ∀ b a i s,
      LateManyApprox x J t E (P n*ε) (P n*D) (P n*L) (V n b a i s)) :
    let C := lateShiftCost J P z w
    LateManyApprox x J t E (C*ε) (C*D) (C*L) (∑ n ∈ Finset.range (J-2), z n •
      ∑ b, w • ∑ a, ∑ i, ∑ s, V n b a i s) := by
  intro C
  have hsum := LateManyApprox.sum (Finset.range (J-2)) (fun n hn =>
    (LateManyApprox.sum_const Finset.univ fun b _ =>
      (LateManyApprox.sum_const Finset.univ fun a _ =>
        LateManyApprox.sum_const Finset.univ fun i _ =>
          LateManyApprox.sum_const Finset.univ fun s _ => h n hn b a i s).smul w).smul (z n))
  simpa only [C,lateShiftCost,Finset.sum_mul,Finset.card_univ,mul_assoc] using hsum

private theorem late_skew_approx (R : Op x.H) (u : x.H.E) (F G : ℝ)
    (h₁ : LateManyApprox x J t E (F*ε) (F*D) (F*L) (R u))
    (h₂ : LateManyApprox x J t E (G*ε) (G*D) (G*L) (R.adjoint u)) :
    LateManyApprox x J t E ((F+G)*ε) ((F+G)*D) ((F+G)*L)
      ((R - R.adjoint : Op x.H) u) := by
  rw [sub_apply,sub_eq_add_neg,add_mul,add_mul,add_mul]
  simpa only [norm_neg,norm_one,one_mul,neg_one_smul] using h₁.add (h₂.smul (-1))

private theorem late_shift_both (P Q : ℕ → ℝ) (z : ℕ → ℂ) (w : ℂ) (u : x.H.E)
    (V : ∀ n, Spins n → Spins 3 → Fin 2 → Spins 2 → Op x.H)
    (h : ∀ n ∈ Finset.range (J-2), ∀ b a i s,
      LateManyApprox x J t E (P n*ε) (P n*D) (P n*L) (V n b a i s u))
    (h' : ∀ n ∈ Finset.range (J-2), ∀ b a i s,
      LateManyApprox x J t E (Q n*ε) (Q n*D) (Q n*L) ((V n b a i s).adjoint u)) :
    let R : Op x.H := lateShiftSum J z w V
    let C := lateShiftCost J P z w + lateShiftCost J Q (fun n => conj (z n)) (conj w)
    LateManyApprox x J t E (C*ε) (C*D) (C*L) ((R - R.adjoint : Op x.H) u) := by
  intro R C
  apply late_skew_approx R u
  · simp only [R,lateShiftSum,sum_apply,smul_apply]
    exact late_shift_sum P z w (fun n b a i s => V n b a i s u) h
  · simp only [R,lateShiftSum,map_sum,map_smulₛₗ,sum_apply,smul_apply]
    exact late_shift_sum Q (fun n => conj (z n)) (conj w)
      (fun n b a i s => (V n b a i s).adjoint u) h'

set_option maxHeartbeats 1200000 in
theorem late_shift_rows (c : Constants) (J : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} (ϑ : Cutoff)
      {H : ∀ n, Fin 2 → Spins 3 → Spins 2 →
        (Shell n × Space3) × HardShiftOutgoingFibre × Sample → ℂ}
      (h : ∀ n i a s, FieldFibreBound (fieldChartBase n) sampleMeasure
        hardShiftOutgoingFibreMeasure (H n i a s))
      {N : ℕ} {t E D L A η B : ℝ},
      0 ≤ A → 0 ≤ D → 0 ≤ L → 0 ≤ E → 2*E ≤ c.hbar → η ∈ Ioc (0 : ℝ) 1 →
      1 ≤ |t| *η^6 → L ≤ D*(|t| *η^3) →
      (∀ n i a s, LateSpatialFit c fieldShiftIn fieldShiftOut (H n i a s) A) →
      2*E < B → 2*E ≤ c.mass * Real.exp (-((J : ℝ)^2)) →
      ∀ {u : x.H.E}, LateManyWave x N t E D L u →
        let R : Op x.H := lateShiftLift ϑ B J (fun n i a s => (h n i a s).operator)
        LateManyApprox x J t (2*E) (C*(A*D*η)) (C*(A*D)) (C*(A*(D+L)/η^4))
          ((R - R.adjoint : Op x.H) u) := by
  choose P hP hp using late_spatial_slot c 0 1
  choose Q hQ hq using late_spatial_slot c 1 0
  let z (n : ℕ) := (RadialForms.coefficient 2 3 n : ℂ)
  let w := (Real.sqrt 3 : ℂ) * (↑(((2*Real.pi)^4)⁻¹ : ℝ) : ℂ)
  let F := lateShiftCost J P z w
  let G := lateShiftCost J Q (fun n => conj (z n)) (conj w)
  have hF : 0 ≤ F := Finset.sum_nonneg fun n _ =>
    mul_nonneg (by positivity) (hP n)
  have hG : 0 ≤ G := Finset.sum_nonneg fun n _ =>
    mul_nonneg (by positivity) (hQ n)
  refine ⟨F+G,add_nonneg hF hG,?_⟩
  intro x ϑ H h N t E D L A η B hA hD hL hE he hη ht hl hfit hB hcap u hu R
  let V (n : ℕ) (b : Spins n) (a : Spins 3) (i : Fin 2) (s : Spins 2) : Op x.H :=
    lateSpatialOp ϑ B J n b fieldShiftIn fieldShiftOut s a (h n i a s).operator
  refine late_shift_both (x := x) (J := J) (t := t) (E := 2*E) (ε := A*D*η)
    (D := A*D) (L := A*(D+L)/η^4) P Q z w u V ?_ ?_
  · intro n hn b a i s
    rw [Finset.mem_range] at hn
    exact hp n (h n i a s) ϑ b s a hA hD hL hE he hη ht hl (hfit n i a s) hB hcap
      (by omega) (by omega) hu
  · intro n hn b a i s
    rw [Finset.mem_range] at hn
    unfold V
    rw [lateSpatialOp_adjoint,FieldFibreBound.adjoint]
    exact hq n (h n i a s).transpose ϑ b a s hA hD hL hE he hη ht hl
      (hfit n i a s).transpose hB hcap (by omega) (by omega) hu

end QG.Scalar.Scattering
