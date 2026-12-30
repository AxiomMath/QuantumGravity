import QG.Witness.Partition
import QG.Witness.TestFields

/-! Volumes I and V · A common continuation on the entire joint output contracts the
operational error. The records can be continuous and the terminal observable can depend on
all of them. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology Classical
namespace QG.Witness
open ScalarModel Recognition

variable {H K : Hilbert} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {V W : Ensemble H X} {δ : ℝ} {D : Set X} {n : ℕ}

namespace Ensemble

theorem evaluateOn (V : Ensemble H X) (hd : MeasurableSet D) (T : Op H) :
    V.evaluate (D.indicator (fun _ => T)) = V.read D T := by
  have he (x) : (V.state x).read (D.indicator (fun _ => T) x) =
      D.indicator (fun z => (V.state z).read T) x := by
    by_cases h : x ∈ D
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    simp [Set.indicator_of_notMem h,Density.read]
  simp only [evaluate,he,integral_indicator hd,read]

theorem evaluateSign (V : Ensemble H X) (hd : MeasurableSet D) :
    V.evaluate (D.piecewise (fun _ => 1) (fun _ => -1)) = (2 * V.law.real D - 1 : ℝ) := by
  let A : X → Op H := D.piecewise (fun _ => 1) (fun _ => -1)
  have he (x) : (V.state x).read (A x) =
      D.indicator (fun _ => (2 : ℂ)) x - 1 := by
    change readFunctional (V.state x) _ = _
    have h1 : readFunctional (V.state x) 1 = 1 := readOne _
    by_cases h : x ∈ D
    · rw [show A x = 1 from Set.piecewise_eq_of_mem _ _ _ h, h1, Set.indicator_of_mem h]
      norm_num
    rw [show A x = -1 from Set.piecewise_eq_of_notMem _ _ _ h, map_neg,h1,
      Set.indicator_of_notMem h,zero_sub]
  change (∫ x, (V.state x).read (A x) ∂V.law) = _
  simp_rw [he]
  rw [integral_sub ((integrable_const _).indicator hd) (integrable_const _),
    integral_indicator hd,setIntegral_const,integral_const]
  simp [Complex.real_smul,mul_comm]

end Ensemble

namespace ReadingBound

theorem event (h : ReadingBound V W δ) (hd : MeasurableSet D) {T : Op H} (ht : ‖T‖ ≤ 1) :
    ‖V.read D T - W.read D T‖ ≤ δ := by
  rw [← Ensemble.evaluateOn V hd,← Ensemble.evaluateOn W hd]
  apply h
  · intro u v
    have he (x : X) : ⟪u,D.indicator (fun _ => T) x v⟫_ℂ =
        D.indicator (fun _ => ⟪u,T v⟫_ℂ) x := by
      by_cases hx : x ∈ D <;> simp [hx]
    simp_rw [he]
    exact measurable_const.indicator hd
  exact fun x => (norm_indicator_le_norm_self _ _).trans ht

/-- Total variation uses half the unhalved predual bound. -/
theorem records (h : ReadingBound V W δ) (hd : MeasurableSet D) :
    |V.law.real D - W.law.real D| ≤ δ / 2 := by
  have hs : ‖V.evaluate (D.piecewise (fun _ => 1) (fun _ => -1)) -
      W.evaluate (D.piecewise (fun _ => 1) (fun _ => -1))‖ ≤ δ := by
    apply h
    · intro u v
      have he (x : X) : ⟪u,(D.piecewise (fun _ => (1 : Op H)) (fun _ => -1) x) v⟫_ℂ =
          D.piecewise (fun _ => ⟪u,v⟫_ℂ) (fun _ => -⟪u,v⟫_ℂ) x := by
        by_cases hx : x ∈ D <;> simp [Set.piecewise,hx]
      simp_rw [he]
      exact Measurable.piecewise hd measurable_const measurable_const
    intro x
    by_cases hx : x ∈ D <;> simp only [Set.piecewise, hx, ite_true, ite_false, norm_neg] <;>
      exact ContinuousLinearMap.norm_id_le
  rw [V.evaluateSign hd,W.evaluateSign hd,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos zero_lt_two] at hs
  rwa [le_div_iff₀' zero_lt_two]

variable [StandardBorelSpace X] [StandardBorelSpace Y]

theorem initialBound (x : X) {ρ σ : State H} (h : predual ρ σ ≤ δ) :
    ReadingBound (initial x ρ) (initial x σ) δ := by
  intro A _ hb
  simp only [Ensemble.evaluate,initial,integral_dirac]
  exact le_trans (predualBound ρ σ zero_lt_one (hb x)) ((one_mul _).trans_le h)

theorem next (h : ReadingBound V W δ) (I : Instrument H K X Y) :
    ReadingBound (advance V I) (advance W I) δ := by
  apply readingBoundOfSimple
  intro A hA
  rw [Ensemble.evaluate,Ensemble.evaluate,partitionRead I A V,partitionRead I A W]
  exact h (partitionPull I A) (partitionMeas I A) (partitionBound I A hA)

theorem follow (h : ReadingBound V W δ) (P : Adaptive H X K Y n) :
    ReadingBound (P.run V) (P.run W) δ := by
  induction P with
  | done => exact h
  | step I _ ih => exact ih (h.next I)

end ReadingBound

theorem Adaptive.contract [StandardBorelSpace X] [StandardBorelSpace Y]
    (P : Adaptive H X K Y n) (x : X) (ρ σ : State H) :
    ReadingBound (P.output x ρ) (P.output x σ) (predual ρ σ) :=
  (ReadingBound.initialBound x le_rfl).follow P

end QG.Witness
