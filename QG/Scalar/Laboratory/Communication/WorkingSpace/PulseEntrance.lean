import QG.Scalar.Laboratory.Communication.WorkingSpace.PulseBand
import QG.Scalar.Laboratory.Communication.WorkingSpace.RowComparison
import QG.Scalar.Laboratory.Communication.WorkingSpace.ColumnOrders

/-! The rapid difference between two pulse preparations survives the
packet read, zero padding, band selection and the requested projection. -/

noncomputable section
open Filter Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel ScalarModel.Lab Boson OccupationSeries
open private rapidCost_absorb from QG.Scalar.Laboratory.Communication.WorkingSpace.RowComparison

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem zeroExtendColumn_dilate (S : Sectors x.H) (j : ℕ)
    (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) (u : (ι → ℕ) → x.H.E) :
    (fun i => S.scaling (physicalS j) (zeroExtendColumn e u i)) =
      zeroExtendColumn e (fun b => S.scaling (physicalS j) (u b)) := by
  funext i
  unfold zeroExtendColumn
  split_ifs <;> simp

/-- Four extra inverse powers cover both placement losses at the initial date. -/
theorem uniform_pulseEntrance {R : ℕ → ℝ} (hR : RapidError R)
    (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {c : Constants} {x : Realized c} {S : Sectors x.H}
      {w : Field x} {ι' : Type} {A : OscFrame w ι'} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε) {T : x.H.E →L[ℂ] FrameSpace x.H},
      BandReader x S j T →
      ∀ (v u : (ι → ℕ) → x.H.E), (∀ b, ‖v b - x.J (u b)‖ ≤ R j * decay b) →
      ∀ (ρ τ : State x.H),
        ρ.vec = zeroExtendColumn e
          (fun b => x.J (T.adjoint ((packet_vector_memLp U.E j (x.J.symm (v b))).toLp _))) →
        τ.vec = zeroExtendColumn e u →
        FrameEstimate U.labels U.P (fun i X => packet U.E j X • τ.vec i) (rapidCost j (N+4)) →
        ColumnComparison U (-physicalS j) ρ.vec (fun i X => packet U.E j X • τ.vec i)
          (rapidCost j N) := by
  have hRate := (hR.sq.mul_left (PolynomialPrice.const (ResetGraph.squareFactor ι))).bound (N+4)
  filter_upwards [hRate, RapidError.invScale.bound (N+4), eventually_ge_atTop 4]
    with j hRate' hScale hj c x S w ι' A ε U T hT v u hDiff ρ τ hρ hτ hFrame
  let E := rapidCost j (N+4)
  have hLoss : bandLoss j E ≤ 4 * E := by
    have hS : 1 ≤ physicalS j := one_le_pow₀ (by norm_num)
    have h : ENNReal.ofReal ((physicalS j)^(-4 : ℤ)) ≤ E := by
      apply ENNReal.ofReal_le_ofReal
      refine (zpow_le_zpow_right₀ hS (by norm_num : (-4 : ℤ) ≤ -1)).trans ?_
      rw [zpow_neg_one]
      exact hScale
    exact (mul_le_mul_right (add_le_add le_rfl h) 2).trans_eq (by ring)
  rw [hτ] at hFrame ⊢
  have h : centreColumnError (x.J.symm ∘ ρ.vec)
      (bandLift T (-physicalS j) j hFrame.finite) ≤ E := by
    rw [hρ]
    exact (hT.zeroExtendColumn_centreColumnError U.E e v u hDiff).trans
      (ENNReal.ofReal_le_ofReal hRate')
  apply (hT.compare hFrame h).enlarge
  refine (mul_le_mul_right (add_le_add le_rfl hLoss) 2).trans (le_trans ?_ (rapidCost_absorb hj))
  have hh : (10 : ℝ≥0∞) ≤ 100 := by norm_num
  exact le_trans (le_of_eq (by ring : 2 * (E + 4 * E) = 10 * E)) (mul_le_mul_left hh E)

theorem eventually_pulseEntrance (S : Sectors x.H) {R : ℕ → ℝ} (hR : RapidError R)
    (e : ℕ ≃ ((ι ⊕ Fin 40) → ℕ)) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {w : Field x} {ι' : Type} {A : OscFrame w ι'} {ε : ℝ}
      (U : Canonical.Timing.StockBand A j ε) {T : x.H.E →L[ℂ] FrameSpace x.H},
      BandReader x S j T →
      ∀ (v u : (ι → ℕ) → x.H.E), (∀ b, ‖v b - x.J (u b)‖ ≤ R j * decay b) →
      ∀ (ρ τ : State x.H),
        ρ.vec = zeroExtendColumn e
          (fun b => x.J (T.adjoint ((packet_vector_memLp U.E j (x.J.symm (v b))).toLp _))) →
        τ.vec = zeroExtendColumn e u →
        FrameEstimate U.labels U.P (fun i X => packet U.E j X • τ.vec i) (rapidCost j (N+4)) →
        ColumnComparison U (-physicalS j) ρ.vec (fun i X => packet U.E j X • τ.vec i)
          (rapidCost j N) := by
  filter_upwards [uniform_pulseEntrance hR e N] with j hj
  exact hj (x := x) (S := S)

theorem CoveredFrames.entrance {w : Field x} {ι' I : Type} {A : OscFrame w ι'}
    {j N : ℕ} {ε : ℝ} {U : Canonical.Timing.StockBand A j ε}
    {τ : I → State x.H} {V : Set (Op x.H)}
    (h : CoveredFrames U N τ V) (s : I) :
    FrameEstimate U.labels U.P (fun i X => packet U.E j X • (τ s).vec i) (rapidCost j N) := by
  have hS : 0 < physicalS j := by unfold physicalS; positivity
  have hF := h s 1 (mem_insert _ _) (-physicalS j) ⟨le_rfl, by linarith⟩ 0 (by rw [abs_zero]; positivity)
  rw [afterRow_one, ← flight_lowColumn, sub_self, flight_zero] at hF
  exact hF

end QG.Scalar.Measurements.Laboratory
