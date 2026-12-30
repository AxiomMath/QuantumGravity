import QG.Scalar.Laboratory.Paths.PathRegisteredPrice

/-! The pre-meter price and the export on the entire signed reset window. -/

noncomputable section

open Filter
open scoped Topology ENNReal

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Paths Boson Witness QG.Scalar.Laboratory
open private prefix_mono from QG.Scalar.Laboratory.Paths.PathPaidReset
open private PathTrials.reading_cost_mono from QG.Scalar.Laboratory.Paths.PathTrials

set_option autoImplicit false
set_option maxHeartbeats 700000

variable {c : Constants} {x : Realized c} {f : Factors x}
    {w : Field x} {l : Layout} {r : ℝ} {R : Reset l r c}

/-- A single budget on the actual family pays the four loaded stocks,
all partial exchanges and every flag at every intermediate signed date.
The estimate is uniform in σ, including reversal. -/
theorem short_paid_cost (hf : Assigned x f) (ho : QG.Scalar.Integration.RegisteredCutOrders x)
    (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (hs : x.F = S.fock c.hbar)
    (upper : PathUpperCore x) (graph : PathOpeningGraph w S l r) (P : PathPaidReset w R)
    {sizes : ℕ → ℝ} {h : ℕ → Path → Test} {b : ℕ → ℝ}
    (herr : ErrorClass sizes h b) {T : ℝ} (hT : 0 < T) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ p : 8 < sizes n,
      let s := P.stored (sizes n) p
      Canonical.Gate.PrefixCost s (h n) C ∧
      ∀ σ : ℝ, |σ| ≤ T+1 →
        (∀ i : Path, (inFrame x.J.symm (inFrame
          ((load w l r (sizes n) (h n) i).trans (x.wait (σ / sizes n)))
          (P.stock (sizes n) p))).mean x.F.energy ≤ ENNReal.ofReal (C * sizes n)) ∧
        Canonical.Paths.readingCost s (h n) (σ / sizes n) C := by
  have loaded := P.loadedRms_of_openingGraph S A B hx graph
    (P.blankMoments_of_assigned hf S A B hx hs)
  have wait := P.waitPrice_of_loadedRms (ho.inverse (1/2) (by norm_num)) loaded
  have zero : ErrorClass sizes h 0 := ⟨herr.1, by simp, herr.2.2⟩
  obtain ⟨M,hM,cost⟩ := wait sizes h 0 zero (T+1) (by positivity)
  obtain ⟨K,hK,initial⟩ := P.prices sizes h b herr
  obtain ⟨C₀,hC₀,form⟩ := upper.form
  obtain ⟨D,_,read⟩ := pathExport_readingCost w R S A B hx hs hC₀ hM form
  let C := max K (max M D)
  have hMC : M ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hDC : D ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hK.trans_le (le_max_left _ _),?_⟩
  filter_upwards [initial,cost] with n paid test p s
  have hL : 1 ≤ sizes n := by linarith only [p]
  have hPos := zero_lt_one.trans_le hL
  refine ⟨prefix_mono (paid p).1 hPos (le_max_left _ _),?_⟩
  intro σ hσ
  have cut := test p σ hσ
  simp only [Pi.zero_apply,add_zero] at cut
  exact ⟨fun i => (cut i).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMC hPos.le)),
    PathTrials.reading_cost_mono
      (read hL s (P.stock _ p) (P.reduced _ p) (h n) (σ / sizes n) cut) hPos.le hDC⟩

end QG.Scalar.Fields
