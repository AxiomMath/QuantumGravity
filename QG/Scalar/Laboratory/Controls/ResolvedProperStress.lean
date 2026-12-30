import QG.Scalar.Laboratory.Controls.ProperBallPrice
import QG.Scalar.Laboratory.Controls.ProperStressColumns
import QG.Scalar.Laboratory.Controls.ProperStressPresentation
import QG.Scalar.Laboratory.Controls.ProperStressRows

/-! Proper stress and the strict cost on every ball of the resolved bin. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Canonical.AppliedStress

/-- Resolve the physical history at the marked date from the actual
proper stress bound on one reached presentation. The same averages
read every equivalent presentation at every resolution. The supplied
metric and the stress envelope determine the price for all centres
and all radii in the full dyadic interval. -/
theorem resolvedHistory_of_uniform_stress {c : Constants} {x : Realized c}
    {R : Smoothing} {C d S outer ε t : ℝ} {I : Set ℝ} {g : Metric4}
    (H : History x R C (d*c.length) I g) {σ : State x.H} (ht : t*c.length ∈ I)
    {T : Function3} (hT : Measurable T)
    (hS : 1 ≤ S) (hd : 0 < d) (ho : 0 < outer) (hε : ε ≤ 3/5)
    (hg : ∀ i j, Continuous (fun y : Space3 => g (t*c.length,y) i j))
    (hflat : ∀ y : Space3, ∀ i j, |g (t*c.length,y) i j - flat4 i j| ≤ 3/16)
    (hC : 3584 * Real.pi * outer^2 / 3 ≤ C)
    (hStrict : C*c.G*S^(-0.4 : ℝ)*(S/d)^2 < 1/10)
    (hRead : ∀ y, 0 ≤ T y ∧ d^2*T y ≤ S^(-1+ε))
    (hRows : ∀ r,
      let L := H.clock (t*c.length,r) ht
      ∃ D : ReachedColumns L σ, ∀ i j,
        meanSquare (H.mean (t*c.length,r) ht (Width.main (d*c.length))) D i j ≤
          ENNReal.ofReal ((T r / c.length^2)^2))
    (hDense : ∀ r, let L := H.clock (t*c.length,r) ht
      Dense (transported x (t*c.length) L.kernel L.date : Set x.H.E))
    (hMeas : ∀ r, let L := H.clock (t*c.length,r) ht
      ∀ ρ i j (v : transported x (t*c.length) L.kernel L.date) k,
        AEStronglyMeasurable (cutIntegrand H.table L ρ i j v k) volume) :
    H.Resolved S outer ε t σ := by
  refine ⟨ht, T, ?_, resolved_price_of_uniform_stress hS hd ho hε hg hflat hT hRead hC hStrict⟩
  intro r
  let L := H.clock (t*c.length,r) ht
  have checks {τ : State x.H} (D : ReachedColumns L τ) : SquareChecks H.table L D := by
    intro ρ i j
    obtain ⟨M, _, hM⟩ := H.bound ρ
    exact squareRows_of_cut_measurable D hM i j (fun k n => hMeas r ρ i j (D.col n) k)
  obtain ⟨D, hD⟩ := hRows r
  refine ⟨(hRead r).1, (hRead r).2, D, checks D, hD, ?_⟩
  intro τ he
  obtain ⟨E, _⟩ := reachedColumns_of_same_read D (fun P => (he P).symm)
  refine ⟨E, checks E, fun ρ i j => ?_⟩
  obtain ⟨M, hM, hBound⟩ := H.bound ρ
  exact properMeanSquare_eq_of_read (H.mean (t*c.length,r) ht ρ) E D hM hBound i j
    (checks E ρ i j).some (checks D ρ i j).some (hDense r) he

end QG.Scalar.Laboratory
