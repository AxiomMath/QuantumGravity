import QG.Scalar.Scattering.LateTime.Groups.LateTableStep
import QG.Scalar.Scattering.LateTime.Groups.LateActiveCount
import QG.Scalar.Scattering.LateTime.Groups.LateLoopPair
import QG.Scalar.Scattering.LateTime.Groups.LateCountProducts

/-! Loop order by occupation alone. This applies at all dates, with no
angular truncation or principal substitution. -/

noncomputable section
open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.LateTable
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ} (T : LateTable p A ϑ d L B R)

theorem count (N : ℕ) (t : ℝ) (z : ↥(lateIndices L)) :
    (∀ M w, finiteCount x M w → finiteCount x (M + lateExcess z.val) (T.step N t z w)) ∧
    (∀ M w, finiteCount x M w → finiteCount x (M + lateExcess z.val) ((T.step N t z).adjoint w)) := by
  unfold step
  split
  · exact late_active_count (T.lift z.val.1 z.val.2.1 z.val.2.2) ϑ (width d) N (width_bounds d)
      (T.active_series z.val.1 z.val.2.1 z.val.2.2 N).1 t
  · simp [finiteCount]

include T in
/-- In a paired product with at least min r s vertices, the price of a
surviving word is at least r+s by transport of the two occupations. -/
theorem count_price (G : LowerClockGatedOperator p A ϑ d B) (hB : B ∈ Ioc 0 1) (hR : 0 ≤ R)
    {r s : ℕ} {u : Sector r} {v : Sector s}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    {N k : ℕ} (hL : N+k*(k+2) ≤ L) (t₀ t₁ : ℝ) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hk : min r s ≤ i+j) :
    ‖⟪lateProduct G N k t₁ j (p.inject s v),lateProduct G N k t₀ i (p.inject r u)⟫_ℂ‖ ≤
      ((Fintype.card ↥(lateIndices L) : ℝ) * R) ^ (i+j) * B ^ (r+s) *
        ‖p.inject r u‖ * ‖p.inject s v‖ := by
  rw [T.product G N k hL t₁ j hj,T.product G N k hL t₀ i hi]
  let M (a : ℕ) := N+(a+1)*(k+2)
  let U (a : Fin i) := T.step (M a.val) t₀
  let V (a : Fin j) := T.step (M a.val) t₁
  refine late_price_pair _ _ (r+s) (fun z : ↥(lateIndices L) => lateExcess z.val + 2)
    U V hB hR (fun a z => T.step_norm hB.1 hR _ _ z) (fun a z => T.step_norm hB.1 hR _ _ z) ?_
  intro z w hw
  exact late_count_products p hu hv (fun a => lateExcess (z a).val) (fun a => lateExcess (w a).val)
    (fun a => U a (z a)) (fun a => V a (w a)) (fun a => T.count _ _ (z a))
    (fun a => T.count _ _ (w a)) hk hw

end QG.Scalar.Scattering.LateTable
