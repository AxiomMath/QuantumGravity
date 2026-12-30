import QG.Scalar.Scattering.Trees.Vertices.Five
import QG.Scalar.Scattering.Trees.Vertices.Normalized
import QG.Scalar.Scattering.Trees.Vertices.Polarization
import QG.Scalar.Scattering.Trees.Vertices.Projection

/-! Normalized, nonnegative ordered packets in arbitrary small hard balls
at the specified recoil configuration. -/

noncomputable section
open scoped Classical
namespace QG.Scalar.Scattering
open ScalarModel

private theorem fiveIn_injective (d η : ℝ) (hd : 0 < d) :
    Function.Injective (fiveIn d η) := by
  have hne : fiveIn d η 0 ≠ fiveIn d η 1 := by
    intro he
    change d • axis 2 = (-d) • axis 2 at he
    have hcoord := congrArg (fun v : Space3 => v 2) he
    simp [axis] at hcoord
    linarith
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne]

private def scalarFactors : Fin 2 → Amp :=
  fun _ _ a => if a = sc then 1 else 0

private theorem scalar_product (A : Shell 2 → ℝ) (k : Shell 2) (i : Spins 2) :
    productPacket A scalarFactors k i = if allScalar i then (A k : ℂ) else 0 := by
  by_cases h : allScalar i
  · simp [productPacket, scalarFactors, h, show ∀ j, i j = sc from h]
  · rw [ite_eq_right h, productPacket]
    obtain ⟨j, hj⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [scalarFactors, hj]), mul_zero]

theorem five_packets {c : Constants} {x : Realized c} (p : Packets x) (d δ : ℝ)
    (hd : 0 < d) (hδ : 0 < δ)
    (h : Hard (Metric.closedBall (fiveIn d (199/10000)) δ)
      (Metric.closedBall (fiveOut d (199/10000)) δ)) :
    ∃ u v, aroundFive d (199/10000) δ u v ∧ ‖p.inject 2 u‖ = 1 ∧ ‖p.inject 3 v‖ = 1 := by
  let η : ℝ := 199 / 10000
  let f : Fin 3 → Amp :=
    fun l k a => traceWith (basisMode k a).1 (fiveScreen η (.inr l)).1
  obtain ⟨_, _, b, hb, hu, hv, _⟩ := h
  have h1 := fun q hq i => norm_pos_iff.mp (hb.trans_le ((hu q hq).1 i))
  have h2 := fun q hq i => norm_pos_iff.mp (hb.trans_le ((hv q hq).1 i))
  obtain ⟨A, hA, hA₀, hsA, hcA, hnA⟩ :=
    normalized_product p (fiveIn d η) (fiveIn_injective d η hd) δ hδ h1 scalarFactors
      (fun _ _ _ _ _ => contDiffAt_const)
      (fun _ _ _ => by simp [Screen, scalarFactors, tt, sc])
      (fun _ => sc) (by simp [scalarFactors])
  obtain ⟨B, hB, hB₀, hsB, hcB, hnB⟩ :=
    normalized_product p (fiveOut d η) (fiveOut_injective d hd) δ hδ h2 f
      (fun _ k hk a m => smooth_traceWith k hk _ a m)
      (fun _ k hk => screen_traceWith k hk _)
      (fun _ => tt 2 2) (traceWith_fiveOut_nonzero d hd)
  exact ⟨productPacket A scalarFactors, productPacket B f,
    ⟨hsA, hsB, hcA, hcB, A, B, scalar_product A, fun _ _ => rfl, hA, hB, hA₀, hB₀⟩, hnA, hnB⟩

end QG.Scalar.Scattering
