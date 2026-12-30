import QG.Canonical.AppliedStress
import QG.Scalar.Integration.Propagation.RegisteredJointMarginals
import QG.Scalar.Integration.Emission.RegisteredSignedWait

/-! One incoming joint graph order supplies the fifth-power square
columns and a dense transported domain for the full signed wait group. -/

noncomputable section

open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Canonical.AppliedStress
open QG.Spectral (graphExists powerSelfAdjoint)

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

private theorem mem_transported_of_all_waits {v : x.H.E} {t : ℝ} {kernel date : ℝ → ℝ}
    (hv : ∀ s : ℝ, x.wait s v ∈ fifth x) :
    v ∈ transported x t kernel date := by
  apply (Submodule.mem_iInf _).mpr
  rintro ⟨s, _⟩
  exact hv (date s - t)

/-- At a fixed incoming joint order, the same constant bounds the two
ordinary fifth graphs after every signed wait and the square-column
norm at every proper support date. The input graphs are on the original
reached columns before these waits. -/
theorem registered_fifth_transport (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    let A := S.jointEnergy c.hbar 1
    ∃ q K : ℝ, 0 ≤ q ∧ 0 < K ∧
      (∀ (t : ℝ) (v y : x.H.E), Graph (A.power q) (x.J.symm v) y →
        ∃ u : fifth x, u.val = x.wait t v ∧ weight x u ≤ K * ‖y‖) ∧
      ∀ {R : Smoothing} {I : Set ℝ} {d : ℝ} {g : Metric4} {p : Four}
        (L : Clock R I d g p) (σ : State x.H) {B : ℝ} (y : ℕ → x.H.E),
        (∀ i, Graph (A.power q) (x.J.symm (σ.vec i)) (y i)) →
        Summable (fun i => ‖y i‖^2) → (∑' i, ‖y i‖^2) ≤ B^2 →
        ∃ D : ReachedColumns L σ, D.bound ≤ (K * B)^2 := by
  dsimp only
  obtain ⟨q, M, hq, hM, hWait⟩ := hOrders.jointWait S hF (p := 5) (by norm_num)
  let K := 2 * M
  have hK : 0 < K := mul_pos (by norm_num) hM
  have hFifth (t : ℝ) (v y : x.H.E)
      (hy : Graph ((S.jointEnergy c.hbar 1).power q) (x.J.symm v) y) :
      ∃ u : fifth x, u.val = x.wait t v ∧ weight x u ≤ K * ‖y‖ := by
    obtain ⟨z, hz, hzb⟩ := hWait t _ _ hy
    rw [x.J.apply_symm_apply] at hz
    have hMarginal :
        x.F.number.graphBound 5 (x.J.symm (x.wait t v)) ‖z‖ ∧
          x.F.energy.graphBound 5 (x.J.symm (x.wait t v)) ‖z‖ := by
      rw [hF]
      exact QG.Scalar.Integration.JointOrders.marginals c.quantum (by norm_num) hz
    obtain ⟨⟨a, ha, hab⟩, ⟨b, hb, hbb⟩⟩ := hMarginal
    let u : fifth x := ⟨x.wait t v, ha.choose, hb.choose⟩
    have hw : weight x u = ‖a‖ + ‖b‖ := by
      unfold weight
      rw [QG.Recognition.graphValue ha _, QG.Recognition.graphValue hb _]
    refine ⟨u, rfl, ?_⟩
    calc
      weight x u = ‖a‖ + ‖b‖ := hw
      _ ≤ ‖z‖ + ‖z‖ := add_le_add hab hbb
      _ ≤ K * ‖y‖ := by
        rw [← two_mul, show K * ‖y‖ = 2 * (M * ‖y‖) by simp only [K, mul_assoc]]
        exact mul_le_mul_of_nonneg_left hzb (by norm_num)
  refine ⟨q, K, hq, hK, hFifth, ?_⟩
  intro R I d g p L σ B y hy hSum hCap
  let col (i : ℕ) : transported x p.1 L.kernel L.date := ⟨σ.vec i, by
    apply mem_transported_of_all_waits
    intro t
    obtain ⟨u, hu, _⟩ := hFifth t (σ.vec i) (y i) (hy i)
    exact hu ▸ u.property⟩
  refine ⟨⟨col, fun _ => rfl, (K * B)^2, sq_nonneg _, fun s hs => ?_⟩, le_rfl⟩
  have hPoint (i : ℕ) :
      weight x (onColumn L (col i) s hs)^2 ≤ K^2 * ‖y i‖^2 := by
    obtain ⟨u, hu, hWeight⟩ := hFifth (L.date s - p.1) (σ.vec i) (y i) (hy i)
    have hColumn : onColumn L (col i) s hs = u := Subtype.ext hu.symm
    rw [hColumn, ← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hWeight _
  have hMajor := hSum.mul_left (K^2)
  have hSummable := hMajor.of_nonneg_of_le (fun _ => sq_nonneg _) hPoint
  refine ⟨hSummable, (hSummable.tsum_le_tsum hPoint hMajor).trans ?_⟩
  rw [tsum_mul_left, mul_pow K B 2]
  exact mul_le_mul_of_nonneg_left hCap (sq_nonneg K)

/-- The transported intersection is dense for arbitrary kernel and date
functions. One conjugated joint power domain works for every support,
because its vectors enter the two fifth graphs at every signed time. -/
theorem dense_transported_of_registeredCutOrders (hOrders : QG.Scalar.Integration.RegisteredCutOrders x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (t : ℝ) (kernel date : ℝ → ℝ) :
    Dense (transported x t kernel date : Set x.H.E) := by
  obtain ⟨q, _, _, _, hFifth, _⟩ := registered_fifth_transport hOrders S hF
  have hDense := (powerSelfAdjoint (S.jointEnergy c.hbar 1) q).dense_domain
  apply (x.J.surjective.denseRange.dense_image x.J.continuous hDense).mono
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨y, hy⟩ := graphExists.mp hv
  apply mem_transported_of_all_waits
  intro s
  obtain ⟨u, hu, _⟩ := hFifth s (x.J v) y (by simpa only [x.J.symm_apply_apply] using hy)
  exact hu ▸ u.property

end QG.Scalar.Measurements.Laboratory
