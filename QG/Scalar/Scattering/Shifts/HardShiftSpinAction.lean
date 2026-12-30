import QG.Scalar.Scattering.Shifts.HardShiftTensorTransport
import QG.Scalar.Scattering.Shifts.HardShiftNull
import QG.Scalar.Scattering.LateTime.Groups.LogMassSpin

/-! The two hard spin slots in the physical shift. Cartesian columns
can be projected before transport, with exact equality on screened
input sections. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private hardShift_chart_complement_cone from QG.Scalar.Scattering.Shifts.HardShiftChart
open private incoming_eq_boostedRestPair from QG.Scalar.Scattering.Shifts.HardShiftNull

def hardShiftSpinMatrix (T : Space3 →ₗ[ℝ] Space3) : SpinMatrix
  | .inr _, .inr _ => 1
  | .inl (a,d), .inl (u,v) => ((T (axis a) u * T (axis d) v : ℝ) : ℂ)
  | _, _ => 0

theorem hardShiftSpinMatrix_action (T : Space3 →ₗ[ℝ] Space3) (f : Fibre) :
    spinAction (hardShiftSpinMatrix T) f = hardShiftTransportFibre T f := by
  funext a
  rcases a with ⟨u,v⟩ | ⟨⟩
  · change _ = hardShiftTransportFibre T f (tt u v)
    rw [spinAction, Fintype.sum_sum_type, Fintype.sum_prod_type, hardShiftTransportFibre_tensor]
    simp [hardShiftSpinMatrix, tt]
  · simp [spinAction, Fintype.sum_sum_type, hardShiftSpinMatrix, hardShiftTransportFibre, sc]

private theorem hardShiftChart_hardLeg (P : Four) (q : Space3)
    (hP : P ∈ futureCone) (hq : P - nullVec q ∈ futureCone) (n : Angle) (j : Fin 2) :
    hardShiftTriple P q n j.castSucc =
      (boostTo P (boostTo (hardShiftComplement P q) (restLeg (hardShiftComplement P q) n.val j))).2 := by
  let Q := hardShiftComplement P q
  have hQ := hardShift_chart_complement_cone hP hq
  have hb : nullVec (boostedRestPair Q n j) = boostTo Q (restLeg Q n.val j) := by
    rw [hardShiftRestLeg_eq_nullVec Q hQ]
    exact Prod.ext (boostTo_null_energy Q hQ _).symm rfl
  rw [hardShiftTriple, Fin.snoc_castSucc, hb]

private theorem hardShift_cone_of_future {P : Four} (h : future P) : P ∈ futureCone := by
  have hp := Real.sqrt_pos.mp h.2
  rw [minkowski, real_inner_self_eq_norm_sq] at hp
  exact (sq_lt_sq₀ (norm_nonneg _) h.1.le).mp (by nlinarith only [hp])

private theorem hardShift_cap_not_opposite {τ : ℝ} (hτ : τ ∈ Ioo 0 1) {n₀ n : Angle}
    (h : 1 - ⟪n.val,n₀.val⟫_ℝ < τ ^ 2) : 1 + ⟪n₀.val,n.val⟫_ℝ ≠ 0 := by
  rw [real_inner_comm] at h
  have hsq : τ ^ 2 < 1 := by nlinarith [mul_pos hτ.1 (sub_pos.mpr hτ.2)]
  exact ne_of_gt (by linarith)

theorem hardShiftChart_spin_action (c : Constants) {P : Four} (hP : P ∈ futureCone)
    {q : Space3} (hq : P - nullVec q ∈ futureCone) (n : Angle)
    (i : Fin 2) (b : ℝ) (n₀ : Angle)
    (hf : future (shifted c (hardShiftTriple P q n) i b))
    (hτ : ratio (hardShiftTriple P q n) ∈ Ioo 0 1)
    (hcap : 1 - ⟪n.val,n₀.val⟫_ℝ < ratio (hardShiftTriple P q n) ^ 2)
    {u : Spins 2 → ℂ} (hu : SpinScreened (incoming c (hardShiftTriple P q n) i b n₀) u) :
    let k := hardShiftTriple P q n
    let w : Spins 2 → ℂ := fun a => ∑ s : Spins 2,
      (↑(∏ j : Fin 2, spinEntry c k i j b n₀ (s j) (a j) : ℝ) : ℂ) * u s
    SpinScreened (fun j => k j.castSucc) w ∧
      (∑ a, ‖w a‖ ^ 2) = ∑ a, ‖u a‖ ^ 2 := by
  dsimp only
  let k := hardShiftTriple P q n
  let S := shifted c k i b
  let Q := hardShiftComplement P q
  have hS : S ∈ futureCone := hardShift_cone_of_future hf
  have hQ : Q ∈ futureCone := hardShift_chart_complement_cone hP hq
  have hc := hardShift_cap_not_opposite hτ hcap
  let T (j : Fin 2) := hardShiftTransportLinear S Q P hS hQ hP n₀ n j
  let R (j : Fin 2) := hardShiftProjectedTransport S Q P hS hQ hP n₀ n j
  have hp (j : Fin 2) : (boostTo S (restLeg S n₀.val j)).2 ≠ 0 := by
    have hm := (massShell_boostedRestPair S hS n₀).1 j
    rw [hardShiftRestLeg_eq_nullVec S hS]
    exact hm
  have hm (j : Fin 2) (a d : Component) :
      (spinEntry c k i j b n₀ a d : ℂ) = hardShiftSpinMatrix (T j) a d := by
    rcases a with ⟨a₁,a₂⟩ | ⟨⟩ <;> rcases d with ⟨d₁,d₂⟩ | ⟨⟩
    · simp only [spinEntry, hardShiftSpinMatrix]
      rw [hardShift_chart_spinVector S P hP q hq n₀ n i j c b a₁ rfl,
        hardShift_chart_spinVector S P hP q hq n₀ n i j c b a₂ rfl]
      simp only [T, Q, hardShiftTransportLinear_apply]
    · norm_num [spinEntry, hardShiftSpinMatrix]
    · norm_num [spinEntry, hardShiftSpinMatrix]
    · norm_num [spinEntry, hardShiftSpinMatrix]
  let w : Spins 2 → ℂ := fun a => ∑ s : Spins 2,
    (↑(∏ j : Fin 2, spinEntry c k i j b n₀ (s j) (a j) : ℝ) : ℂ) * u s
  change SpinScreened (fun j => k j.castSucc) w ∧ (∑ a, ‖w a‖ ^ 2) = _
  have hw : w = spinProduct (fun j => hardShiftSpinMatrix (T j)) u := by
    funext a
    simp only [w, spinProduct, Complex.ofReal_prod, hm]
  rw [hw]
  have heq : spinProduct (fun j => hardShiftSpinMatrix (T j)) u =
      spinProduct (fun j => hardShiftSpinMatrix (R j)) u := by
    apply spinProduct_congr_screen _ _ hu
    intro j f h
    rw [hardShiftSpinMatrix_action, hardShiftSpinMatrix_action]
    exact (hardShiftTransportFibre_projection (T j) h).symm
  rw [heq]
  refine ⟨spinProduct_screen _ hu ?_, ?_⟩
  · intro j f h
    rw [hardShiftSpinMatrix_action]
    apply hardShiftTransportFibre_screen _ h
    · exact fun a d => hardShift_projectedTransport_gram S Q P hS hQ hP n₀ n j a d hc (hp j)
    · intro a
      change ⟪hardShiftTriple P q n j.castSucc, (R j) a⟫_ℝ = 0
      rw [hardShiftChart_hardLeg P q hP hq n j]
      exact (hardShift_projectedTransport_screen S Q P hS hQ hP n₀ n j a hc (hp j)).2
  · have hpairs := spinProduct_pair (fun j => hardShiftSpinMatrix (R j)) u hu (by
      intro j f g hg
      rw [hardShiftSpinMatrix_action, hardShiftSpinMatrix_action]
      exact hardShiftTransportFibre_pair (R j) f hg fun a d =>
        hardShift_projectedTransport_gram S Q P hS hQ hP n₀ n j a d hc (hp j))
    have hnorm := congrArg Complex.re hpairs
    simpa only [spinPair, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re] using hnorm

end QG.Scalar.Scattering
