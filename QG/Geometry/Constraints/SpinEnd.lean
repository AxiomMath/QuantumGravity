import QG.Geometry.Hamiltonian.ConnectionEnd
import QG.Geometry.Constraints.TwistedDirac

/-! End comparison of the gravitational and momentum currents. Each
difference here has weight ten, so its integrated sphere flux tends
to zero. -/

noncomputable section
open Matrix
namespace QG.Geometry
open ScalarModel

def spinAtEnd (u : Spinor) (w : SobSpin 8 0) : SpinField :=
  fun x r => u r + sobValue 7 0 (w r) x

structure SpinEnd (ψ : SpinField) (u : Spinor) : Prop where
  smooth : SpinSmooth 2 ψ
  value (r : SpinIndex) : EndApprox 0 (fun x => ψ x r) (fun _ => u r)
  gradient (j : Axis) (r : SpinIndex) : Falls 7 (fun x => spinD ψ j x r)

theorem spinAtEnd_end (u : Spinor) (w : SobSpin 8 0) : SpinEnd (spinAtEnd u w) u := by
  constructor
  · intro r
    exact contDiff_const.add ((sobValue_smooth 7 0 (w r)).of_le (by norm_num))
  · intro r
    apply EndApprox.of_sub
    simp only [spinAtEnd, add_sub_cancel_left]
    exact sobValue_falls 7 0 _
  · intro j r
    change Falls 7 (partialD (fun x => u r + sobValue 7 0 (w r) x) j)
    have he : partialD (fun x => u r + sobValue 7 0 (w r) x) j =
        partialD (sobValue 7 0 (w r)) j := by
      funext x
      simp only [partialD, fderiv_const_add]
    rw [he, sobValue_deriv]
    exact sobValue_falls 6 1 _

variable {h F e P : Metric3} {ψ : SpinField} {u : Spinor}

theorem spinLift_falls {A : Metric3} (ha : ∀ i j, Falls 7 (fun x => A x i j))
    (r t : SpinIndex) : Falls 7 (fun x => spinLift (A x) r t) := by
  simp only [spinLift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (Falls.sum _ fun i _ => Falls.sum _ fun j _ => (ha i j).mul_const _).scale _

theorem SpinEnd.pair {d : ℕ} {W W' : SpinField} (hu : SpinEnd ψ u)
    (hW : ∀ r, EndApprox d (fun x => W x r) (fun x => W' x r)) (A : EndSpin) :
    EndApprox d (fun x => spinPair (ψ x) A (W x))
      (fun x => spinPair u A (W' x)) := by
  have h := EndApprox.sum Finset.univ fun r _ =>
    (hu.value r).mul (EndApprox.sum Finset.univ fun t _ => (hW t).scale (A r t))
  rw [Nat.zero_add] at h
  exact h

theorem SpinEnd.cov {Ω : Axis → Metric3} (hu : SpinEnd ψ u)
    (hΩ : ∀ j a b, Falls 7 (fun x => Ω j x a b)) (j : Axis) (r : SpinIndex) :
    EndApprox 7 (fun x => covSpin Ω ψ j x r)
      (fun x => (spinD ψ j x + spinLift (Ω j x) *ᵥ u) r) :=
  (EndApprox.refl (hu.gradient j r)).add (EndApprox.sum Finset.univ fun t _ =>
    (EndApprox.refl (spinLift_falls (hΩ j) r t)).mul (hu.value t))

theorem grav_expansion {v : Function3} {Ω : Axis → Metric3} (hu : SpinEnd ψ u)
    (hv : EndApprox 0 v (fun _ => 1)) (he : MetricEnd e)
    (hΩ : ∀ j a b, Falls 7 (fun x => Ω j x a b)) (hs : ∀ i x, (Ω i x)ᵀ = -Ω i x) (i : Axis) :
    EndApprox 7 (gravCurrent v e Ω ψ i)
      (fun x => (∑ j, spinPair u (spinBivector i j) (spinD ψ j x)) +
        (u ⬝ᵥ u) / 2 * ∑ j, Ω j x i j) := by
  let W (j : Axis) : SpinField := fun x => spinD ψ j x + spinLift (Ω j x) *ᵥ u
  have hpair (j a b : Axis) := hu.pair (W := covSpin Ω ψ j) (W' := W j)
    (hu.cov hΩ j) (spinBivector a b)
  apply (EndApprox.sum Finset.univ fun j _ => EndApprox.sum Finset.univ fun a _ =>
    EndApprox.sum Finset.univ fun b _ =>
      ((hv.mul (he.value i a)).mul (he.value j b)).mul (hpair j a b)).congr
  · exact fun _ => rfl
  intro x
  simp only [kr, one_mul, ite_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hadd (A : EndSpin) (f g : Spinor) :
      spinPair u A (f + g) = spinPair u A f + spinPair u A g := by
    simp only [spinPair, Matrix.mulVec_add, dotProduct_add]
  unfold W
  rw [hadd, spinPair_mulVec_right, spinBivector, spinLift_pair _ (hs j x)]
  ring

theorem grav_leading (H : OrthoFrame h F e) (hs : ∀ x, (F x).IsSymm)
    (hh : MetricEnd h) (hi : MetricEnd (fun x => (h x)⁻¹)) (hf : MetricEnd F) (he : MetricEnd e)
    (hv : EndApprox 0 (fun x => Real.sqrt (h x).det) (fun _ => 1))
    (hu : SpinEnd ψ u) (i : Axis) :
    EndApprox 7 (gravCurrent (fun x => Real.sqrt (h x).det) e (omega h F e) ψ i)
      (fun x => (∑ j, spinPair u (spinBivector i j) (spinD ψ j x)) +
        (u ⬝ᵥ u) / 4 * admVector h i x) := by
  have hΩ := omega_leading H hs hh hi hf he
  have h₁ := grav_expansion hu hv he (fun j a b => (hΩ j a b).bound) H.skew i
  have h₂ := (EndApprox.sum Finset.univ fun j _ => hΩ j i j).scale ((u ⬝ᵥ u) / 2)
  refine ⟨h₁.bound, ?_⟩
  convert! h₁.error.add h₂.error using 1
  funext x
  rw [curlMetric_trace (H.metric.of_le (by decide))]
  ring

theorem mom_leading (hh : MetricEnd h) (hf : MetricEnd F)
    (hp : ∀ i j, Falls 7 (fun x => P x i j)) (hs : ∀ x, (P x).IsSymm)
    (hu : SpinEnd ψ u) (i : Axis) :
    EndApprox 7 (momCurrent P F ψ i)
      (fun x => ∑ a, spinPair u (pauli a) u * momentumVector h P a i x) := by
  let L := fun x => ∑ a, spinPair u (pauli a) u * P x a i
  have hpair := hu.pair (W := ψ) (W' := fun _ => u) hu.value
  have h₁ : EndApprox 7 (momCurrent P F ψ i) L := by
    apply (EndApprox.sum Finset.univ fun j _ => EndApprox.sum Finset.univ fun a _ =>
      ((EndApprox.refl (hp i j)).mul (hf.value a j)).mul (hpair (pauli a))).congr
    · exact fun _ => rfl
    · intro x
      simp [kr, L]
      exact Finset.sum_congr rfl fun a _ => by rw [(hs x).apply i a, mul_comm]
  have h₂ : EndApprox 7
      (fun x => ∑ a, spinPair u (pauli a) u * momentumVector h P a i x) L := by
    apply (EndApprox.sum Finset.univ fun a _ =>
      (EndApprox.sum Finset.univ fun j _ => (hh.value a j).mul
        (EndApprox.refl (hp j i))).scale (spinPair u (pauli a) u)).congr
    · exact fun _ => rfl
    · intro x
      simp [L, kr]
  exact ⟨h₁.bound, by simpa only [sub_sub_sub_cancel_right] using h₁.error.sub h₂.error⟩

end QG.Geometry
