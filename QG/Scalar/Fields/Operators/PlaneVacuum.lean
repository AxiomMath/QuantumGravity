import QG.Approximation.GramKernels.FourierSpan
import QG.Approximation.GramKernels.PlaneVacuum

/-! Gaussian averaging for finite symplectic frames of amplitudes. This uses the
twisted integral and Fourier inversion of the Theorem 2 active-plane construction.
The multiplicity is the closed range span of the Gaussian integral. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate FourierTransform Topology

namespace QG.Scalar.Fields
open ScalarModel Approximation

structure PlaneAction (H : Hilbert) (n : ℕ) where
  W : PhaseSpace n → Unitary H H
  zero : ∀ v, W 0 v = v
  cont : ∀ v, Continuous fun a => W a v
  mul : ∀ a b v, W a (W b v) = phase 1 ⟪quarter a,b⟫_ℝ • W (a + b) v

namespace PlaneAction

variable {H : Hilbert} {n : ℕ} (A : PlaneAction H n)

theorem undo (a : PhaseSpace n) (x y : H.E) :
    ⟪A.W a x, y⟫_ℂ = ⟪x, A.W (-a) y⟫_ℂ := by
  rw [← (A.W a).inner_map_map x, A.mul]
  rw [inner_neg_right, quarter_diag]
  simp [A.zero, phase]

private def packet (x : H.E) (a : PhaseSpace n) := (weightG 1 a : ℂ) • A.W a x

private theorem packet_cont (x : H.E) : Continuous (A.packet x) :=
  (Complex.continuous_ofReal.comp (weightG_continuous 1)).smul (A.cont x)

private theorem packet_int (x : H.E) : Integrable (A.packet x) := by
  apply ((weightG_int (n := n) one_pos).mul_const ‖x‖).mono' (A.packet_cont x).aestronglyMeasurable
  filter_upwards with a
  simp only [packet, norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_of_nonneg (weightG_pos ..).le, le_refl]

def average : H.E →ₗ[ℂ] H.E where
  toFun x := ∫ a, A.packet x a
  map_add' x y := by
    rw [← integral_add (A.packet_int x) (A.packet_int y)]
    simp only [packet, map_add, smul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, ← integral_smul]
    simp only [packet, map_smul, smul_comm c]

private def bracket (x y : H.E) (w a b : PhaseSpace n) :=
  ⟪A.packet x a, A.W w (A.packet y b)⟫_ℂ

private theorem bracket_int (x y : H.E) (w : PhaseSpace n) :
    Integrable (Function.uncurry (A.bracket x y w)) (volume.prod volume) := by
  apply ((A.packet_int x).norm.mul_prod (A.packet_int y).norm).mono'
  · have h₁ := (A.packet_cont x).comp (continuous_fst (Y := PhaseSpace n))
    have h₂ := (A.W w).continuous.comp ((A.packet_cont y).comp (continuous_snd (X := PhaseSpace n)))
    exact (h₁.inner (𝕜 := ℂ) h₂).aestronglyMeasurable
  filter_upwards with z
  exact (norm_inner_le_norm _ _).trans_eq (congrArg _ ((A.W w).norm_map _))

private theorem resultant (x y : H.E) (w r a : PhaseSpace n) :
    A.bracket x y w a (a-w+r) = twisted 1 w r a * ⟪x,A.W r y⟫_ℂ := by
  rw [bracket, packet, packet, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    A.undo, A.mul w, map_smul, A.mul, show -a+(w+(a-w+r)) = r by abel,
    inner_smul_right, inner_smul_right, twisted]
  have hp : phase 1 ⟪quarter w,a-w+r⟫_ℝ * phase 1 ⟪quarter (-a),w+(a-w+r)⟫_ℝ =
      phase 1 (⟪quarter (w+r),a⟫_ℝ + ⟪quarter w,r⟫_ℝ) := by
    rw [show w+(a-w+r) = a+r by abel, map_neg, inner_neg_left, inner_add_right, inner_sub_right,
      inner_add_right, quarter_diag, quarter_diag, map_add, inner_add_left, quarter_skew a r,
      phase_temp, phase_temp, phase_temp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← hp]
  ring

private theorem factor (x y : H.E) (w : PhaseSpace n) :
    ⟪A.average x, A.W w (A.average y)⟫_ℂ =
      (weightG 1 w : ℂ) * ∫ r, (weightG 1 r : ℂ) * gVolume 1 n * ⟪x,A.W r y⟫_ℂ := by
  have hsplit : ⟪A.average x, A.W w (A.average y)⟫_ℂ =
      ∫ r, ∫ a, A.bracket x y w a (a-w+r) := by
    rw [← integral_resultant (A.bracket_int x y w)]
    change ⟪∫ a, A.packet x a, A.W w (∫ b, A.packet y b)⟫_ℂ = _
    rw [inner_integral_first (H := H) (A.packet_int x)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    let U := (A.W w).toLinearIsometry.toContinuousLinearMap
    change ⟪_, U _⟫_ℂ = _
    rw [← U.integral_comp_comm (A.packet_int y), ← integral_inner (U.integrable_comp (A.packet_int y))]
    rfl
  rw [hsplit, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp_rw [A.resultant, integral_mul_const, twisted_integral one_pos, mul_assoc]

theorem average_vacuum (x y : H.E) (w : PhaseSpace n) :
    ⟪A.average x,A.W w (A.average y)⟫_ℂ =
      (weightG 1 w : ℂ) * ⟪A.average x,A.average y⟫_ℂ := by
  have h := A.factor x y 0
  rw [A.zero] at h
  simp only [weightG, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul] at h
  rw [A.factor, h]
  rfl

def ground : Submodule ℂ H.E := (LinearMap.range A.average).topologicalClosure

theorem ground_closed : IsClosed (A.ground : Set H.E) := Submodule.isClosed_topologicalClosure _

def spectator : Hilbert where
  E := A.ground
  complete := A.ground_closed.completeSpace_coe

def includeGround : Iso A.spectator H := A.ground.subtypeₗᵢ

theorem vacuum (x y : A.spectator.E) (w : PhaseSpace n) :
    ⟪A.includeGround x, A.W w (A.includeGround y)⟫_ℂ = (weightG 1 w : ℂ) * ⟪x,y⟫_ℂ := by
  let R := fun u v : H.E => ⟪u,A.W w v⟫_ℂ = (weightG 1 w : ℂ) * ⟪u,v⟫_ℂ
  have h (u : H.E) : ∀ v ∈ A.ground, R (A.average u) v := by
    refine fun v hv => closure_minimal (s := (LinearMap.range A.average : Set H.E))
      (t := {z | R (A.average u) z}) ?_ ?_ hv
    · rintro _ ⟨b,rfl⟩
      exact A.average_vacuum u b w
    · unfold R
      exact isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (LinearMap.range A.average : Set H.E))
    (t := {z | R z (y : A.ground).val}) ?_ ?_ (x : A.ground).property
  · rintro _ ⟨b,rfl⟩
    exact h b _ (y : A.ground).property
  · unfold R
    exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem conjugate (x : H.E) (u a : PhaseSpace n) :
    A.W u (A.W a (A.W (-u) x)) = phase 1 (2*⟪quarter u,a⟫_ℝ) • A.W a x := by
  rw [A.mul, A.mul, smul_smul, show u+a+ -u = a by abel, map_add, inner_add_left,
    inner_neg_right, inner_neg_right, quarter_diag, quarter_skew a u]
  congr 1
  rw [phase_temp, phase_temp, phase_temp, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem fourier_packet (x : H.E) (w : PhaseSpace n) :
    𝓕 (A.packet x) w =
      A.W (ActivePlane.frequency 1 w) (A.average (A.W (-ActivePlane.frequency 1 w) x)) := by
  let U := (A.W (ActivePlane.frequency 1 w)).toLinearIsometry.toContinuousLinearMap
  rw [Real.fourier_eq']
  change _ = U (∫ a, A.packet (A.W (-ActivePlane.frequency 1 w) x) a)
  rw [← U.integral_comp_comm (A.packet_int _)]
  symm
  apply integral_congr_ae
  filter_upwards with a
  change A.W (ActivePlane.frequency 1 w) _ = modulation w a • A.packet x a
  rw [packet, map_smul, A.conjugate, ActivePlane.rotate_freq one_pos, packet, smul_comm]

/-- Fourier inversion of the conjugated average proves exhaustivity, including
the zero-dimensional plane. -/
theorem orbit_total :
    Dense (Submodule.span ℂ (Set.range (fun p : PhaseSpace n × A.spectator.E =>
      A.W p.1 (A.includeGround p.2))) : Set H.E) := by
  intro x
  have hx := fourier_span (H := H) (A.packet_int x) (A.packet_cont x)
  have he : A.packet x 0 = x := by simp [packet, A.zero, weightG]
  rw [he] at hx
  refine closure_mono (Submodule.span_mono ?_) hx
  rintro _ ⟨w,rfl⟩
  let u := A.W (-ActivePlane.frequency 1 w) x
  have h : A.average u ∈ A.ground :=
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.average u)
  exact ⟨(ActivePlane.frequency 1 w, (⟨A.average u,h⟩ : A.ground)), (A.fourier_packet x w).symm⟩

end PlaneAction
end QG.Scalar.Fields
