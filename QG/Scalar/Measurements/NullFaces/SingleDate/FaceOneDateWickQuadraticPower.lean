import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWickGraphBound
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberGraph
import QG.Spectral.Core

/-! Fixed higher number orders for products of centered quadratic multipliers. -/

noncomputable section

open Filter QG.ScalarModel QG.Oscillator QG.Recognition QG.Spectral
open scoped Topology

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 900000

open private weight_wickUp_shift from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.WickNumberCore
open private weight_wickMixed_shift weight_wickDown_shift from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalWickGraphBound

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

local notation "W" => weight hh U
local notation "G" => core hh U

private theorem wickPower_weight_shift (s : ℕ) (d : ℕ → ℕ) (hd : ∀ k, d k ≤ k + 2)
    (p : CorePoly n) :
    ‖G (W (powerWeight 1) (W (fun a => (1 + (d (level a) : ℝ))^s) p))‖ ≤
      (3 : ℝ)^s * ‖G (W (powerWeight (s+1)) p)‖ := by
  change ‖G ((W (powerWeight 1) * W (fun a => (1 + (d (level a) : ℝ))^s)) p)‖ ≤ _
  rw [← weight_mul]
  have hWeight (a : Occupation n) :
      |(1 : ℝ) * (powerWeight 1 a * (1 + (d (level a) : ℝ)) ^ s)| ≤
        (3 : ℝ)^s * powerWeight (s+1) a := by
    have hD : (d (level a) : ℝ) ≤ (level a : ℝ) + 2 := by
      exact_mod_cast hd (level a)
    have hBase : 1 + (d (level a) : ℝ) ≤ 3 * (1 + (level a : ℝ)) := by
      linarith [Nat.cast_nonneg (α := ℝ) (level a)]
    rw [one_mul, abs_of_nonneg (mul_nonneg (powerWeight_pos 1 a).le (by positivity)), powerWeight, pow_one, powerWeight, pow_succ]
    calc
      _ ≤ (1 + (level a : ℝ)) * (3 * (1 + (level a : ℝ))) ^ s :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase s) (by positivity)
      _ = _ := by rw [mul_pow]; ring
  simpa only [abs_one, one_mul] using
    weight_norm_scaled_le hh U (s := 1) (t := (3 : ℝ)^s) (by positivity) hWeight p

/-- A centered quadratic loses one number-graph order at every integer
order, with a dimension-independent Hilbert–Schmidt price. -/
theorem oneDateWickQuadratic_powerCore (s : ℕ) (K : WickKernel n) (p : CorePoly n) :
    ‖G (W (powerWeight s) (wickQuadratic hbar K p))‖ ≤
      (6 * (3 : ℝ)^s * Real.sqrt (wickKernelSq K)) * ‖G (W (powerWeight (s+1)) p)‖ := by
  let f := fun d : ℕ => (1 + (d : ℝ))^s
  let B := Real.sqrt (wickKernelSq K) * ((3 : ℝ)^s *
    ‖G (W (powerWeight (s+1)) p)‖)
  have hUp : ‖G (W (powerWeight s) (wickUp hbar K p))‖ ≤ 3 * B := by
    change ‖G (W (fun a => f (level a)) (wickUp hbar K p))‖ ≤ _
    rw [weight_wickUp_shift]
    have h := (wickUp_bound hh U K _).trans (mul_le_mul_of_nonneg_left
      (wickPower_weight_shift hh U s (fun d => d + 1 + 1) (by omega) p) (by positivity))
    exact h.trans_eq (by dsimp [B]; ring)
  have hMid : ‖G (W (powerWeight s) (wickMixed hbar K p))‖ ≤ B := by
    change ‖G (W (fun a => f (level a)) (wickMixed hbar K p))‖ ≤ _
    rw [weight_wickMixed_shift]
    exact (wickMixed_bound hh U K _).trans (mul_le_mul_of_nonneg_left
      (wickPower_weight_shift hh U s (fun d => d - 1 + 1) (by omega) p) (by positivity))
  have hDown : ‖G (W (powerWeight s) (wickDown hbar K p))‖ ≤ B := by
    change ‖G (W (fun a => f (level a)) (wickDown hbar K p))‖ ≤ _
    rw [weight_wickDown_shift]
    exact (wickDown_bound hh U K _).trans (mul_le_mul_of_nonneg_left
      (wickPower_weight_shift hh U s (fun d => d - 1 - 1) (by omega) p) (by positivity))
  simp only [wickQuadratic, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  have hAdd := norm_add_le (G (W (powerWeight s) (wickUp hbar K p)))
    ((2 : ℂ) • G (W (powerWeight s) (wickMixed hbar K p)))
  rw [norm_smul, Complex.norm_ofNat] at hAdd
  have hB : 6 * B = (6 * (3 : ℝ)^s * Real.sqrt (wickKernelSq K)) *
      ‖G (W (powerWeight (s+1)) p)‖ := by dsimp [B]; ring
  rw [← hB]
  linarith

private theorem wickPower_dense (s : ℕ) : DenseRange ((G).comp (W (powerWeight s))) := by
  refine Dense.mono (s₁ := Set.range G) ?_ (dense_core hh U)
  rintro _ ⟨p, rfl⟩
  refine ⟨W (fun a => (powerWeight s a)⁻¹) p, ?_⟩
  change G ((W (powerWeight s) * W (fun a => (powerWeight s a)⁻¹)) p) = G p
  rw [← weight_mul]
  simp only [mul_inv_cancel₀ (powerWeight_pos _ _).ne', weight_one, Module.End.one_apply]

private def wickPowerBounded (s : ℕ) (K : WickKernel n) : Op H :=
  ((G).comp ((W (powerWeight s)).comp (wickQuadratic hbar K))).extendOfNorm
    ((G).comp (W (powerWeight (s+1))))

private theorem wickPowerBounded_core (s : ℕ) (K : WickKernel n) (p : CorePoly n) :
    wickPowerBounded hh U s K (G (W (powerWeight (s+1)) p)) =
      G (W (powerWeight s) (wickQuadratic hbar K p)) :=
  LinearMap.extendOfNorm_eq (wickPower_dense hh U (s+1))
    ⟨_, oneDateWickQuadratic_powerCore hh U s K⟩ p

private theorem wickPowerBounded_bound (s : ℕ) (K : WickKernel n) :
    ‖wickPowerBounded hh U s K‖ ≤ 6 * (3 : ℝ)^s * Real.sqrt (wickKernelSq K) :=
  LinearMap.opNorm_extendOfNorm_le (wickPower_dense hh U (s+1)) (by positivity)
    (oneDateWickQuadratic_powerCore hh U s K)

/-- The higher quadratic estimate holds for the maximal number graph
and for the same Wick action that agrees a.e. with its centered symbol. -/
theorem oneDateWickQuadratic_powerGraph (s : ℕ) (K : WickKernel n) {v w : H.E}
    (hw : Graph (numberOp hh U (s+1)) v w) :
    ∃ y z, Graph (wickNumberOp hh U K) v y ∧ Graph (numberOp hh U s) y z ∧
      ‖z‖ ≤ (6 * (3 : ℝ)^s * Real.sqrt (wickKernelSq K)) * ‖w‖ := by
  obtain ⟨u, hu, huw⟩ := (numberOp_add hh U s 1 v w).mp hw
  let y := wickNumberBounded hh U K u
  let z := wickPowerBounded hh U s K w
  refine ⟨y, z, wickNumberOp_graph hh U K hu, ?_,
    ((wickPowerBounded hh U s K).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (wickPowerBounded_bound hh U s K) (norm_nonneg _))⟩
  obtain ⟨a, ha, ht⟩ := mem_closure_iff_seq_limit.mp ((numberOp_core hh U (s+1) v w).mp hw)
  choose p hP using ha
  have hW : Tendsto (fun i => G (W (powerWeight (s+1)) (p i))) atTop (𝓝 w) :=
    ht.snd_nhds.congr fun i => (congrArg Prod.snd (hP i)).symm
  let J := inversePower (number hh U) (s : ℝ)
  have hI := (inversePowerAt (number_nonnegative hh U) (Nat.cast_nonneg s)).1
  have huJ : J w = u := by
    simpa only [zero_smul, sub_zero] using (hI u w).mp huw
  have hpJ (i : ℕ) : J (G (W (powerWeight (s+1)) (p i))) = G (W (powerWeight 1) (p i)) := by
    have hStep := (numberOp_add hh U s 1 _ _).mp (numberOp_poly hh U (s+1) (p i))
    obtain ⟨u', hu', hw'⟩ := hStep
    have he := graphUnique hu' (numberOp_poly hh U 1 (p i))
    rw [← he]
    simpa only [zero_smul, sub_zero] using (hI u' _).mp hw'
  have hU : Tendsto (fun i => G (W (powerWeight 1) (p i))) atTop (𝓝 u) :=
    (huJ ▸ ((J.continuous.tendsto w).comp hW)).congr hpJ
  have hY : Tendsto (fun i => G (wickQuadratic hbar K (p i))) atTop (𝓝 y) :=
    (((wickNumberBounded hh U K).continuous.tendsto u).comp hU).congr
      (fun i => wickNumberBounded_core hh U K (p i))
  have hZ : Tendsto (fun i => G (W (powerWeight s) (wickQuadratic hbar K (p i))))
      atTop (𝓝 z) :=
    (((wickPowerBounded hh U s K).continuous.tendsto w).comp hW).congr
      (fun i => wickPowerBounded_core hh U s K (p i))
  exact graphMem.mpr ((numberOp_closed hh U s).mem_of_tendsto (hY.prodMk_nhds hZ)
    (Eventually.of_forall fun i => graphMem.mp (numberOp_poly hh U s (wickQuadratic hbar K (p i)))))

/-- Ordered products of actual maximal Wick actions, including the
intermediate domain requirements for each factor. -/
def oneDateWickQuadraticWord (Ks : List (WickKernel n)) (v y : H.E) : Prop :=
  match Ks with
  | [] => y = v
  | K :: rest => ∃ u, oneDateWickQuadraticWord rest v u ∧ Graph (wickNumberOp hh U K) u y

/-- Product of the Hilbert–Schmidt prices, charging one input order for
each centered quadratic. -/
def oneDateWickQuadraticWordPrice (s : ℕ) (Ks : List (WickKernel n)) : ℝ :=
  match Ks with
  | [] => 1
  | K :: rest => (6 * (3 : ℝ)^s * Real.sqrt (wickKernelSq K)) *
      oneDateWickQuadraticWordPrice (s+1) rest

/-- The arbitrary-length product bound on the maximal number graph.
Intermediate vectors are output by the literal Wick operators. -/
theorem oneDateWickQuadratic_wordGraph (Ks : List (WickKernel n)) (s : ℕ) {v w : H.E}
    (hw : Graph (numberOp hh U (s + Ks.length)) v w) :
    ∃ y z, oneDateWickQuadraticWord hh U Ks v y ∧ Graph (numberOp hh U s) y z ∧
      ‖z‖ ≤ oneDateWickQuadraticWordPrice s Ks * ‖w‖ := by
  induction Ks generalizing s with
  | nil =>
    exact ⟨v, w, rfl, by simpa using hw, by simp [oneDateWickQuadraticWordPrice]⟩
  | cons K rest ih =>
    have hw' : Graph (numberOp hh U ((s+1)+rest.length)) v w := by
      simpa only [List.length_cons, Nat.add_right_comm s 1 rest.length, Nat.add_assoc] using hw
    obtain ⟨y, z, hy, hz, hzN⟩ := ih (s+1) hw'
    obtain ⟨a, b, ha, hb, hbN⟩ := oneDateWickQuadratic_powerGraph hh U s K hz
    refine ⟨a, b, ⟨y, hy, ha⟩, hb, ?_⟩
    exact (hbN.trans (mul_le_mul_of_nonneg_left hzN (by positivity))).trans_eq
      (by simp only [oneDateWickQuadraticWordPrice, mul_assoc])

end QG.Scalar.Laboratory
