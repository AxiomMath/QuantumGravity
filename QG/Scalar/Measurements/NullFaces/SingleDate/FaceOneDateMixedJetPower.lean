import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateLinearJetPower
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicJetProduct
import QG.Scalar.Laboratory.Resets.PhaseDifferentialRows

/-! Number-graph estimates for products of the actual quadratic, linear and scalar jets. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Oscillator QG.Spectral QG.Recognition
open QG.Boson (wickQuad)

namespace QG.Scalar.Laboratory

open private coordL2 coordinateId numberAction from QG.Scalar.Laboratory.Resets.ResetNumber
open private varianceOne_pair from QG.Scalar.Laboratory.Resets.PhaseDifferentialRows
open private scale_one_sqrt_two from QG.Scalar.Laboratory.Resets.PhaseDifferential
open private stdRead stdRead_apply from QG.Scalar.Laboratory.Resets.SchwartzVacuumGaussian
open private wickQuadSlice linearSlice from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicRemovalJet
open private jetProduct jetMultiply_apply from QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCubicJetProduct

variable {n : ℕ}

/-- The integer power of one plus number, acting on the whole Schwartz section. -/
def oneDateSchwartzNumberPower : ℕ → SchwartzMap (Coord n) ℂ → SchwartzMap (Coord n) ℂ
  | 0, f => f
  | s + 1, f =>
    let g := oneDateSchwartzNumberPower s f
    g + numberAction g

/-- The Schwartz expression gives the maximal spectral graph output. -/
theorem oneDateSchwartzNumberPower_graph (s : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    Graph (numberOp one_pos (coordinateId n) s) (coordL2 f)
      (coordL2 (oneDateSchwartzNumberPower s f)) := by
  induction s with
  | zero => exact (numberOp_zero one_pos (coordinateId n) _ _).mpr rfl
  | succ s ih =>
    have hAdd (g : SchwartzMap (Coord n) ℂ) : coordL2 (g + numberAction g) =
        coordL2 g + coordL2 (numberAction g) :=
      (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume).map_add _ _
    rw [oneDateSchwartzNumberPower, hAdd]
    rw [Nat.add_comm s 1]
    exact (numberOp_add one_pos (coordinateId n) 1 s _ _).mpr
      ⟨_, ih, coordinateSchwartz_numberGraph _⟩

private def firstKernel (B : CoordinateCubic n) (t : ℝ) (i : Fin n) : WickKernel n :=
  fun jk => (3 * Complex.I * (t : ℂ)) * (B i jk.1 jk.2 : ℂ)

private def secondKernel (B : CoordinateCubic n) (t : ℝ) (i j : Fin n) (k : Fin n) : ℂ :=
  (6 * Complex.I * (t : ℂ)) * (B i j k : ℂ)

private def thirdKernel (B : CoordinateCubic n) (t : ℝ) (i j k : Fin n) : ℂ :=
  (6 * Complex.I * (t : ℂ)) * (B i j k : ℂ)

/-- The coefficient mass of each literal phase jet. -/
def OneDateCubicJet.price (B : CoordinateCubic n) (t : ℝ) : OneDateCubicJet n → ℝ
  | .first i => Real.sqrt (wickKernelSq (firstKernel B t i))
  | .second i j => Real.sqrt (oneDateLinearJetSq (secondKernel B t i j))
  | .third i j k => ‖thirdKernel B t i j k‖

theorem OneDateCubicJet.price_nonneg (B : CoordinateCubic n) (t : ℝ) (J : OneDateCubicJet n) :
    0 ≤ J.price B t := by
  cases J
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · exact norm_nonneg _

private theorem firstKernel_symbol (B : CoordinateCubic n) (t : ℝ) (i : Fin n) (x : Coord n) :
    wickNumberSymbol 1 (firstKernel B t i) x = (OneDateCubicJet.first i).symbol B t x := by
  simp only [wickNumberSymbol, firstKernel, varianceOne_pair, Fintype.sum_prod_type]
  simp only [OneDateCubicJet.symbol, wickQuadSlice, wickQuad, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, mul_assoc]

private theorem secondKernel_symbol (B : CoordinateCubic n) (t : ℝ) (i j : Fin n) (x : Coord n) :
    oneDateLinearJetSymbol 1 (secondKernel B t i j) x = (OneDateCubicJet.second i j).symbol B t x := by
  have hScale : (scale 1 : ℂ)⁻¹ = Real.sqrt 2 := by
    have hm : (scale 1 : ℂ) * (Real.sqrt 2 : ℂ) = 1 := by
      exact_mod_cast scale_one_sqrt_two
    calc
      _ = (scale 1 : ℂ)⁻¹ * ((scale 1 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [hm, mul_one]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (scale_ne one_pos), one_mul]
  simp only [OneDateCubicJet.symbol, linearSlice, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, oneDateLinearJetSymbol, secondKernel, hScale, stdRead_apply, mul_assoc]

private theorem jetMultiply_single_apply (B : CoordinateCubic n) (t : ℝ) (J : OneDateCubicJet n)
    (f : SchwartzMap (Coord n) ℂ) (x : Coord n) :
    oneDateCubicJetMultiply B t [J] f x = J.symbol B t x * f x := by
  rw [jetMultiply_apply]
  change (J.symbol B t x * 1) * f x = _
  rw [mul_one]

private theorem jetIdentify (B : CoordinateCubic n) (t : ℝ) (J : OneDateCubicJet n)
    (f : SchwartzMap (Coord n) ℂ) {y : Osc n}
    (hy : ∀ᵐ x ∂(volume : Measure (Coord n)), (show Osc n from y) x = J.symbol B t x * (coordL2 f) x) :
    y = coordL2 (oneDateCubicJetMultiply B t [J] f) := by
  apply Lp.ext
  filter_upwards [hy, f.coeFn_toLp 2 volume, (oneDateCubicJetMultiply B t [J] f).coeFn_toLp 2 volume]
    with x hy hf hg
  rw [hy, hf, hg, jetMultiply_single_apply]

private theorem constantMultiplier_graph (z : ℂ) (s : ℕ) (f : SchwartzMap (Coord n) ℂ) :
    coordL2 (oneDateSchwartzNumberPower s (z • f)) =
      z • coordL2 (oneDateSchwartzNumberPower s f) := by
  have hsmul : coordL2 (z • f) = z • coordL2 f :=
    (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume).map_smul _ _
  have h := oneDateSchwartzNumberPower_graph s f
  have h' : Graph (numberOp one_pos (coordinateId n) s) (coordL2 (z • f))
      (z • coordL2 (oneDateSchwartzNumberPower s f)) := by
    rw [hsmul]
    exact graphMem.mpr ((numberOp one_pos (coordinateId n) s).graph.smul_mem z (graphMem.mp h))
  exact graphUnique (oneDateSchwartzNumberPower_graph s _) h'

/-- At every integer order a single mixed-degree jet loses at most one
number order. The norm depends on its coefficient mass and the order. -/
theorem oneDateCubicJet_power (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (s : ℕ) (J : OneDateCubicJet n) (f : SchwartzMap (Coord n) ℂ) :
    ‖coordL2 (oneDateSchwartzNumberPower s (oneDateCubicJetMultiply B t [J] f))‖ ≤
      (6 * (3 : ℝ)^s * J.price B t) * ‖coordL2 (oneDateSchwartzNumberPower (s+1) f)‖ := by
  let g := oneDateCubicJetMultiply B t [J] f
  let v : (QG.Approximation.oscillatorSpace n).E := coordL2 f
  let w : (QG.Approximation.oscillatorSpace n).E := coordL2 (oneDateSchwartzNumberPower (s+1) f)
  have hw : Graph (numberOp one_pos (coordinateId n) (s+1)) v w :=
    oneDateSchwartzNumberPower_graph (s+1) f
  cases J with
  | first i =>
    let K := firstKernel B t i
    have hK (j k : Fin n) : K (j, k) = K (k, j) := by
      simp only [K, firstKernel, hB.2 i j k]
    obtain ⟨y, z, hy, hz, hNorm⟩ := oneDateWickQuadratic_powerGraph one_pos
      (coordinateId n) s K hw
    let u : (numberOp one_pos (coordinateId n) 1).domain := ⟨v, hy.choose⟩
    have he : wickNumberOp one_pos (coordinateId n) K u = y := hy.choose_spec
    have hMul := wickNumber_multiplier one_pos (coordinateId n) K hK u
    rw [he] at hMul
    have hPoint : ∀ᵐ x ∂(volume : Measure (Coord n)), (show Osc n from y) x =
        (OneDateCubicJet.first i).symbol B t x * (coordL2 f) x := by
      filter_upwards [hMul] with x hx
      exact hx.trans (congrArg (fun a : ℂ => a * (coordL2 f) x) (firstKernel_symbol B t i x))
    have hY := jetIdentify B t (.first i) f hPoint
    rw [hY] at hz
    rw [graphUnique (oneDateSchwartzNumberPower_graph s _) hz]
    exact hNorm
  | second i j =>
    let a := secondKernel B t i j
    obtain ⟨y, z, hy, hz, hNorm⟩ := oneDateLinearJet_powerGraph one_pos (coordinateId n) s a hw
    have hPoint : ∀ᵐ x ∂(volume : Measure (Coord n)), (show Osc n from y) x =
        (OneDateCubicJet.second i j).symbol B t x * (coordL2 f) x := by
      filter_upwards [hy] with x hx
      exact hx.trans (congrArg (fun q : ℂ => q * (coordL2 f) x) (secondKernel_symbol B t i j x))
    have hY := jetIdentify B t (.second i j) f hPoint
    rw [hY] at hz
    rw [graphUnique (oneDateSchwartzNumberPower_graph s _) hz]
    refine hNorm.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have hs : (2 : ℝ)^s ≤ 3^s := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    nlinarith only [hs, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) s]
  | third i j k =>
    let a := thirdKernel B t i j k
    have hg : oneDateCubicJetMultiply B t [.third i j k] f = a • f := by
      ext x
      rw [jetMultiply_single_apply, smul_apply, smul_eq_mul]
      rfl
    rw [hg, constantMultiplier_graph, norm_smul]
    obtain ⟨u, hu, huw⟩ := (numberOp_add one_pos (coordinateId n) 1 s v w).mp (by
      rw [Nat.add_comm]
      exact hw)
    have hU : ‖coordL2 (oneDateSchwartzNumberPower s f)‖ ≤ ‖w‖ := by
      rw [graphUnique (oneDateSchwartzNumberPower_graph s f) hu]
      exact numberGraph_norm_le one_pos (coordinateId n) 1 huw
    exact (mul_le_mul_of_nonneg_left hU (norm_nonneg a)).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (norm_nonneg a)
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))) (norm_nonneg w))

private theorem jetMultiply_cons (B : CoordinateCubic n) (t : ℝ) (J : OneDateCubicJet n)
    (Js : List (OneDateCubicJet n)) (f : SchwartzMap (Coord n) ℂ) :
    oneDateCubicJetMultiply B t (J :: Js) f =
      oneDateCubicJetMultiply B t [J] (oneDateCubicJetMultiply B t Js f) := by
  ext x
  rw [jetMultiply_single_apply, jetMultiply_apply, jetMultiply_apply]
  change (J.symbol B t x * jetProduct B t Js x) * f x = _
  rw [mul_assoc]

/-- The iterated mixed-degree price follows the introduced number order at each jet. -/
def oneDateMixedJetPrice (B : CoordinateCubic n) (t : ℝ) : ℕ → List (OneDateCubicJet n) → ℝ
  | _, [] => 1
  | s, J :: Js => (6 * (3 : ℝ)^s * J.price B t) * oneDateMixedJetPrice B t (s+1) Js

/-- Ordered products of quadratic, linear and constant derivatives on the
whole Schwartz section cost one integer number order per jet. -/
theorem oneDateCubicJetProduct_power (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (s : ℕ) (Js : List (OneDateCubicJet n)) (f : SchwartzMap (Coord n) ℂ) :
    ‖coordL2 (oneDateSchwartzNumberPower s (oneDateCubicJetMultiply B t Js f))‖ ≤
      oneDateMixedJetPrice B t s Js * ‖coordL2 (oneDateSchwartzNumberPower (s+Js.length) f)‖ := by
  induction Js generalizing s with
  | nil =>
    have he : oneDateCubicJetMultiply B t [] f = f := by
      ext x
      simp [jetMultiply_apply, jetProduct]
    simp [he, oneDateMixedJetPrice]
  | cons J Js ih =>
    rw [jetMultiply_cons]
    have h := oneDateCubicJet_power B hB t s J (oneDateCubicJetMultiply B t Js f)
    have hPrice : 0 ≤ 6 * (3 : ℝ)^s * J.price B t :=
      mul_nonneg (by positivity) (J.price_nonneg B t)
    refine h.trans ((mul_le_mul_of_nonneg_left (ih (s+1)) hPrice).trans_eq ?_)
    rw [oneDateMixedJetPrice, mul_assoc, List.length_cons, Nat.add_right_comm s 1 Js.length, Nat.add_assoc, ← mul_assoc]
    ring

end QG.Scalar.Laboratory
