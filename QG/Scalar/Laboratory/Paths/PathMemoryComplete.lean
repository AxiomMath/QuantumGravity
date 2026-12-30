import QG.Approximation.Symbols.Axes
import QG.Approximation.GramKernels.ReferenceResolution
import QG.Approximation.Symbols.Separable
import QG.Scalar.Fields.Operators.HermiteAxes
import QG.Scalar.Fields.Operators.PlaneVacuum
import QG.Oscillator.StrongWeyl

/-! Irreducibility of the ordinary finite Schrödinger Weyl action. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Oscillator QG.Approximation QG.Recognition QG.Scalar.Fields

variable {n : ℕ} {H : Hilbert}

private theorem coordinateAction_cont (v : Osc n) :
    Continuous (fun a : PhaseSpace n => weylCoord 1 a.fst a.snd v) := by
  have h : Continuous (fun a : PhaseSpace n => (a.ofLp, v)) :=
    (WithLp.prod_continuous_ofLp 2 (Coord n) (Coord n)).prodMk continuous_const
  have hc := (continuous_weylCoord (n := n) 1).comp h
  exact hc

private theorem coordinateAction_mul (a b : PhaseSpace n) (v : Osc n) :
    weylCoord 1 a.fst a.snd (weylCoord 1 b.fst b.snd v) =
      phase 1 ⟪quarter a, b⟫_ℝ • weylCoord 1 (a + b).fst (a + b).snd v := by
  have hskew : ⟪quarter a, b⟫_ℝ = ⟪a.fst, b.snd⟫_ℝ - ⟪a.snd, b.fst⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    change ⟪-a.snd, b.fst⟫_ℝ + ⟪a.fst, b.snd⟫_ℝ = _
    rw [inner_neg_left, sub_eq_add_neg, add_comm (-⟪a.snd, b.fst⟫_ℝ)]
  rw [hskew]
  exact weylCoord_mul one_pos _ _ _ _ _

private def coordinateAction (n : ℕ) : PlaneAction (oscillatorSpace n) n where
  W a := weylCoord 1 a.fst a.snd
  zero v := weylCoord_zero 1 v
  cont v := coordinateAction_cont v
  mul := coordinateAction_mul

private theorem weightG_neg (a : PhaseSpace n) : weightG 1 (-a) = weightG 1 a := by
  simp [weightG]

private theorem gVolume_one_ne : gVolume 1 n ≠ 0 := by
  unfold gVolume
  apply Complex.cpow_ne_zero_iff.mpr
  exact Or.inl (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (temp_pos one_pos).ne')))

private theorem average_integrable (A : PlaneAction H n) (v : H.E) :
    Integrable (fun a => (weightG 1 a : ℂ) • A.W a v) := by
  apply ((weightG_int (n := n) one_pos).mul_const ‖v‖).mono'
    ((Complex.continuous_ofReal.comp (weightG_continuous 1)).smul (A.cont v)).aestronglyMeasurable
  filter_upwards with a
  change ‖(weightG 1 a : ℂ) • A.W a v‖ ≤ weightG 1 a * ‖v‖
  simp only [norm_smul, LinearIsometryEquiv.norm_map, Complex.norm_real,
    Real.norm_of_nonneg (weightG_pos 1 a).le, le_refl]

private theorem average_vacuum_eq (A : PlaneAction H n) (g : H.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (ht : Total (fun a => A.W a g)) :
    A.average g = gVolume 1 n • g := by
  apply eqByTotal ht
  intro w
  change ⟪A.W w g, ∫ a, (weightG 1 a : ℂ) • A.W a g⟫_ℂ = _
  rw [← integral_inner (average_integrable A g), inner_smul_right, A.undo w, hg, weightG_neg]
  calc
    _ = ∫ a, twisted 1 (-w) 0 (a - w) := by
      apply integral_congr_ae
      filter_upwards with a
      rw [inner_smul_right, A.undo w, A.mul, inner_smul_right, hg]
      simp only [twisted, add_zero, inner_zero_right]
      rw [show a - w - -w = a by abel, show a - w = -w + a by abel]
      simp only [map_neg, inner_add_right, inner_neg_left, inner_neg_right,
        quarter_diag, neg_zero, zero_add]
      ring
    _ = ∫ a, twisted 1 (-w) 0 a := integral_sub_right_eq_self _ w
    _ = _ := by
      rw [twisted_integral one_pos, weightG_neg]
      simp [weightG, mul_comm]

private theorem average_commutes (A : PlaneAction H n) (T : Op H)
    (hT : ∀ a v, T (A.W a v) = A.W a (T v)) (v : H.E) :
    T (A.average v) = A.average (T v) := by
  change T (∫ a, (weightG 1 a : ℂ) • A.W a v) =
    ∫ a, (weightG 1 a : ℂ) • A.W a (T v)
  rw [← T.integral_comp_comm (average_integrable A v)]
  exact integral_congr_ae (Eventually.of_forall fun a => by
    simp only [map_smul, hT])

private theorem scalar_of_cyclic_vacuum (A : PlaneAction H n) (g : H.E)
    (hg : ∀ a, ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ))
    (ht : Total (fun a => A.W a g)) (T : Op H)
    (hT : ∀ a v, T (A.W a v) = A.W a (T v)) :
    ∃ s : ℂ, ∀ v, T v = s • v := by
  have ha := average_vacuum_eq A g hg ht
  have hTa : A.average (T g) = gVolume 1 n • T g := by
    rw [← average_commutes A T hT, ha, map_smul]
  have hmem (v : H.E) (hv : A.average v = gVolume 1 n • v) : v ∈ A.ground := by
    have hav : A.average v ∈ A.ground :=
      Submodule.le_topologicalClosure _ (LinearMap.mem_range_self A.average v)
    rw [hv] at hav
    simpa only [inv_smul_smul₀ (gVolume_one_ne (n := n))] using
      A.ground.smul_mem (gVolume 1 n)⁻¹ hav
  let g₀ : A.spectator.E := ⟨g, hmem g ha⟩
  let u₀ : A.spectator.E := ⟨T g, hmem (T g) hTa⟩
  let s := ⟪g, T g⟫_ℂ
  have hvac : T g = s • g := by
    apply eqByTotal ht
    intro a
    have huv := A.vacuum g₀ u₀ (-a)
    change ⟪g, A.W (-a) (T g)⟫_ℂ = (weightG 1 (-a) : ℂ) * s at huv
    rw [← A.undo a] at huv
    rw [huv, inner_smul_right, A.undo a, hg, mul_comm]
  have he : T = s • (1 : Op H) := by
    apply onTotal ht
    intro a
    change T (A.W a g) = s • A.W a g
    rw [hT, hvac, map_smul]
  exact ⟨s, fun v => DFunLike.congr_fun he v⟩

/-- Every bounded operator on the Schrödinger space commuting with all coordinate
displacements acts by a scalar. -/
theorem weylCoord_commutant (T : Osc n →L[ℂ] Osc n)
    (hT : ∀ q p v, T (weylCoord 1 q p v) = weylCoord 1 q p (T v)) :
    ∃ s : ℂ, ∀ v, T v = s • v := by
  obtain ⟨m, hm⟩ := dense_axes
  let B := splitResolution m hm n 0
  let U : (oscillatorSpace n).E ≃ₗᵢ[ℂ] Osc (n + 0) := LinearIsometryEquiv.refl ℂ _
  let A := coordinateAction n
  let g := occupationBasis one_pos U 0
  let coord (z : Label) : PhaseSpace n := WithLp.toLp 2 (B.project z.1, B.project z.2)
  have hcoord (z : Label) : A.W (coord z) g = Approximation.ket one_pos B U z := rfl
  have honto (a : PhaseSpace n) : ∃ z, coord z = a := by
    refine ⟨(writeSlice B a.fst, writeSlice B a.snd), ?_⟩
    simp only [coord, project_written]
    rfl
  have ht : Total (fun a => A.W a g) := by
    apply (totalSpan _).mpr
    refine ((totalSpan _).mp (hermiteKet_total one_pos B U)).mono (Submodule.span_mono ?_)
    rintro _ ⟨z, rfl⟩
    exact ⟨coord z, hcoord z⟩
  have hg (a : PhaseSpace n) : ⟪g, A.W a g⟫_ℂ = (weightG 1 a : ℂ) := by
    obtain ⟨z, rfl⟩ := honto a
    rw [hcoord]
    have hp := projection_zero one_pos B U z
    rw [projectionCoeff, HilbertBasis.repr_apply_apply] at hp
    change ⟪g, Approximation.ket one_pos B U z⟫_ℂ = _ at hp
    rw [hp, weightG_cast, siteForm, qForm_diag]
    have hn : ‖coord z‖ ^ 2 = ‖B.project z.1‖ ^ 2 + ‖B.project z.2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    rw [← Complex.ofReal_pow, hn]
    rfl
  exact scalar_of_cyclic_vacuum A g hg ht T (fun a v => hT a.fst a.snd v)

/-- Surjective coefficient maps give the full generated algebra of the coordinate Weyl action. -/
theorem weylCoord_generated {α β : Type*} (q : β → Coord n) (p : α → Coord n)
    (hq : Function.Surjective q) (hp : Function.Surjective p) :
    generated (H := oscillatorSpace n)
      {T | ∃ a b, T = unitaryOp (weylCoord 1 (q b) (p a))} = Set.univ := by
  ext S
  simp only [Set.mem_univ, iff_true]
  intro T hT
  have hc (u v : Coord n) (x : Osc n) : T (weylCoord 1 u v x) = weylCoord 1 u v (T x) := by
    obtain ⟨b, rfl⟩ := hq u
    obtain ⟨a, rfl⟩ := hp v
    exact DFunLike.congr_fun (hT _ (Or.inl ⟨a, b, rfl⟩)).eq x
  obtain ⟨s, hs⟩ := weylCoord_commutant T hc
  apply ContinuousLinearMap.ext
  intro x
  change S (T x) = T (S x)
  exact (congrArg S (hs x)).trans ((map_smul S s x).trans (hs (S x)).symm)

end QG.Scalar.Laboratory
