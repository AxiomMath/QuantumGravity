import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Scalar.Scattering.Trees.Vertices.Projection
import QG.Scalar.Scattering.PhaseSpace.Rest
import QG.Scalar.Scattering.Collision.Angular.SeriesScreen
import QG.Scalar.Scattering.Trees.Vertices.TreeExpansion

/-! The two external TT basis slots impose both screens on the ordered kernel. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel

private def spatialModeLinear : Mat3 →ₗ[ℝ] Mode where
  toFun := spatialPolarization
  map_add' P Q := by
    refine Prod.ext ?_ (by simp [spatialPolarization])
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) b) a <;>
      simp [spatialPolarization]
  map_smul' r P := by
    refine Prod.ext ?_ (by simp [spatialPolarization])
    ext a b
    refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) b) a <;>
      simp [spatialPolarization, Complex.real_smul]

/-- A real linear form of the external basis modes obeys the tensor screen
identities, since the tensor modes are embedded from real spatial matrices. -/
theorem screen_basisMode_linear (k : Space3) (hk : k ≠ 0) (L : Mode →ₗ[ℝ] ℂ) :
    Screen k (fun a => L (basisMode k a)) := by
  let T : CTensor := Matrix.of (Fin.cases 0 (fun a => Fin.cases 0 (fun b =>
    L (spatialPolarization (Matrix.single a b 1)))))
  have hvalue (i j : Axis) :
      traceWith (basisMode k (tt i j)).1 T = L (basisMode k (tt i j)) := by
    let P := TTproject k (symmetricBasis i j)
    rw [traceWith_tensor]
    simp_rw [← ttBasis_apply]
    change (∑ a : Axis, ∑ b : Axis, (P a b : ℂ) * T a.succ b.succ) =
      (L.comp spatialModeLinear) P
    conv_rhs => rw [Matrix.matrix_eq_sum_single P]
    have hsingle (a b : Axis) : Matrix.single a b (P a b) =
        P a b • Matrix.single a b (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [map_sum, hsingle, map_smul, Complex.real_smul, LinearMap.comp_apply, T,
      Matrix.of_apply, Fin.cases_succ, spatialModeLinear, LinearMap.coe_mk,
      AddHom.coe_mk]
  simpa only [Screen, hvalue] using screen_traceWith k hk T

private theorem screen_opposite_basis_linear (m : ℝ) (hm : 0 < m)
    (v : Angle) (L : Mode →ₗ[ℝ] ℂ) :
    Screen v.val (Sum.elim (fun a : Hel => L (basisMode (opposite m v.val 1) (.inl a))) 0) := by
  have hvnorm : ‖v.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using v.property
  have hv : v.val ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hvnorm]
    exact one_ne_zero
  have hm₂ : -m / 2 ≠ 0 := by
    rw [neg_div]
    exact neg_ne_zero.mpr (half_pos hm).ne'
  have hk : opposite m v.val 1 ≠ 0 := smul_ne_zero hm₂ hv
  have hs : Screen ((-m / 2) • v.val)
      (fun a => L (basisMode (opposite m v.val 1) a)) :=
    screen_basisMode_linear _ hk L
  simpa only [Screen, tt, Sum.elim_inl] using screen_of_smul hm₂ hs

theorem screen_orderedSG (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    AngularScreens (orderedSG c A t) := by
  classical
  intro v u i j
  let m := c.mass * Real.sqrt t
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  let p := opposite m u.val
  let q := opposite m v.val
  obtain ⟨w, hw⟩ : ∃ w : ℂ, ∀ a b : Hel, orderedSG c A t v u a b =
      treeEntry c p q ![sc, .inl b] ![sc, .inl a] * w :=
    ⟨_, fun a b => orderedSG_reduction c A t ht v u a b⟩
  let modes (a b : Hel) : PairIndex 2 2 → Mode :=
    Sum.elim (fun l => basisMode (p l) (![sc, .inl b] l))
      (fun l => basisMode (q l) (![sc, .inl a] l))
  obtain ⟨L, hL⟩ := tree_multilinear c (signedLegs p q)
  let Lo := L.toLinearMap (modes i j) (Sum.inr 1)
  let Li := L.toLinearMap (modes i j) (Sum.inl 1)
  have hout (a : Hel) : treeEntry c p q ![sc, .inl j] ![sc, .inl a] =
      Lo (basisMode (q 1) (.inl a)) := by
    unfold treeEntry
    rw [hL]
    change L (modes a j) = L (Function.update (modes i j) (.inr 1) (basisMode (q 1) (.inl a)))
    congr 1
    funext l
    rcases l with l | l
    · simp [modes]
    · fin_cases l <;> simp [modes]
  have hin (b : Hel) : treeEntry c p q ![sc, .inl b] ![sc, .inl i] =
      Li (basisMode (p 1) (.inl b)) := by
    unfold treeEntry
    rw [hL]
    change L (modes i b) = L (Function.update (modes i j) (.inl 1) (basisMode (p 1) (.inl b)))
    congr 1
    funext l
    rcases l with l | l
    · fin_cases l <;> simp [modes]
    · simp [modes]
  constructor
  · have hs := screen_opposite_basis_linear m hm v (w • Lo)
    change Screen v.val (Sum.elim (fun a : Hel => (w • Lo) (basisMode (q 1) (.inl a))) 0) at hs
    simpa only [LinearMap.smul_apply, smul_eq_mul, mul_comm w, ← hout, ← hw] using hs
  · have hs := screen_opposite_basis_linear m hm u (w • Li)
    change Screen u.val (Sum.elim (fun b : Hel => (w • Li) (basisMode (p 1) (.inl b))) 0) at hs
    simpa only [LinearMap.smul_apply, smul_eq_mul, mul_comm w, ← hin, ← hw] using hs

end QG.Scalar.Scattering
