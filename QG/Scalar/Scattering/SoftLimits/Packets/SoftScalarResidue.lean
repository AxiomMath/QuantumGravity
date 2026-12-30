import QG.Scalar.Scattering.SoftLimits.Packets.SoftLastBlock
import QG.Scalar.Scattering.Trees.Vertices.FourScalarHardShell

/-! The scalar marked coefficient on the nominal conserving hard pair. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private direction_opposite from QG.Scalar.Scattering.Collision.Angular.PairAngles

theorem softScalarResidue (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (i j : Axis) (hP : total p ∈ futureCone) (hl : q 2 ≠ 0) :
    let P := total p
    let m := invariantMass P
    let n := unitDirection (rest P (nullVec (p 0))).2
    let B := rest P (P - nullVec (q 2))
    let n' := unitDirection (rest B (rest P (nullVec (q 0)))).2
    let b := ⟪n,n'⟫_ℝ
    let w := A.χ ((1-b^2)*(1+|Real.log (m/c.mass)|))
    let y : Shell 2 := fun a => (boostTo P (nullVec (opposite m n' a))).2
    let T := fun z : Shell 2 => ∑ a, Tsoft (nullVec (z a)) (unitDirection (q 2)) i j
    ‖n'‖ = 1 →
      ((Real.sqrt 3 * ‖q 2‖ * softLastScalar A c p q i j : ℝ) : ℂ) =
        (w : ℂ) * (treeEntry c p y (fun _ => sc) (fun _ => sc) / 2) *
          ((c.vertex / 2 * (T p - T y) : ℝ) : ℂ) := by
  intro P m n B n' b w y T hn'
  let r := (1 - b) / 2
  let d := r * (1 - r)
  have hLast : softLastScalar A c p q i j = w * ((c.vertex * m)^2 / 8 * (d⁻¹ - 2 + d)) *
      (softSum c P n (unitDirection (q 2)) - softSum c P n' (unitDirection (q 2))) i j /
      ‖q 2‖ / Real.sqrt 3 := rfl
  by_cases hw : w = 0
  · simp [hLast, hw]
  have hLog : 0 ≤ 1 + |Real.log (m / c.mass)| := by positivity
  have hWindow : 1 < (1 - b^2) * (1 + |Real.log (m / c.mass)|) :=
    lt_of_not_ge fun h => hw (A.step.2.1 _ h)
  have hSquare : b^2 < (1 : ℝ)^2 := by
    by_contra! hbad
    have hProduct := mul_nonpos_of_nonpos_of_nonneg (show 1 - b^2 ≤ 0 by linarith) hLog
    linarith
  have hb : -1 < b ∧ b < 1 := abs_lt.mp (by simpa only [sq_lt_sq, abs_one] using hSquare)
  have hr : r ∈ Set.Ioo 0 1 := ⟨by dsimp [r]; linarith [hb.2], by dsimp [r]; linarith [hb.1]⟩
  have hm : 0 < m := invariantMass_pos_of_future P hP
  obtain ⟨θ, hp⟩ := pair_has_restAngle p hP
  let θ' : Angle := ⟨n', mem_sphere_zero_iff_norm.mpr hn'⟩
  have hAngle : n = θ.val := by
    change unitDirection (rest P (nullVec (p 0))).2 = θ.val
    rw [hp, rest_boostedRestPair_spatial P hP]
    simpa only [ite_true] using direction_opposite m hm θ 0
  have hy : y = boostedRestPair P θ' := rfl
  have hTotal : total y = total p := hy ▸ total_boostedRestPair P hP θ'
  have hCos : pairCos p y (fun _ => sc) (fun _ => sc) = b := by
    rw [hp, hy, pairCos_boostedRestPair P hP]
    simp [lead, b, hAngle, θ']
  have hTree := treeEntry_scalar_hard_shell c p y (fun _ => sc) (fun _ => sc)
    (fun _ => rfl) (fun _ => rfl) hP hTotal (by simpa only [hCos] using hr)
  dsimp only at hTree
  rw [hCos] at hTree
  change treeEntry c p y (fun _ => sc) (fun _ => sc) / 2 =
    ((4 * Real.pi * (c.G * m^2 / c.hbar) * (d⁻¹ - 2 + d) : ℝ) : ℂ) at hTree
  have hVertex : c.vertex ^ 2 = 32 * Real.pi * c.G / c.hbar :=
    Real.sq_sqrt (by positivity [c.gravity.le, c.quantum.le])
  have hCoeff : (c.vertex * m)^2 / 8 = 4 * Real.pi * (c.G * m^2 / c.hbar) := by
    rw [mul_pow, hVertex]
    ring
  let lab (v : Space3) : Shell 2 := fun a => (boostTo P (nullVec (opposite m v a))).2
  have hLab : lab n = p := by
    rw [hAngle, hp]
    rfl
  have hSoft (v : Space3) :
      softSum c P v (unitDirection (q 2)) i j = c.vertex / 2 * T (lab v) := by
    have hNull (a : Fin 2) :
        boostTo P (nullVec (opposite m v a)) = nullVec (lab v a) :=
      momentum_null (pairBoost P hP) (opposite m v a)
    simp only [softSum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, T]
    apply congrArg (fun x : ℝ => c.vertex / 2 * x)
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (fun v₀ => Tsoft v₀ (unitDirection (q 2)) i j) (hNull a)
  have hDiff :
      (softSum c P n (unitDirection (q 2)) - softSum c P n' (unitDirection (q 2))) i j =
        c.vertex / 2 * (T p - T y) := by
    rw [Matrix.sub_apply, hSoft, hSoft, hLab, show lab n' = y from rfl]
    ring
  rw [hLast, hTree, hCoeff, hDiff, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  field_simp [norm_ne_zero_iff.mpr hl, Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]

end QG.Scalar.Scattering
