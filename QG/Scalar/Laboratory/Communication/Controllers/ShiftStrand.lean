import QG.Scalar.Laboratory.Communication.WorkingSpace.AxisPlane
import QG.Scalar.Laboratory.Communication.WorkingSpace.SingleVacuum
import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelCircle

/-! The exact Hermite expansion of a displacement on a single physical axis. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Approximation Oscillator Canonical.InstalledSupply Fields

private theorem momentumLabel_waveSlot (B : Resolution 1 0) (a : ℝ) :
    waveSlot B ((-a) • phaseTurn (axisKick B 0)) 0 = (a : ℂ) := by
  simp [waveSlot, phaseTurn, axisKick, project_smul, kick_projection]

private theorem momentumLabel_norm_sq (B : Resolution 1 0) (a : ℝ) :
    ‖PlaneAction.point B ((-a) • phaseTurn (axisKick B 0))‖ ^ 2 = a ^ 2 := by
  rw [PlaneAction.point_p_axis, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
  change ⟪(0 : Coord (1 + 0)), 0⟫_ℝ +
    ⟪EuclideanSpace.single (0 : Fin (1 + 0)) (-a),
      EuclideanSpace.single (0 : Fin (1 + 0)) (-a)⟫_ℝ = _
  simp [pow_two]

private theorem coherentCoefficient_succ (a : ℝ) (n : ℕ) :
    (Real.sqrt 2 : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) * coherentCoefficient a (n + 1) =
      (a : ℂ) * coherentCoefficient a n := by
  unfold coherentCoefficient
  have h : Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1) *
      (Real.exp (-a ^ 2 / 4) * (a / Real.sqrt 2) ^ (n + 1) /
        Real.sqrt ((n + 1).factorial : ℝ)) =
      a * (Real.exp (-a ^ 2 / 4) * (a / Real.sqrt 2) ^ n / Real.sqrt (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ) + 1), pow_succ]
    have h₂ : Real.sqrt 2 ≠ 0 := by positivity
    have hn : Real.sqrt ((n : ℝ) + 1) ≠ 0 := by positivity
    have hf : Real.sqrt (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    rw [pow_succ, mul_left_comm, mul_div_cancel₀ _ h₂, mul_comm]
  exact_mod_cast h

private theorem momentumLabel_coeff {K : Hilbert} (B : Resolution 1 0)
    (U : K.E ≃ₗᵢ[ℂ] Osc (1 + 0)) (a : ℝ) (n : ℕ) :
    projectionCoeff one_pos B U ((-a) • phaseTurn (axisKick B 0)) (fun _ => n) =
      coherentCoefficient a n := by
  induction n with
  | zero =>
    change projectionCoeff one_pos B U ((-a) • phaseTurn (axisKick B 0)) 0 = _
    rw [projection_zero, ← PlaneAction.point_weight, weightG, momentumLabel_norm_sq]
    congr 1
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      Real.sqrt_one, div_one, temp]
    congr 1
    ring
  | succ n ih =>
    let b : Fin (1 + 0) → ℕ := fun _ => n
    have hOccurrence : b + step 0 = fun _ => n + 1 := by
      ext i
      change Fin 1 at i
      rw [show i = 0 from Subsingleton.elim _ _]
      simp [b, step_self]
    apply mul_left_cancel₀ (normalization_ne one_pos b 0)
    rw [← hOccurrence, projection_step, momentumLabel_waveSlot, show b = (fun _ => n) from rfl, ih]
    have hs : 2 * Real.sqrt ((1 : ℝ) / 2) = Real.sqrt 2 := by
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (1 : ℝ) / 2), Real.sq_sqrt (by norm_num)]
      norm_num
    have hNorm : normalization 1 (fun _ : Fin (1 + 0) => n) 0 =
        (Real.sqrt 2 : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) := by
      unfold normalization scale
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hs]
    rw [hNorm, coherentCoefficient_succ]

private def singleOccupationEquiv : ℕ ≃ Occupation (1 + 0) where
  toFun n := fun _ => n
  invFun b := b 0
  left_inv _ := rfl
  right_inv b := by
    funext i
    change Fin 1 at i
    exact congrArg b (Subsingleton.elim 0 i)

private theorem planeGround_shift_hasSum {c : Constants} {x : Realized c} {K : Hilbert}
    (A : PlaneAction x.H (1 + 0)) (B : Resolution 1 0) (U : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))
    (ht : Recognition.Total (ket one_pos B U)) (u : A.spectator.E) (a : ℝ) :
    HasSum (fun n : ℕ => coherentCoefficient a n • (A.columns B U ht).V (fun _ => n) u)
      (A.W (PlaneAction.point B ((-a) • phaseTurn (axisKick B 0))) (A.includeGround u)) := by
  let z := (-a) • phaseTurn (axisKick B 0)
  change HasSum _ (A.orbit B u z)
  rw [← A.copy_ket B U ht u z]
  have hb := (A.copy B U u).hasSum ((occupationBasis one_pos U).hasSum_repr (ket one_pos B U z))
  have hn := singleOccupationEquiv.hasSum_iff.mpr hb
  simp only [map_smul] at hn
  change HasSum (fun n : ℕ => projectionCoeff one_pos B U z (fun _ => n) •
    (A.copy B U u) (occupationBasis one_pos U (fun _ => n))) _ at hn
  simpa only [momentumLabel_coeff, PlaneAction.column_apply, z] using hn

/-- Displacing a vacant physical momentum axis by `-a` gives the coherent
occupation series on its original strand. Every other occupation and the
multiplicity vector are held fixed. -/
theorem physical_strand_shift_hasSum {c : Constants} {x : Realized c} {ι α : Type}
    (σ : Shear c) (S : Sectors x.H) (β : WhiteBasis) (hx : x.θ.boundary = σ.boundary S β)
    (w : Field x) {q p : ι → Amp} (h : Shift q p) (D : Columns x.H (α → ℕ))
    {i : ι} {j : α}
    (hD : ladderAt D (LinearIsometryEquiv.refl ℂ x.H.E) (w.Φ (q i)) (w.Φ (p i)) j)
    (b : α → ℕ) (v : D.rem.E) (hb : b j = 0) (a : ℝ) :
    HasSum (fun n : ℕ => coherentCoefficient a n • D.V (changeNumber b j n) v)
      (w.W ((-a) • p i) (D.V b v)) := by
  obtain ⟨f, hf⟩ := dense_axes
  let B := splitResolution f hf 1 0
  let U : (oscillatorSpace 1).E ≃ₗᵢ[ℂ] Osc (1 + 0) := LinearIsometryEquiv.refl ℂ _
  let ht := hermiteKet_total one_pos B U
  obtain ⟨A, hA, hQ, hP⟩ := axisPlane_exists w.W w.Φ w.physical
    (fun hs => ⟨physicalPlane σ S β hx w hs, fun _ => rfl⟩) h B
  obtain ⟨u, hu⟩ := singleLadder_intertwine D ((A i).columns B U ht) hD
    ((A i).ladder B U 0 (hQ i) (hP i)) b v
  change (A i).spectator.E at u
  have hVac : changeNumber b j 0 = b := by rw [← hb, changeNumber, Function.update_eq_self]
  have hGround : D.V b v = (A i).includeGround u := by
    rw [← hVac, hu]
    exact singlePlane_vacuumColumn (A i) B U ht u
  have hSum := planeGround_shift_hasSum (A i) B U ht u a
  rw [← hGround, hA, PlaneAction.point_p_axis, planeAmp_p_axis] at hSum
  exact hSum.congr_fun fun n => congrArg (coherentCoefficient a n • ·) (hu n)

end QG.Scalar.Measurements.Laboratory
