import QG.Scalar.Laboratory.Resets.CoordinateLowerSector

/-! Hermite approximation in the number graph and simultaneous lowering limits. -/

noncomputable section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology LineDeriv

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Approximation Spectral Recognition
open private coordinateId coordL2 numberAction numberAction_graph radiusAction from QG.Scalar.Laboratory.Resets.ResetNumber
open private numberAction_form schwartzLower from QG.Scalar.Laboratory.Resets.SchwartzNumberForm
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

variable {n : ℕ}

private theorem line_sub (v : Coord n) (f g : SchwartzMap (Coord n) ℂ) :
    ∂_{v} (f - g) = ∂_{v} f - ∂_{v} g :=
  (LineDeriv.lineDerivOpCLM ℂ (SchwartzMap (Coord n) ℂ) v).map_sub _ _

private theorem canonical_sub (i : Variable n) (f g : SchwartzMap (Coord n) ℂ) :
    schwartzCanonical 1 i (f-g) = schwartzCanonical 1 i f - schwartzCanonical 1 i g := by
  cases i with
  | inl i => exact (SchwartzMap.smulLeftCLM ℂ _).map_sub _ _
  | inr i => simp only [schwartzCanonical, line_sub, smul_sub]

private theorem ordinary_number_sub (f g : SchwartzMap (Coord n) ℂ) :
    numberAction (f-g) = numberAction f - numberAction g := by
  simp only [numberAction, radiusAction, canonical_sub, sub_add_sub_comm, Finset.sum_sub_distrib,
    smul_sub, sub_sub_sub_comm]

private theorem coordL2_sub (f g : SchwartzMap (Coord n) ℂ) :
    coordL2 (f-g) = coordL2 f - coordL2 g :=
  (SchwartzMap.toLpCLM ℂ (E := Coord n) (F := ℂ) 2 volume).map_sub _ _

private theorem coordinateLower_sub (i : Fin n) (f g : SchwartzMap (Coord n) ℂ) :
    normalizedLower i (f-g) = normalizedLower i f - normalizedLower i g := by
  have h : schwartzLower i (f-g) = schwartzLower i f - schwartzLower i g := by
    simp only [schwartzLower, canonical_sub, line_sub, sub_add_sub_comm]
  unfold normalizedLower
  rw [h]
  have hh : (show (oscillatorSpace n).E from coordL2 (schwartzLower i f - schwartzLower i g)) =
      (show (oscillatorSpace n).E from coordL2 (schwartzLower i f)) -
        (show (oscillatorSpace n).E from coordL2 (schwartzLower i g)) :=
    coordL2_sub _ _
  rw [hh, smul_sub]

private theorem coordinateLower_sq_bound (i : Fin n) (f : SchwartzMap (Coord n) ℂ) :
    ‖normalizedLower i f‖ ^ 2 ≤ Complex.re ⟪coordL2 f, coordL2 (numberAction f)⟫_ℂ := by
  have hs : ‖(scale 1 : ℂ)‖ ^ 2 = 1/2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (scale_pos one_pos).le, scale, Real.sq_sqrt (by positivity)]
  change ‖(scale 1 : ℂ) • coordL2 (schwartzLower i f)‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, hs, numberAction_form]
  apply mul_le_mul_of_nonneg_left
  · exact Finset.single_le_sum (f := fun j : Fin n => ‖coordL2 (schwartzLower j f)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · norm_num

/-- A single sequence of finite Hermite polynomials approximates the
state and every normalized coordinate lowering of an arbitrary Schwartz vector. -/
theorem coordinateSchwartz_lowering_approx (f : SchwartzMap (Coord n) ℂ) :
    ∃ p : ℕ → CorePoly n,
      Tendsto (fun j => coordL2 (schwartzRealize one_pos (p j))) atTop (𝓝 (coordL2 f)) ∧
      ∀ i, Tendsto (fun j => normalizedLower i (schwartzRealize one_pos (p j))) atTop
        (𝓝 (normalizedLower i f)) := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp
    ((weight_core one_pos (coordinateId n) (fun m => (level m : ℝ)) _ _).mp (numberAction_graph f))
  choose p hp using hs
  let g (j : ℕ) := schwartzRealize one_pos (p j)
  have ht' : Tendsto (fun j => (core one_pos (coordinateId n) (p j),
      core one_pos (coordinateId n) (weight one_pos (coordinateId n) (fun m => level m) (p j))))
      atTop (𝓝 (coordL2 f, coordL2 (numberAction f))) :=
    ht.congr fun j => (hp j).symm
  have h1 : Tendsto (fun j => coordL2 (g j)) atTop (𝓝 (coordL2 f)) := ht'.fst_nhds
  have h2 : Tendsto (fun j => coordL2 (numberAction (g j))) atTop (𝓝 (coordL2 (numberAction f))) := by
    refine ht'.snd_nhds.congr ?_
    intro j
    exact graphUnique (weight_graph one_pos (coordinateId n) (fun m => (level m : ℝ)) (p j))
      (numberAction_graph (g j))
  refine ⟨p, h1, fun i => ?_⟩
  have h1' : Tendsto (fun j => coordL2 (g j - f)) atTop (𝓝 0) := by
    simpa only [coordL2_sub, sub_self] using h1.sub (tendsto_const_nhds (x := coordL2 f))
  have h2' : Tendsto (fun j => coordL2 (numberAction (g j - f))) atTop (𝓝 0) := by
    simpa only [ordinary_number_sub, coordL2_sub, sub_self] using h2.sub (tendsto_const_nhds (x := coordL2 (numberAction f)))
  have hpair : Tendsto (fun j => Complex.re ⟪coordL2 (g j - f), coordL2 (numberAction (g j - f))⟫_ℂ)
      atTop (𝓝 0) := by
    have hi : Tendsto (fun j => ⟪coordL2 (g j - f), coordL2 (numberAction (g j - f))⟫_ℂ)
        atTop (𝓝 (0 : ℂ)) := by
      simpa only [inner_zero_left] using h1'.inner (𝕜 := ℂ) h2'
    exact ((Complex.continuous_re.tendsto (0 : ℂ)).comp hi).congr (fun _ => rfl)
  have hsquare : Tendsto (fun j => ‖normalizedLower i (g j - f)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) (fun j => coordinateLower_sq_bound i (g j - f)) hpair
  have hnorm := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsquare
  simp only [Real.sqrt_zero] at hnorm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm.congr fun j => by
    change Real.sqrt (‖normalizedLower i (g j - f)‖ ^ 2) = _
    rw [Real.sqrt_sq (norm_nonneg _), coordinateLower_sub]

end QG.Scalar.Laboratory
