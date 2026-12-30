import QG.Scalar.Geometry.Normalization.RecenterShear
import QG.Canonical.BlackHoles.Composite

/-! Exact installation of the shear and scale shift on a supplied
normal Gaussian state at physical dilation. -/

noncomputable section
open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical Canonical.BH.Calibration

private def transportState {H : Hilbert} (U : Unitary H H) (σ : State H) : State H where
  vec i := U (σ.vec i)
  trace_one := by simpa only [U.norm_map] using σ.trace_one

private theorem transported_reversed_read {H : Hilbert} (U : Unitary H H) (σ : State H) (B : Op H) :
    (transportState U σ).read (pullOp U.symm B) = σ.read B := by
  unfold Density.read
  apply tsum_congr
  intro i
  change ⟪U (σ.vec i), U (B (U.symm (U (σ.vec i))))⟫_ℂ = ⟪σ.vec i, B (σ.vec i)⟫_ℂ
  rw [U.symm_apply_apply, U.inner_map_map]

/-- The actual load applies the scalar shift, Weyl load, shear and
recentering in the certified order. Only the normal centred Gaussian
on the dilated covariance remains as an input. -/
theorem loaded_prepared_of_centeredGaussian {c : Constants} {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (base : ℝ → State x.H)
    (hbase : ∀ᶠ R in atTop, ∀ f, Amplitude f →
      (base R).read (unitaryOp (x.F.D (dilate (length c R) f))) =
        Complex.exp (-(gaussian p n (A.tangent a p.date) f / 2 : ℝ) : ℂ)) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, prepared T D M v R ∧
        ∃ s, recentered D x R s ∧ ∀ i, (T.ρ R).vec i =
          loadOrder w R (A.y a) s (multiplier D M • v) ((base R).vec i) := by
  have hx (R : ℝ) (hR : 0 < R) : ∃ s, recentered D x R s :=
    recentered_exists D x R (show 0 < R * c.length from
      mul_pos hR (Real.sqrt_pos.2 (mul_pos c.gravity c.quantum)))
  let s (R : ℝ) := if hR : 0 < R then (hx R hR).choose else 0
  let ρ (R : ℝ) := transportState (loadOrder w R (A.y a) (s R) (multiplier D M • v)) (base R)
  refine ⟨⟨ρ, D, M, v⟩, rfl, rfl, rfl, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hbase] with R hR hG
  have hs : recentered D x R (s R) := by
    simpa only [s, dite_eq_left hR] using (hx R hR).choose_spec
  exact ⟨⟨s R, hs, fun f hf => (transported_reversed_read _ _ _).trans (hG f hf)⟩,
    s R, hs, fun _ => rfl⟩

/-- The actual load applies the scalar shift, Weyl load, shear and
recentering in the certified order. Only the normal centred Gaussian
on the dilated covariance remains as an input. -/
theorem prepared_of_centeredGaussian {c : Constants} {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : Field x} {A : Canonical.BH.Continuation g J} {a : ℝ} {p : Prior} {n : ℕ}
    (D : Difference p n (A.tangent a p.date)) (M : Branch (A.y a) (A.a a)) (v : Amp)
    (base : ℝ → State x.H)
    (hbase : ∀ᶠ R in atTop, ∀ f, Amplitude f →
      (base R).read (unitaryOp (x.F.D (dilate (length c R) f))) =
        Complex.exp (-(gaussian p n (A.tangent a p.date) f / 2 : ℝ) : ℂ)) :
    ∃ T : Control p w A a n, T.diff = D ∧ T.mass = M ∧ T.velocity = v ∧
      ∀ᶠ R in atTop, prepared T D M v R := by
  obtain ⟨T, hD, hM, hv, hT⟩ := loaded_prepared_of_centeredGaussian D M v base hbase
  exact ⟨T, hD, hM, hv, hT.mono fun _ h => h.1⟩

end QG.Scalar.Geometry
