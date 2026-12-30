import QG.Scalar.Scattering.Radial.OccupationRadialCarrier
import QG.Scalar.Scattering.Delay.StarRadialAdjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Skew adjoints for the radial transform in physical Fock coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

theorem radialWidthOperator_adjoint (ϑ : Cutoff) (w : Option ℝ) :
    (radialWidthOperator ϑ w).adjoint = -radialWidthOperator ϑ w := by
  cases w with
  | none => exact starRadialOperator_adjoint ϑ
  | some w => exact radialFourierOperator_adjoint ϑ w

theorem radialProductOperator_skew_inner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : RadialScalarL2 →L[ℂ] RadialScalarL2) (hT : T.adjoint = -T)
    (u v : RadialProductL2 μ) :
    ⟪radialProductOperator μ T u, v⟫_ℂ = -⟪u, radialProductOperator μ T v⟫_ℂ := by
  have hf (u : RadialProductL2 μ) :
      radialFubini μ (radialProductOperator μ T u) = T.compLpL 2 μ (radialFubini μ u) :=
    (radialFubini μ).apply_symm_apply _
  rw [← (radialFubini μ).inner_map_map, ← (radialFubini μ).inner_map_map u,
    hf, hf, L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLpL (p := 2) (μ := μ) (radialFubini μ u),
    T.coeFn_compLpL (p := 2) (μ := μ) (radialFubini μ v)] with x hu hv
  rw [hu, hv, ← ContinuousLinearMap.adjoint_inner_right, hT, neg_apply, inner_neg_right]

variable {H : Hilbert}

private def restSpinMap (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar) (n : ℕ) :
    H.E →ₗ[ℂ] PiLp 2 (fun _ : Spins (2+n) => Lp ℂ 2 (occupationLogMassProduct n)) where
  toFun v := WithLp.toLp 2 (fun i => occupationFockRestLp c ϑ F n i v)
  map_add' v w := by ext i : 1; exact map_add (occupationFockRestLp c ϑ F n i) v w
  map_smul' a v := by ext i : 1; exact map_smul (occupationFockRestLp c ϑ F n i) a v

private def cartesianSpinMap (c : Constants) (F : Fock H c.hbar) (n : ℕ) :
    H.E →ₗ[ℂ] PiLp 2 (fun _ : Spins (2+n) => Lp ℂ 2 (volume : Measure (Shell (2+n)))) where
  toFun v :=
    let S : Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
    WithLp.toLp 2 (fun i => S.coordinate ⟨2+n,i⟩ v)
  map_add' v w := by
    let S : Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
    ext i : 1
    exact map_add (S.coordinate ⟨2+n,i⟩) v w
  map_smul' a v := by
    let S : Boson.Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
    ext i : 1
    exact map_smul (S.coordinate ⟨2+n,i⟩) a v

private theorem cartesianSpinMap_apply (c : Constants) (F : Fock H c.hbar) (n : ℕ)
    (i : Spins (2+n)) (u : H.E) :
    cartesianSpinMap c F n u i = Recognition.sqRep volume (fun k => F.wave (2+n) u k i) := rfl

/-- The Fock rest-wave chart preserves the physical pairing, including all spin components. -/
theorem occupationFockRestLp_sector_inner (c : Constants) (ϑ : Cutoff) (F : Fock H c.hbar)
    (n : ℕ) (u v : H.E) :
    sectorInner (F.wave (2+n) u) (F.wave (2+n) v) =
      ∑ i, ⟪occupationFockRestLp c ϑ F n i u, occupationFockRestLp c ϑ F n i v⟫_ℂ := by
  let R := restSpinMap c ϑ F n
  let C := cartesianSpinMap c F n
  have hnorm (w : H.E) : ‖R w‖ ^ 2 = ‖C w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    change (∑ i, ‖occupationFockRestLp c ϑ F n i w‖ ^ 2) =
      ∑ i, ‖cartesianSpinMap c F n w i‖ ^ 2
    simp only [cartesianSpinMap_apply]
    rw [← occupationFockRestLp_sector_diag, sectorInner_diag_eq_sum_sqRep (F.valid _ _)]
  have he : ⟪C u, C v⟫_ℂ = ⟪R u, R v⟫_ℂ := by
    rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four (R u) (R v)]
    simp only [← map_add, ← map_sub, ← map_smul]
    simp only [← RCLike.ofReal_pow, hnorm]
  have hc : sectorInner (F.wave (2+n) u) (F.wave (2+n) v) = ⟪C u, C v⟫_ℂ := by
    rw [PiLp.inner_apply, sectorInner, integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => (Recognition.sqInner
        ((F.valid (2+n) u).1 i) ((F.valid (2+n) v).1 i)).symm
    · exact fun i _ => ((F.valid (2+n) u).1 i).star.integrable_mul ((F.valid (2+n) v).1 i)
  exact hc.trans he

theorem occupationRadialCarrier_adjoint {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (w : ℕ → Option ℝ) (hw : ∀ n, WidthValid (w n)) :
    (occupationRadialCarrier x ϑ w hw).op.adjoint = -(occupationRadialCarrier x ϑ w hw).op := by
  let T := occupationRadialCarrier x ϑ w hw
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro u v
  rw [neg_apply, inner_neg_left]
  apply ((x.F.inner (T.op u) v).neg).unique
  refine (x.F.inner u (T.op v)).congr_fun fun n => ?_
  by_cases hn : 2 ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [occupationFockRestLp_sector_inner c ϑ x.F, occupationFockRestLp_sector_inner c ϑ x.F]
    simp only [occupationFockRestLp_carrier T (occupationRadialCarrier_restScreen x ϑ w),
      radialProductOperator_skew_inner _ _ (radialWidthOperator_adjoint ϑ _), Finset.sum_neg_distrib,
      neg_neg]
  · rw [Boson.sectorInner_congr (EventuallyEq.refl _ _)
      (T.wave_small (Nat.lt_of_not_ge hn) v),
      Boson.sectorInner_congr (T.wave_small (Nat.lt_of_not_ge hn) u)
      (EventuallyEq.refl _ _)]
    simp [sectorInner]

theorem occupationRadialCarrier_adjoint_tendsto {c : Constants} (x : Realized c) (ϑ : Cutoff)
    (w : ℕ → Option ℝ) (hw : ∀ n, WidthValid (w n)) (outgoing : Bool) (v : x.H.E) :
    Tendsto (fun t : ℝ => x.F.free (-t)
      ((occupationRadialCarrier x ϑ w hw).op.adjoint (x.F.free t v)))
      (if outgoing then atTop else atBot)
      (𝓝 (-(if outgoing then Complex.I else -Complex.I) • fockHighCountProjection x.F v)) := by
  rw [occupationRadialCarrier_adjoint]
  simpa only [neg_apply, map_neg, neg_smul] using
    (occupationRadialCarrier_tendsto x ϑ w hw outgoing v).neg

end QG.Scalar.Scattering
