import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Strong limits of compatible uniformly bounded energy compressions. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false

/-- A uniformly bounded sequence of compatible compressions has a strong
limit with the same operator norm bound and all the prescribed compressions. -/
theorem newton_colour_tower {H : Hilbert} (E : Spectrum H) (T : ℕ → Op H)
    {C : ℝ} (hC : 0 ≤ C) (hT : ∀ j, ‖T j‖ ≤ C)
    (hComp : ∀ i j : ℕ, i ≤ j → E.P (Iic (i : ℝ)) * T j * E.P (Iic (i : ℝ)) = T i) :
    ∃ U : Op H, (∀ v, Tendsto (fun j => T j v) atTop (𝓝 (U v))) ∧ ‖U‖ ≤ C ∧
      ∀ i : ℕ, E.P (Iic (i : ℝ)) * U * E.P (Iic (i : ℝ)) = T i := by
  let P (i : ℕ) := E.P (Iic (i : ℝ))
  have hNorm (j : ℕ) (v : H.E) : ‖T j v‖ ≤ C * ‖v‖ :=
    (T j).le_of_opNorm_le (hT j) v
  have hNest {i j : ℕ} (hij : i ≤ j) (v : H.E) : P j (P i v) = P i v := by
    have hSub : Iic (i : ℝ) ⊆ Iic (j : ℝ) := Iic_subset_Iic.mpr (by exact_mod_cast hij)
    change (E.P (Iic (j : ℝ)) * E.P (Iic (i : ℝ))) v = _
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_eq_right.mpr hSub]
  have hCore (k : ℕ) (v : H.E) (hv : P k v = v) : CauchySeq (fun j => T j v) := by
    have hProj {i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) : P i (T j v) = T i v := by
      have hFix : P i v = v := by rw [← hv]; exact hNest hki v
      have h : P i (T j (P i v)) = T i v := DFunLike.congr_fun (hComp i j hij) v
      rwa [hFix] at h
    have hSquare {i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) :
        ‖T j v - T i v‖ ^ 2 = ‖T j v‖ ^ 2 - ‖T i v‖ ^ 2 := by
      have hInner : ⟪T j v, T i v⟫_ℂ = ⟪T i v, T i v⟫_ℂ := by
        have hSelf : (P i).adjoint = P i := E.symm _ measurableSet_Iic
        calc
          _ = ⟪T j v, P i (T i v)⟫_ℂ := congrArg (fun z => ⟪T j v, z⟫_ℂ) (hProj hki le_rfl).symm
          _ = _ := by rw [← ContinuousLinearMap.adjoint_inner_left (P i), hSelf, hProj hki hij]
      rw [norm_sub_sq (𝕜 := ℂ), hInner, inner_self_eq_norm_sq]
      ring
    let a (j : ℕ) := ‖T (max k j) v‖ ^ 2
    have ha : Monotone a := fun i j hij =>
      sub_nonneg.mp ((hSquare (le_max_left k i) (max_le_max le_rfl hij)) ▸ sq_nonneg _)
    have hAbove : BddAbove (range a) := by
      refine ⟨(C * ‖v‖) ^ 2, ?_⟩
      rintro b ⟨j, hj⟩
      rw [← hj]
      exact pow_le_pow_left₀ (norm_nonneg _) (hNorm (max k j) v) 2
    have hLim := tendsto_atTop_ciSup ha hAbove
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨i, hi⟩ := eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hLim _ (sq_pos_of_pos hε)).and (eventually_ge_atTop k))
    obtain ⟨hiClose, hki⟩ := hi i le_rfl
    refine ⟨i, fun j hij => ?_⟩
    have hjAbove : a j ≤ ⨆ n, a n := le_ciSup hAbove j
    rw [Real.dist_eq, abs_lt] at hiClose
    have hGap : a j - a i < ε ^ 2 := by linarith only [hjAbove, hiClose.1]
    change ‖T (max k j) v‖ ^ 2 - ‖T (max k i) v‖ ^ 2 < ε ^ 2 at hGap
    rw [max_eq_right (hki.trans hij), max_eq_right hki, ← hSquare hki hij] at hGap
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hGap
  have hDist (j : ℕ) (v w : H.E) : dist (T j v) (T j w) ≤ C * dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hNorm j (v - w)
  have hCauchy (v : H.E) : CauchySeq (fun j => T j v) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    let δ := ε / 3 / (C + 1)
    have hC₁ : 0 < C + 1 := by positivity
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto E v) δ hδ).exists
    let w := P k v
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp (hCore k w (hNest le_rfl v)) (ε / 3) (by positivity)
    have hPrice : C * dist w v < ε / 3 := by
      calc
        _ ≤ (C + 1) * dist w v := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C + 1) * δ := mul_lt_mul_of_pos_left hk hC₁
        _ = ε / 3 := mul_div_cancel₀ _ hC₁.ne'
    refine ⟨N, fun j hj => ?_⟩
    have hLeft : dist (T j v) (T j w) < ε / 3 :=
      ((hDist j v w).trans_eq (congrArg (C * ·) (dist_comm v w))).trans_lt hPrice
    have hRight : dist (T N w) (T N v) < ε / 3 := (hDist N w v).trans_lt hPrice
    calc
      _ ≤ dist (T j v) (T j w) + dist (T j w) (T N v) := dist_triangle _ _ _
      _ ≤ dist (T j v) (T j w) + (dist (T j w) (T N w) + dist (T N w) (T N v)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε := by linarith only [hLeft, hN j hj, hRight]
  choose f hf using fun v => cauchySeq_tendsto_of_complete (hCauchy v)
  let L : H.E →ₗ[ℂ] H.E :=
    { toFun := f
      map_add' := fun u v => tendsto_nhds_unique (hf (u + v))
        (((hf u).add (hf v)).congr fun j => ((T j).map_add u v).symm)
      map_smul' := fun a u => tendsto_nhds_unique (hf (a • u))
        (((hf u).const_smul a).congr fun j => ((T j).map_smul a u).symm) }
  have hL (v : H.E) : ‖L v‖ ≤ C * ‖v‖ := le_of_tendsto' (hf v).norm fun j => hNorm j v
  let U : Op H := L.mkContinuous C hL
  refine ⟨U, fun v => hf v, L.mkContinuous_norm_le hC hL, fun i => ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change P i (U (P i v)) = T i v
  refine tendsto_nhds_unique (((P i).continuous.tendsto _).comp (hf (P i v))) ?_
  refine (tendsto_const_nhds (x := T i v)).congr' ?_
  filter_upwards [eventually_ge_atTop i] with j hij
  exact (DFunLike.congr_fun (hComp i j hij) v).symm

end QG.Scalar.Fields
