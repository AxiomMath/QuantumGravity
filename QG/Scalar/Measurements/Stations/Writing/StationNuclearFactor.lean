import QG.Scalar.Measurements.Stations.QuantumFields.StationRealNuclear

/-! Finite balanced factors of a real nuclear operator on finitely many inputs. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem stationNuclear_balance (v : E) (w : F) :
    ∃ g : E, ∃ u : F, ‖g‖ ^ 2 = ‖v‖ * ‖w‖ ∧ ‖u‖ ^ 2 = ‖v‖ * ‖w‖ ∧
      ∀ x : E, ⟪g, x⟫_ℝ • u = ⟪v, x⟫_ℝ • w := by
  by_cases hv : v = 0
  · exact ⟨0, 0, by simp [hv], by simp [hv], by simp [hv]⟩
  by_cases hw : w = 0
  · exact ⟨0, 0, by simp [hw], by simp [hw], by simp [hw]⟩
  let a := Real.sqrt (‖v‖ * ‖w‖)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hmass : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnorm {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {z : X} (hz : z ≠ 0) :
      ‖(a / ‖z‖) • z‖ ^ 2 = ‖v‖ * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg ha (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    exact Real.sq_sqrt hmass
  refine ⟨(a / ‖v‖) • v, (a / ‖w‖) • w, hnorm hv, hnorm hw, fun x => ?_⟩
  have hscale : a / ‖v‖ * (a / ‖w‖) = 1 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hmass,
      div_self (mul_ne_zero (norm_ne_zero_iff.mpr hv) (norm_ne_zero_iff.mpr hw))]
  calc
    _ = ((a / ‖v‖ * (a / ‖w‖)) * ⟪v, x⟫_ℝ) • w := by
      rw [real_inner_smul_left, smul_smul]
      congr 1
      ring
    _ = _ := by rw [hscale, one_mul]

/-- A finite family of inputs admits an exact rank-one representation with
the nuclear budget plus one on each squared norm sum. -/
theorem stationNuclearFactor_exists {T : E →L[ℝ] F} {K : ℝ}
    (h : StationNuclearSeries T K) {ι : Type} [Finite ι] (x : ι → E) :
    ∃ (n : ℕ) (g : Fin n → E) (u : Fin n → F),
      (∑ j, ‖g j‖ ^ 2) ≤ K + 1 ∧ (∑ j, ‖u j‖ ^ 2) ≤ K + 1 ∧
        ∀ i, T (x i) = ∑ j, ⟪g j, x i⟫_ℝ • u j := by
  classical
  obtain ⟨r, u₀, v₀, hu₀, hv₀, hmass, hsum⟩ := h.expansion
  let M := Submodule.span ℝ (Set.range x)
  let : FiniteDimensional ℝ M := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  let d := Module.finrank ℝ M
  let b : OrthonormalBasis (Fin d) ℝ M := stdOrthonormalBasis ℝ M
  let ε : ℝ := (1 + (d : ℝ))⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hlim : Tendsto
      (fun s : Finset (Σ j, Fin (r j)) => ∑ j ∈ s, InnerProductSpace.rankOne ℝ (u₀ j) (v₀ j))
      atTop (𝓝 T) := hsum
  obtain ⟨s, hs⟩ := (hlim.eventually (Metric.ball_mem_nhds T hε)).exists
  let P : E →L[ℝ] F := ∑ j ∈ s, InnerProductSpace.rankOne ℝ (u₀ j) (v₀ j)
  let D := T - P
  have hD : ‖D‖ < ε := by
    change dist P T < ε at hs
    rwa [dist_eq_norm, norm_sub_rev] at hs
  have hb (j : Fin d) : ‖(b j : E)‖ = 1 := b.orthonormal.norm_eq_one j
  have hpart : (∑ j : ↥s, ‖v₀ j‖ * ‖u₀ j‖) ≤ K := by
    simp only [hu₀, mul_one]
    rw [Finset.sum_coe_sort s (fun j => ‖v₀ j‖)]
    exact (hv₀.sum_le_tsum s (fun j _ => norm_nonneg (v₀ j))).trans hmass
  have hresid : (∑ j : Fin d, ‖(b j : E)‖ * ‖D (b j)‖) ≤ 1 := by
    calc
      _ ≤ ∑ _ : Fin d, ε := Finset.sum_le_sum fun j _ => by
        rw [hb j, one_mul]
        simpa only [hb j, mul_one] using D.le_of_opNorm_le hD.le (b j : E)
      _ = (d : ℝ) * ε := by simp
      _ ≤ 1 := by
        change (d : ℝ) * (1 + (d : ℝ))⁻¹ ≤ 1
        rw [← div_eq_mul_inv]
        exact (div_le_one₀ (by positivity)).mpr (by linarith)

  let I := ↥s ⊕ Fin d
  let v : I → E := Sum.elim (fun j => v₀ j) (fun j => (b j : E))
  let w : I → F := Sum.elim (fun j => u₀ j) (fun j => D (b j))
  have hbudget : (∑ j, ‖v j‖ * ‖w j‖) ≤ K + 1 := by
    change (∑ j : ↥s ⊕ Fin d, ‖v j‖ * ‖w j‖) ≤ K + 1
    simpa only [Fintype.sum_sum_type, v, w, Sum.elim_inl, Sum.elim_inr] using add_le_add hpart hresid
  have hexact (i : ι) : T (x i) = ∑ j, ⟪v j, x i⟫_ℝ • w j := by
    let y : M := ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hbasis : (∑ j : Fin d, ⟪(b j : E), x i⟫_ℝ • (b j : E)) = x i := by
      change (∑ j : Fin d, ⟪b j, y⟫_ℝ • (b j : E)) = (y : E)
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        congrArg M.subtype (b.sum_repr' y)
    have hResidual : (∑ j : Fin d, ⟪(b j : E), x i⟫_ℝ • D (b j)) = D (x i) := by
      simpa only [map_sum, map_smul] using congrArg D hbasis
    have hPartial : (∑ j : ↥s, ⟪v₀ j, x i⟫_ℝ • u₀ j) = P (x i) := by
      rw [Finset.sum_coe_sort s (fun j => ⟪v₀ j, x i⟫_ℝ • u₀ j)]
      simp only [P, sum_apply, InnerProductSpace.rankOne_apply]
    change T (x i) = ∑ j : ↥s ⊕ Fin d, ⟪v j, x i⟫_ℝ • w j
    simp only [Fintype.sum_sum_type, v, w, Sum.elim_inl, Sum.elim_inr, hPartial, hResidual]
    change T (x i) = P (x i) + (T (x i) - P (x i))
    abel

  choose g u hg hu hvalue using fun j : I => stationNuclear_balance (v j) (w j)
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, g ∘ e, u ∘ e, ?_, ?_, fun i => ?_⟩
  · change (∑ j, ‖g (e j)‖ ^ 2) ≤ K + 1
    rw [e.sum_comp (fun j => ‖g j‖ ^ 2)]
    simpa only [hg] using hbudget
  · change (∑ j, ‖u (e j)‖ ^ 2) ≤ K + 1
    rw [e.sum_comp (fun j => ‖u j‖ ^ 2)]
    simpa only [hu] using hbudget
  · change T (x i) = ∑ j, ⟪g (e j), x i⟫_ℝ • u (e j)
    rw [e.sum_comp (fun j => ⟪g j, x i⟫_ℝ • u j)]
    simpa only [hvalue] using hexact i

end QG.Scalar.Measurements.Stations
