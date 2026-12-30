import QG.Scalar.Scattering.LateTime.Groups.LateGroupBuffer

/-! A Lipschitz input cutoff at polynomial cost. Only the small volume
where the cutoff differs from one enters the operator norm error. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

theorem late_buffer_cut {X : Type} [NormedAddCommGroup X] (S : Set X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : X → ℝ, (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ (∀ x ∈ S, χ x = 1) ∧
      (∀ x y, |χ x - χ y| ≤ δ⁻¹*‖x-y‖) ∧ ∀ y, χ y ≠ 0 → ∃ x ∈ S, ‖x-y‖ ≤ δ := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,zero_le_one⟩,by simp,
      fun _ _ => by rw [sub_zero,abs_zero]; positivity,fun _ h => (h rfl).elim⟩
  let χ (x : X) := max 0 (1-δ⁻¹*Metric.infDist x S)
  refine ⟨χ,fun x => ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _
    (mul_nonneg (inv_nonneg.mpr hδ.le) Metric.infDist_nonneg))⟩,?_,?_,?_⟩
  · intro x hx
    simp only [χ,Metric.infDist_zero_of_mem hx,mul_zero,sub_zero,max_eq_right zero_le_one]
  · intro x y
    have h := (Metric.lipschitz_infDist_pt S).dist_le_mul x y
    rw [dist_eq_norm,Real.norm_eq_abs,dist_eq_norm,NNReal.coe_one,one_mul] at h
    unfold χ
    rw [max_comm 0,max_comm (0:ℝ)]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hδ),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le)
  intro y hy
  have hl : δ⁻¹ * Metric.infDist y S < 1 :=
    lt_of_not_ge fun h => hy (max_eq_left (sub_nonpos.mpr h))
  rw [inv_mul_lt_iff₀ hδ,mul_one] at hl
  obtain ⟨x,hx,hd⟩ := (Metric.infDist_lt_iff hs).mp hl
  exact ⟨x,hx,(dist_eq_norm x y).symm.trans_le ((dist_comm x y).trans_le hd.le)⟩

/-- The parameter η is chosen before the target gain in variation.
The exceptional set has square-root volume at most η. -/
theorem late_group_cut (n : ℕ) :
    ∃ r : ℕ, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ {π : SignedPhasePartition n}, FieldMany π →
    ∀ I : Finset (Fin n), I.Nonempty → ∃ χ : Shell n → ℝ,
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x y, |χ x - χ y| ≤ (η^r)⁻¹ * ‖x-y‖) ∧
      (∀ x, χ x ≠ 0 → LateGroupGood I π (η^8) x) ∧
      (volume : Measure (Shell n)) {x | ‖x‖ ≤ 1 ∧ χ x ≠ 1} ≤ ENNReal.ofReal (η^2) := by
  obtain ⟨C,hC,hbad⟩ := late_group_removal n
  obtain ⟨r,hr⟩ := late_group_buffer n
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hr
  refine ⟨4*r,?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT hε,
    Ioc_mem_nhdsGT (inv_pos.mpr (by positivity : 0 < C+1))] with η hη hη' hηC π hp I hI
  have h₀ := hη.1
  have h₄ := pow_le_of_le_one h₀.le hη.2 (by decide : 4 ≠ 0)
  have h := he (show η^4 ∈ Ioc (0:ℝ) ε from ⟨by positivity,h₄.trans hη'.2⟩)
  let S := {x : Shell n | ‖x‖ ≤ 1 ∧ LateGroupGood I π (η^4) x}
  obtain ⟨χ,hχ,hfix,hL,hclose⟩ := late_buffer_cut S (pow_pos h₀ (4*r))
  refine ⟨χ,hχ,hL,?_,?_⟩
  · intro y hy
    obtain ⟨x,⟨hx,hgood⟩,hd⟩ := hclose y hy
    obtain ⟨g,hg,_⟩ := hp
    rw [pow_mul] at hd
    rw [show 8 = 4*2 by decide,pow_mul η 4 2]
    exact h I π hg.1 x hx hgood y hd
  have hs : {x : Shell n | ‖x‖ ≤ 1 ∧ χ x ≠ 1} ⊆
      {x | ‖x‖ ≤ 1 ∧ ¬ LateGroupGood I π (η^4) x} :=
    fun x hx => ⟨hx.1,fun h => hx.2 (hfix x ⟨hx.1,h⟩)⟩
  refine (measure_mono hs).trans ((hbad _ ⟨by positivity,h₄.trans hη.2⟩ hp I hI).trans
    (ENNReal.ofReal_le_ofReal ?_))
  have hc : C * η ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) h₀.le).trans ?_
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < C+1)).mp (by rw [one_div]; exact hηC.2)
  rw [show C*η^4 = (C*η)*η^3 by ring]
  exact (mul_le_of_le_one_left (by positivity) hc).trans
    (pow_le_pow_of_le_one h₀.le hη.2 (by decide))

end QG.Scalar.Scattering
