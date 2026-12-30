import QG.ScalarModel.BlackHoles.Flight

/-! Solve and order the driven receive times for an antitone mean. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel.BH QG.ScalarModel.BH.Driven Set

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}

private theorem aperture_flow_deriv_nonneg (a : Aperture d R) (hL : 0 < Lw d R)
    {s : ℝ} (hs : Lw d R ≤ a.G s (4 * Lw d R)) :
    0 ≤ deriv (fun q => a.G q (4 * Lw d R)) s := by
  have hratio : 1 ≤ a.G s (4 * Lw d R) / Lw d R :=
    (le_div_iff₀ hL).2 (by simpa only [one_mul] using hs)
  rw [((a.flow _).2 s).deriv]
  exact mul_nonneg (mul_nonneg (by norm_num) (a.plateau.2.1 _).1) (Real.log_nonneg hratio)

private theorem aperture_flow_above_barrier (a : Aperture d R) (hL : 0 < Lw d R)
    {s : ℝ} (hs : 0 ≤ s) : 2 * Lw d R ≤ a.G s (4 * Lw d R) := by
  let g : ℝ → ℝ := fun q => a.G q (4 * Lw d R)
  have hg : Differentiable ℝ g := fun q => ((a.flow _).2 q).differentiableAt
  have hg₀ : g 0 = 4 * Lw d R := (a.flow _).1
  by_contra h
  let hits : Set ℝ := Icc 0 s ∩ {q | g q ≤ 2 * Lw d R}
  have hcompact : IsCompact hits :=
    isCompact_Icc.inter_right (isClosed_le hg.continuous continuous_const)
  have hnonempty : hits.Nonempty := ⟨s, ⟨hs, le_rfl⟩, le_of_not_ge h⟩
  obtain ⟨r, hr, hfirst⟩ := hcompact.exists_isMinOn hnonempty continuous_id.continuousOn
  have hbefore (q : ℝ) (hq : q ∈ Ioo 0 r) : 2 * Lw d R < g q := by
    apply lt_of_not_ge
    intro hq'
    exact hq.2.not_ge (isMinOn_iff.1 hfirst q ⟨⟨hq.1.le, hq.2.le.trans hr.1.2⟩, hq'⟩)
  have hmono : MonotoneOn g (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hg.continuous.continuousOn
      hg.differentiableOn
    rw [interior_Icc]
    intro q hq
    exact aperture_flow_deriv_nonneg a hL (by linarith [hbefore q hq])
  have hir : 0 ≤ r := hr.1.1
  have hstep := hmono (left_mem_Icc.2 hir) (right_mem_Icc.2 hir) hir
  have hbound : g r ≤ 2 * Lw d R := hr.2
  linarith

/-- The characteristic through four widths is continuous in flow time. -/
theorem aperture_flow_continuous (a : Aperture d R) :
    Continuous (fun s => a.G s (4 * Lw d R)) := by
  have hg : Differentiable ℝ (fun s => a.G s (4 * Lw d R)) :=
    fun s => ((a.flow _).2 s).differentiableAt
  exact hg.continuous

/-- The characteristic through four widths is monotone at nonnegative flow times. -/
theorem aperture_flow_monotone_nonneg (a : Aperture d R) (hR : 0 < R) :
    MonotoneOn (fun s => a.G s (4 * Lw d R)) (Ici 0) := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  have hg : Differentiable ℝ (fun s => a.G s (4 * Lw d R)) :=
    fun s => ((a.flow _).2 s).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hg.continuous.continuousOn hg.differentiableOn
  intro s hs
  have hs₀ : 0 ≤ s := interior_subset hs
  exact aperture_flow_deriv_nonneg a hL (by linarith [aperture_flow_above_barrier a hL hs₀])

private theorem strictMono_portTime (t : Schedule F d R s₀) (hR : 0 < R) :
    StrictMono (portTime t) := by
  have hv : 0 < d.v := lt_trans (by norm_num) d.positive.2.2.2.2.1.1
  have hτ : 0 < τ₀ d :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos hv d.positive.2.1)
  have hslots : (0 : ℝ) < t.slots := by exact_mod_cast t.nonempty
  intro u v huv
  have huv' : (u.val : ℝ) < (v.val : ℝ) :=
    Nat.cast_lt.mpr (show u.val < v.val from huv)
  have hadd : (u.val : ℝ) + 1 < (v.val : ℝ) + 1 := by linarith only [huv']
  have hscaled := div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hadd hτ) hR) hslots
  unfold portTime Schedule.date
  linarith only [hscaled]

/-- Each port has a receive time, and they occur in the same order as the ports. -/
theorem exists_routeReceive (t : Schedule F d R s₀) (hR : 0 < R) (a : Aperture d R)
    (m : ℝ → ℝ) (hm : Continuous m) (hm_anti : Antitone m) (hm_nonneg : ∀ x, 0 ≤ m x) :
    ∃ recv : t.Port → ℝ, StrictMono recv ∧
      ∀ u, recv u - portTime t u = a.G (m (recv u)) (4 * Lw d R) - Lw d R := by
  let delay : ℝ → ℝ := fun x => a.G (m x) (4 * Lw d R) - Lw d R
  let f : ℝ → ℝ := fun x => x - delay x
  have hdelay_cont : Continuous delay :=
    ((aperture_flow_continuous a).comp hm).sub continuous_const
  have hdelay_anti : Antitone delay := by
    intro x y hxy
    exact sub_le_sub_right (aperture_flow_monotone_nonneg a hR
      (hm_nonneg y) (hm_nonneg x) (hm_anti hxy)) _
  have hf_cont : Continuous f := continuous_id.sub hdelay_cont
  have hf_strict : StrictMono f := by
    intro x y hxy
    change x - delay x < y - delay y
    linarith only [hxy, hdelay_anti hxy.le]
  have hf_surj : Function.Surjective f := by
    intro z
    let lo := min 0 (z + delay 0)
    let hi := max 0 (z + delay 0)
    have hlo : f lo ≤ z := by
      change lo - delay lo ≤ z
      linarith [min_le_right 0 (z + delay 0), hdelay_anti (min_le_left 0 (z + delay 0))]
    have hhi : z ≤ f hi := by
      change z ≤ hi - delay hi
      linarith [le_max_right 0 (z + delay 0), hdelay_anti (le_max_left 0 (z + delay 0))]
    obtain ⟨x, -, h⟩ := intermediate_value_Icc (min_le_max (a := 0) (b := z + delay 0))
      hf_cont.continuousOn (show z ∈ Icc (f lo) (f hi) from ⟨hlo, hhi⟩)
    exact ⟨x, h⟩
  choose recv hrecv using fun u : t.Port => hf_surj (portTime t u)
  refine ⟨recv, ?_, ?_⟩
  · intro u v huv
    apply hf_strict.lt_iff_lt.mp
    rw [hrecv, hrecv]
    exact strictMono_portTime t hR huv
  · intro u
    change recv u - portTime t u = delay (recv u)
    have h := hrecv u
    change recv u - delay (recv u) = portTime t u at h
    linarith

end QG.Scalar.Records
