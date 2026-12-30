import QG.Scalar.Fields.Returns.Sharp.SharpRowInterior
import QG.Scalar.Fields.Returns.Sharp.SharpRowWait
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Spectral.Powers

/-! Transfer from the exact table on the unshifted row to its compression. -/
noncomputable section

open Filter Set MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Recognition QG.Spectral QG.Boson

private theorem unshifted_fixed {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p) {v : x.H.E}
    (hv : M.P false v = v) : M.fixed v = v := by
  have hd : M.P true * M.P false = 0 := by
    have he := congrArg (fun T : Op x.H => star T) M.distinct
    simpa only [star_mul, star_zero, (M.rows true).1.1.star_eq,
      (M.rows false).1.1.star_eq] using he
  have h1 : M.P true v = 0 := by
    have he := DFunLike.congr_fun hd v
    simpa only [mul_apply_eq_comp, hv, zero_apply] using he
  have h2 : M.moving * M.P true = M.moving := by
    have he := congrArg (fun T : Op x.H => star T) M.reserved.2
    simpa only [star_mul, M.reserved.1.1.star_eq, (M.rows true).1.1.star_eq] using he
  have h3 : M.moving v = 0 := by
    have he := DFunLike.congr_fun h2 v
    simpa only [mul_apply_eq_comp, h1, map_zero] using he.symm
  rw [M.pa]
  simp [hv, h1, h3]

private theorem bin_fixes {H : Hilbert} (A : Spectrum H) (P : Op H)
    (hP : P * P = P) {U : Set ℝ} (hU : MeasurableSet U)
    (hC : Commute P (A.P U)) {v : H.E} (hv : v ∈ range (A.P U * P)) :
    P v = v ∧ A.P U v = v := by
  obtain ⟨z,rfl⟩ := hv
  constructor
  · change (P * (A.P U * P)) z = _
    rw [← mul_assoc, hC.eq, mul_assoc, hP]
  · change ((A.P U) * (A.P U * P)) z = _
    rw [← mul_assoc, ← A.inter U U hU hU, inter_self]

private def centered (a : ℝ) (e : ℝ) : ℂ := (e-a : ℝ)

private theorem centered_measurable (a : ℝ) : Measurable (centered a) := by
  unfold centered
  fun_prop

private theorem centered_cut_bound (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (e : ℝ) :
    ‖(Icc (a-r) (a+r)).indicator (centered a) e‖ ≤ r := by
  by_cases he : e ∈ Icc (a-r) (a+r)
  · rw [indicator_of_mem he, centered, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [he.1], by linarith [he.2]⟩
  · simpa [indicator_of_notMem he] using hr

private theorem centered_cut_bb (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsBoundedBorel ((Icc (a-r) (a+r)).indicator (centered a)) :=
  ⟨(centered_measurable a).indicator measurableSet_Icc, r, centered_cut_bound a hr⟩

private theorem centered_agrees_shift (a : ℝ) :
    centered a = fun e : ℝ => ((e + (-a) : ℝ) : ℂ) := by
  funext e
  simp [centered, sub_eq_add_neg]

private theorem compressed_center_iterates {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p)
    (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) {v : x.H.E}
    (hrow : M.P false v = v) (hbin : M.table.P (Icc (a-r) (a+r)) v = v) :
    ∃ w, iteratedGraph (M.compressed.mult (centered a)) n v w ∧ ‖w‖ ≤ r^n * ‖v‖ := by
  induction n generalizing v with
  | zero => exact ⟨v, rfl, by simp⟩
  | succ n ih =>
    let U := Icc (a-r) (a+r)
    change M.table.P U v = v at hbin
    let g := U.indicator (centered a)
    let T := M.table.bounded g
    have hU : MeasurableSet U := measurableSet_Icc
    have hg : IsBoundedBorel g := centered_cut_bb a hr
    have hrow' : M.P false (T v) = T v := by
      have hC := bounded_commutes_of_events M.table (M.P false)
        (fun E hE => (M.spectral E hE false).1) hg
      simpa only [T, mul_apply_eq_comp, hrow] using DFunLike.congr_fun hC.eq v
    have hbin' : M.table.P U (T v) = T v := by
      have hC := bounded_commutes_of_events M.table (M.table.P U)
        (fun E hE => projectionsCommute M.table hU hE) hg
      simpa only [T, mul_apply_eq_comp, hbin] using DFunLike.congr_fun hC.eq v
    have hAE : ∀ᵐ e ∂M.table.law v, e ∈ U := by
      rw [← hbin, projLaw M.table hU]
      exact ae_restrict_mem hU
    have hT : Graph (M.table.mult (centered a)) v (T v) :=
      (graphCongr M.table (centered_measurable a) hg.1
        (hAE.mono fun e he => (indicator_of_mem he _).symm)).2
        (graphBounded M.table hg v)
    have hop : Graph M.table.operator v (T v + a • v) := by
      apply (shiftGraph M.table (-a) v (T v + a • v)).1
      simpa only [← centered_agrees_shift, neg_smul, add_neg_cancel_right] using hT
    obtain ⟨y,hy,hcomp⟩ := M.price v hop.choose
    rw [unshifted_fixed M hrow] at hy
    rw [← graphUnique hop hy, map_add, ← Complex.coe_smul, map_smul,
      unshifted_fixed M hrow, unshifted_fixed M hrow', Complex.coe_smul] at hcomp
    have hc : Graph (M.compressed.mult (centered a)) v (T v) := by
      have he := (shiftGraph M.compressed (-a) v (T v + a • v)).2 hcomp
      simpa only [← centered_agrees_shift, neg_smul, add_neg_cancel_right] using he
    obtain ⟨w,hw,hn⟩ := ih hrow' hbin'
    refine ⟨w, ⟨T v, hc, hw⟩, hn.trans ?_⟩
    calc
      r ^ n * ‖T v‖ ≤ r ^ n * (r * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left (T.le_of_opNorm_le ?_ v) (pow_nonneg hr _)
        exact boundedNorm M.table hg hr (centered_cut_bound a hr)
      _ = r ^ (n+1) * ‖v‖ := by rw [pow_succ, mul_assoc]

private theorem law_support_of_center_iterates {H : Hilbert} (B : Spectrum H)
    (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (v : H.E)
    (ht : ∀ n, ∃ w, iteratedGraph (B.mult (centered a)) n v w ∧ ‖w‖ ≤ r^n * ‖v‖) :
    ∀ᵐ e ∂B.law v, e ∈ Icc (a-r) (a+r) := by
  have htail (t : ℝ) (hrt : r < t) : ∀ᵐ e ∂B.law v, ‖centered a e‖ < t := by
    let E := {e | t ≤ ‖centered a e‖}
    have hE : MeasurableSet E := measurableSet_le measurable_const (centered_measurable a).norm
    have ht₀ : 0 < t := hr.trans_lt hrt
    have hnorm (n : ℕ) : ‖B.P E v‖ ≤ (r/t)^n * ‖v‖ := by
      obtain ⟨w, hw, hn⟩ := ht n
      have hgraph := (iteratedGraph_iff B (centered_measurable a) n v w).1 hw
      let b : ℂ := ((t ^ n : ℝ) : ℂ)
      have hb := bbSmul b (indBB hE)
      have hbounded : Graph (B.mult (b • ind E)) v (b • B.P E v) := by
        simpa only [bounded_smul B (indBB hE), boundedInd B hE, smul_apply] using graphBounded B hb v
      obtain ⟨u, hu, hnu⟩ := graphOfDomination hb.1 ((centered_measurable a).pow_const n) hgraph
        zero_le_one (ae_of_all _ fun e => by
          by_cases he : e ∈ E
          · have he' : t ≤ ‖centered a e‖ := he
            simpa only [Pi.smul_apply, ind, indicator_of_mem he, Pi.one_apply, smul_eq_mul, mul_one, one_mul,
              b, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht₀.le n),
              Pi.pow_apply, norm_pow] using pow_le_pow_left₀ ht₀.le he' n
          · simp [Pi.smul_apply, ind, he, norm_nonneg])
      rw [graphUnique hu hbounded, norm_smul, one_mul] at hnu
      change ‖((t ^ n : ℝ) : ℂ)‖ * ‖B.P E v‖ ≤ ‖w‖ at hnu
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht₀.le n)] at hnu
      rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht₀ n), mul_comm]
      exact hnu.trans hn
    have hlimit : Tendsto (fun n : ℕ => (r/t)^n * ‖v‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hr ht₀.le) ((div_lt_one ht₀).mpr hrt)).mul_const ‖v‖
    have hzero := norm_le_zero_iff.mp (ge_of_tendsto' hlimit hnorm)
    rw [ae_iff]
    simpa only [E, not_lt] using (lawZero _ hE _).2 hzero
  have hall : ∀ᵐ e ∂B.law v, ∀ n : ℕ, ‖centered a e‖ < r + ((n : ℝ)+1)⁻¹ :=
    ae_all_iff.mpr (fun n => htail _ (lt_add_of_pos_right _ (inv_pos.mpr (by positivity))))
  filter_upwards [hall] with e he
  have hl : Tendsto (fun n : ℕ => r + ((n : ℝ)+1)⁻¹) atTop (𝓝 r) := by
    have ht' := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 (0:ℝ)) at ht'
    simpa only [add_zero] using (tendsto_const_nhds (x := r)).add ht'
  have hv := ge_of_tendsto' hl (fun n => (he n).le)
  rw [centered, Complex.norm_real, Real.norm_eq_abs] at hv
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  exact ⟨by linarith, by linarith⟩

/-- On the actual unshifted row, the compressed spectrum retains every closed
table bin. The proof uses the maximal graphs of all integer powers of the
centered energy, with no assumption about the other rows. -/
theorem sharpRow_compressed_bin {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p)
    (a : ℝ) {r : ℝ} (hr : 0 ≤ r) {v : x.H.E}
    (hv : v ∈ range (M.table.P (Icc (a-r) (a+r)) * M.P false)) :
    M.fixed v = v ∧ M.compressed.P (Icc (a-r) (a+r)) v = v := by
  obtain ⟨hrow,hbin⟩ := bin_fixes M.table (M.P false) (M.rows false).1.2 measurableSet_Icc
    (M.spectral _ measurableSet_Icc false).1 hv
  refine ⟨unshifted_fixed M hrow, ?_⟩
  have hAE := law_support_of_center_iterates M.compressed a hr v
    (fun n => compressed_center_iterates M a hr n hrow hbin)
  have hc : M.compressed.bounded (ind (Icc (a-r) (a+r))) v =
      M.compressed.bounded 1 v := boundedCongr M.compressed
        (indBB (s := Icc (a-r) (a+r)) measurableSet_Icc) bbOne
        (hAE.mono fun e he => indicator_of_mem he _)
  rwa [boundedInd M.compressed measurableSet_Icc, boundedOne M.compressed v] at hc

/-- A single normalized canonical no-hard packet per sufficiently large scale
has the uniform centered wait bound at all signed physical times. -/
theorem sharpNoHard_normalized_wait_packet {c : Constants} {x : Realized c} {F : Factors x}
    {b : Radius} {p : Body.Calibration b} (M : Body.Assignment F p) :
    ∀ᶠ i : ℕ in atTop, let a : ℝ := (i:ℝ)^4
      let n : ℕ := i^8+i^8
      ∃ v : x.H.E, ‖v‖ = 1 ∧
        v ∈ range (M.table.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) * M.P false) ∧
        (∀ j, j ≠ n+3 → x.F.wave j v =ᵐ[volume] 0) ∧
        M.fixed v = v ∧ M.compressed.P (Icc (a-a^(-2 : ℝ)) (a+a^(-2 : ℝ))) v = v ∧
        ∀ t : ℝ, ‖x.wait t (x.J v) - wave (-t / c.hbar) (c.mass * a) • x.J v‖ ≤
          (2 + 2 * c.mass * |t/c.hbar|) * a^(-2 : ℝ) := by
  have hscale : Tendsto (fun i : ℕ => (i:ℝ)^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [sharpNoHard_normalized_table_packet M, hscale.eventually (sharpRow_wait_error M)] with i hi hwait
  dsimp only at hi ⊢
  obtain ⟨v,hn,hbin,hsector⟩ := hi
  obtain ⟨hf,hc⟩ := sharpRow_compressed_bin M ((i:ℝ)^4) (by positivity) hbin
  refine ⟨v,hn,hbin,hsector,hf,hc,fun t => ?_⟩
  simpa only [hn, mul_one] using hwait v hf hc t

end QG.Scalar.Fields
