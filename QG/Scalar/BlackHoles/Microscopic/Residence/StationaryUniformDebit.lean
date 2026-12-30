import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit

/-! Uniform lower-debit tails before the first terminal visit on both
original stationary lists. The main band uses the supplied optical
cutoffs and the sparse band uses the rounded temperature bins. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical ENNReal Topology

namespace QG.Scalar.Microscopic

open private debitRate_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit

/-- A uniform squared mass debit with exponential failure on each
literal main or sparse contact at large incoming grid scale. The
positive constant depends only on the fixed design bounds. -/
theorem stationarySmallDebit_uniform_largeMass
    (ρ a x₀ H K w : ℝ) (hρ : 0 < ρ) (ha : 0 < a) (hx₀ : 0 < x₀)
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hw : 0 < w) :
    ∃ C₀ : ℝ, ∀ Cmax : ℝ, 0 < Cmax → ∃ M₀ c : ℝ, 0 < c ∧
      ∀ {s : IdleLaw.Setting}, M₀ ≤ s.2.1 → ∀ (d : Mesh s),
        ρ ≤ d.rate → a ≤ d.low → x₀ ≤ d.x₀ → d.high ≤ H → (d.list.card : ℝ) ≤ K →
        w ≤ d.high - d.low → C₀ ≤ d.C → d.C ≤ Cmax →
        ∀ {F : Barrier} (g : Gates F d) (m : ℕ), main d m ∨ lowRange d m →
          (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < c * length₂ s
            then ENNReal.ofReal (transition g m α) else 0) ≤ ENNReal.ofReal (Real.exp (-c * length₂ s)) := by
  obtain ⟨C₀, hTrace⟩ := stationaryTrace_uniform_largeMass ρ a x₀ H K hρ ha hx₀ hH hK
  refine ⟨C₀, fun Cmax hCmax => ?_⟩
  obtain ⟨Mtrace, hTrace⟩ := hTrace Cmax
  let η := min w (1 / 10)
  let β := η / (4 * Real.pi)
  let δ := min (x₀ * a) (1 / 20)
  let U := max (2 * H) (1 / 4)
  let b := stationaryDebitRate δ U
  let c := min (β * b) (min (ρ / 4) Cmax⁻¹)
  have hη : 0 < η := lt_min hw (by norm_num)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hδ : 0 < δ := lt_min (mul_pos hx₀ ha) (by norm_num)
  have hU : 0 < U := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (le_max_right _ _)
  have hb : 0 < b := debitRate_pos hδ hU
  have hc : 0 < c := lt_min (mul_pos hβ hb) (lt_min (by positivity) (by positivity))
  let B := max (1 + 10 * Real.pi + 4 * Real.pi / η) (2 * Real.log 5 / c)
  have hscales := (tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop 1) (Cmax / x₀ + 1)).and
    (eventually_ge_atTop B)
  obtain ⟨Mgeom, hGeom⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.eventually hscales).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max Mtrace Mgeom, c / 4, by positivity,
    fun {s} hM d hrate hlo hxlo hhi hcard hwidth hC₀ hCd {F} g m hr => ?_⟩
  obtain ⟨⟨hscale, hB⟩, hR₁⟩ := hGeom s.2.1 ((le_max_right _ _).trans hM)
  let L := length₂ s
  let R := s.2.1
  let x := Real.log R
  let E := IdleLaw.mass s m
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hlog : 1 + 10 * Real.pi + 4 * Real.pi / η ≤ x := (le_max_left _ _).trans hB
  have hx : 1 ≤ x := by
    linarith only [hlog, show 0 ≤ 10 * Real.pi by positivity, show 0 ≤ 4 * Real.pi / η by positivity]
  have hx₁ : 0 < x := zero_lt_one.trans_le hx
  have hxL : x ≤ L := by
    change x ≤ x ^ 2
    nlinarith only [mul_nonneg hx₁.le (sub_nonneg.mpr hx)]
  have hLp : 0 < L := hx₁.trans_le hxL
  have hL : 10 * Real.pi ≤ L := by
    apply le_trans _ hxL
    linarith only [hlog, show 0 ≤ 4 * Real.pi / η by positivity]
  have hstep : 2 * (2 * Real.pi / L) ≤ η := by
    have h₁ : 4 * Real.pi / η ≤ L := by
      apply le_trans _ hxL
      linarith only [hlog, show 0 ≤ 10 * Real.pi by positivity]
    calc
      2 * (2 * Real.pi / L) = 4 * Real.pi / L := by ring
      _ ≤ η := (div_le_iff₀ hLp).mpr (by simpa only [mul_comm] using (div_le_iff₀ hη).mp h₁)
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hLp)
  have hRlarge : Cmax * x ≤ x₀ * R := by
    change Cmax / x₀ + 1 ≤ Real.exp x / x ^ 1 at hscale
    rw [pow_one, Real.exp_log hR, le_div_iff₀ hx₁] at hscale
    have h := mul_le_mul_of_nonneg_left hscale hx₀.le
    rw [show x₀ * ((Cmax / x₀ + 1) * x) = (Cmax + x₀) * x by field_simp] at h
    nlinarith only [h, mul_nonneg hx₀.le hx₁.le]
  have hE : d.C * Real.sqrt L ≤ E := by
    rcases hr with hm | hm
    · rw [show Real.sqrt L = x from Real.sqrt_sq hx₁.le]
      exact ((mul_le_mul_of_nonneg_right hCd hx₁.le).trans hRlarge).trans
        ((mul_le_mul_of_nonneg_right hxlo hR.le).trans hm.1)
    · exact hm.1.le
  have hC := d.allowed.2.2.2.2.2.2.1
  have hCpos : 0 < d.C := zero_lt_one.trans hC
  have hE₀ : 0 < E := (mul_pos hCpos (Real.sqrt_pos.mpr hLp)).trans_le hE
  have hm : 0 < m := by
    by_contra! hh
    have hz : m = 0 := Nat.eq_zero_of_le_zero hh
    simp [E, hz, IdleLaw.mass] at hE₀
  obtain ⟨J, hJ, hcount, hdata⟩ :=
    stationaryList_monopole_subset g.slots hR hLp hw hhi hwidth hstep hr
  have hfreq := stationaryList_scaledFrequency_ge g.slots hR hL hlo hx₀ hxlo (m := m)
  have hbands (i : Bin) (hi : i ∈ J) : i.1 = monopole ∧ E * IdleLaw.mass s i.2 ∈ Icc δ U :=
    ⟨(hdata i hi).1, hfreq i (hJ hi), (hdata i hi).2⟩
  have htrace := hTrace ((le_max_left _ _).trans hM) d hrate hlo hxlo hhi hcard hC₀ hCd g m hr
  have hmoment := stationaryDebitMoment_le_of_monopoles g hs hm hδ hU
    (Real.exp_nonneg _) htrace J hJ hbands
  have hmain : Real.exp (-(J.card : ℝ) * b) ≤ Real.exp (-c * L) := by
    have h₁ := mul_le_mul_of_nonneg_right (show c ≤ β * b from min_le_left _ _) hLp.le
    have h₂ := mul_le_mul_of_nonneg_right hcount hb.le
    apply Real.exp_le_exp.mpr
    nlinarith only [h₁, h₂]
  have hgauss : Real.exp (-(d.rate * E ^ 2 / 4)) ≤ Real.exp (-c * L) := by
    have hroot : Real.sqrt L ≤ E :=
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC.le).trans hE
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt hLp.le] at hsq
    have h₁ := mul_le_mul hrate hsq hLp.le (hρ.le.trans hrate)
    have h₂ := mul_le_mul_of_nonneg_right
      ((min_le_right (β * b) _).trans (min_le_left (ρ / 4) Cmax⁻¹) : c ≤ ρ / 4) hLp.le
    apply Real.exp_le_exp.mpr
    linarith only [h₁, h₂]
  have herr : Real.exp (-L / d.C) ≤ Real.exp (-c * L) := by
    have h₁ : c ≤ Cmax⁻¹ := (min_le_right (β * b) _).trans (min_le_right (ρ / 4) Cmax⁻¹)
    have h₂ := mul_le_mul_of_nonneg_right (h₁.trans (inv_anti₀ hCpos hCd)) hLp.le
    apply Real.exp_le_exp.mpr
    rw [div_eq_mul_inv]
    nlinarith only [h₂]
  have hprice : stationaryDebitMoment g m ≤ ENNReal.ofReal (5 * Real.exp (-c * L)) :=
    hmoment.trans (ENNReal.ofReal_le_ofReal (by linarith only [hmain, hgauss, herr]))
  have hlog₅ : 2 * Real.log 5 / c ≤ L := ((le_max_right _ _).trans hB).trans hxL
  refine (stationarySmallDebit_le g hs.le m ((c / 4) * L)).trans ?_
  calc
    _ ≤ ENNReal.ofReal (Real.exp ((c / 4) * L)) *
        ENNReal.ofReal (5 * Real.exp (-c * L)) := mul_le_mul_right hprice _
    _ = ENNReal.ofReal (Real.exp (Real.log 5 + (c / 4) * L + (-c * L))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 5)]
      congr 1
      ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith only [(div_le_iff₀ hc).mp hlog₅]

end QG.Scalar.Microscopic
