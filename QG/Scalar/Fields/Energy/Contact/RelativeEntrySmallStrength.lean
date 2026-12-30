import QG.Scalar.Fields.Energy.Contact.RelativeEntrySmallCoherent
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

/-! Signed relative entrance comparison in the physical spectral frame. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Geometry

/-- Above any nonnegative energy floor, a higher shifted-energy graph
    supplies the exact inverse power of the floor in the lower graph. -/
theorem relativeEntry_incident_tail {H : Hilbert} (A : Spectrum H)
    {R p m : ℝ} (hR : 0 ≤ R) (hm : m ≤ p) {v z : H.E}
    (hz : Graph (A.power p) v z) :
    A.graphBound m (A.P (Ioi R) v) ((1 + R) ^ (m-p) * ‖z‖) := by
  have hSupport : ∀ᵐ e ∂A.law (A.P (Ioi R) v), e ∈ Ioi R := by
    rw [projLaw A measurableSet_Ioi]
    exact ae_restrict_mem measurableSet_Ioi
  have hContract : ‖A.P (Ioi R) z‖ ≤ ‖z‖ := by
    rw [← boundedInd A measurableSet_Ioi, ← one_mul ‖z‖]
    exact (A.bounded (ind (Ioi R))).le_of_opNorm_le
      (boundedNorm A (indBB measurableSet_Ioi) zero_le_one
        (fun e => by by_cases he : e ∈ Ioi R <;> simp [ind, he])) z
  have hp := projectionGraph (measurableSet_Ioi (a := R)) (powerMeas p) hz
  obtain ⟨y, hy, hyn⟩ := graphOfDomination (powerMeas m) (powerMeas p) hp
    (Real.rpow_nonneg (by positivity : 0 ≤ 1+R) (m-p)) (by
      filter_upwards [hSupport] with e he
      have he' : R ≤ e := (mem_Ioi.mp he).le
      have hBase : 0 < 1 + e := by linarith
      simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hBase.le _)]
      calc
        _ = (1 + e) ^ (m-p) * (1 + e) ^ p := by rw [← Real.rpow_add hBase, sub_add_cancel]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity)
          (by linarith) (sub_nonpos.mpr hm)) (Real.rpow_nonneg hBase.le _))
  exact ⟨y, hy, hyn.trans (mul_le_mul_of_nonneg_left
    hContract (by positivity))⟩

private theorem relativeEntry_root_ratio {H : Hilbert} {q q₀ : H.E}
    {s E τ : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ) (hτ' : τ < 1)
    (hQ : ‖q₀‖ = s) (hd : ‖q - q₀‖ ≤ τ * s)
    (hClassical : |E - s^2| ≤ τ * s^2) :
    0 < E ∧ |‖q‖ ^ 2 / E - 1| ≤ (τ * (3 + τ)) / (1 - τ) := by
  have hLower : (1-τ)*s^2 ≤ E := by
    have h := (abs_le.mp hClassical).1
    linarith
  have hE : 0 < E := (mul_pos (sub_pos.mpr hτ') (sq_pos_of_pos hs)).trans_le hLower
  have hDiff : |‖q‖ - s| ≤ τ*s := by
    rw [← hQ]
    exact (abs_norm_sub_norm_le q q₀).trans (by rwa [hQ])
  have hUpper : ‖q‖ + s ≤ (2+τ)*s := by
    have h := (abs_le.mp hDiff).2
    linarith
  have hErr : |‖q‖^2 - s^2| ≤ τ * (2+τ) * s^2 := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) hs.le)]
    calc
      _ ≤ ((2+τ)*s)*(τ*s) := mul_le_mul hUpper hDiff (by positivity) (by positivity)
      _ = _ := by ring
  have hTotal : |‖q‖^2 - E| ≤ τ * (3+τ)*s^2 := by
    calc
      _ ≤ |‖q‖^2 - s^2| + |E - s^2| := by
        rw [abs_sub_comm E (s^2)]
        exact abs_sub_le (‖q‖^2) (s^2) E
      _ ≤ τ * (2+τ)*s^2 + τ*s^2 := add_le_add hErr hClassical
      _ = _ := by ring
  refine ⟨hE, ?_⟩
  rw [show ‖q‖^2/E-1 = (‖q‖^2-E)/E by field_simp [hE.ne'],
    abs_div, abs_of_pos hE, div_le_iff₀ hE]
  have hm := mul_le_mul_of_nonneg_left hLower
    (div_nonneg (by positivity : 0 ≤ τ*(3+τ)) (sub_nonneg.mpr hτ'.le))
  have he : (τ*(3+τ)/(1-τ))*((1-τ)*s^2) = τ*(3+τ)*s^2 := by
    field_simp [sub_ne_zero.mpr hτ'.ne.symm]
  exact hTotal.trans (he ▸ hm)

/-- A root defect bounded by τ times the absolute rescaled strength
    yields the relative physical estimate without any minimum strength. -/
theorem relativeEntry_small_of_comoving_defect {c : Constants} {x : Realized c}
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (w : Field x)
    {a : Label} (ha : freeEnergy a = 1) {L b τ : ℝ} (hL : 0 < L) (hb : b ≠ 0)
    (hτ : 0 ≤ τ) (hτ' : τ < 1)
    (hClassical : |x.Q.cutoff.chart.energy (b • a) - b^2| ≤ τ*b^2)
    {q₀ d : x.H.E}
    (hq₀ : Graph x.F.energy.root
      (S.displacement ((L*b) • amplitude c.hbar a) S.vac) q₀)
    (hd : Graph x.F.energy.root
      ((x.F.scaling L).symm (x.energyMap (w.W
        (L • dilate L (amplitude c.hbar (b • a))) x.o)) -
        S.displacement ((L*b) • amplitude c.hbar a) S.vac) d)
    (hn : ‖d‖ ≤ τ * |L*b|) :
    let v := w.W (L • dilate L (amplitude c.hbar (b • a))) x.o
    v ∈ x.D.energy.root.domain ∧ ∀ ε > (τ * (3 + τ))/(1-τ),
      |rawMean x.D.energy v / (L*x.Q.cutoff.chart.energy (b • a)) - 1| < ε := by
  let v := w.W (L • dilate L (amplitude c.hbar (b • a))) x.o
  let u := (x.F.scaling L).symm (x.energyMap v)
  have hAdd := graphMem.mpr (x.F.energy.root.graph.add_mem (graphMem.mp hd) (graphMem.mp hq₀))
  have hq : Graph x.F.energy.root u (d+q₀) := by simpa only [sub_add_cancel] using hAdd
  obtain ⟨q', hq', hq'Norm⟩ := relativeEntry_ordinary_root c S a (L*b)
  have hQ : ‖q₀‖ = |L*b| := by
    rw [hF] at hq₀
    rw [graphUnique hq₀ hq']
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    simpa only [ha, mul_one, sq_abs] using hq'Norm
  have hs := abs_pos.mpr (mul_ne_zero hL.ne' hb)
  have hC : |L^2 * x.Q.cutoff.chart.energy (b • a) - |L*b|^2| ≤ τ * |L*b|^2 := by
    rw [sq_abs, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg L)]
    exact (mul_le_mul_of_nonneg_left hClassical (sq_nonneg L)).trans_eq (by ring)
  have h := relativeEntry_root_ratio hs hτ hτ' hQ
    (by rwa [add_sub_cancel_right]) hC
  have hE : 0 < x.Q.cutoff.chart.energy (b • a) :=
    pos_of_mul_pos_right h.1 (sq_nonneg L)
  have hRead (ε : ℝ) (hε : (τ*(3+τ))/(1-τ) < ε) :=
    entry_relative_of_comoving_root S hF hL hE hq (h.2.trans_lt hε)
  exact ⟨(hRead _ (lt_add_one _)).1, fun ε hε => (hRead ε hε).2⟩

end QG.Scalar.Fields
