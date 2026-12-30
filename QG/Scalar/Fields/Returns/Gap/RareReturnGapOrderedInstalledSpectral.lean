import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedReturn
import QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs

/-! Exact shifted-energy graph realized on laboratory wave
coordinates. Inverse dilation changes its wave symbol without any
extra power of the dilation factor. -/

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private scaling_inverse_power_iff from QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
open private incidentMeasure from QG.Scalar.Fields.Returns.Gap.RareReturnGapSpectator
open private spectator unitIncident_preserving from QG.Scalar.Fields.Returns.Gap.RareReturnGapScalarDescendant

variable {H : Hilbert}

/-- The shifted energy with laboratory symbol (L\hbar\sum |k_i|)
is exactly the comoving free energy after inverse dilation. -/
theorem rareReturn_ordered_scaledGraph (S : Sectors H) (c : Constants) {L : ℝ}
    (hL : 0 < L) (p : ℝ) (v w : H.E) :
    Graph ((S.fock (L*c.hbar)).energy.power p) v w ↔
      Graph ((S.fock c.hbar).energy.power p) ((S.scaling L).symm v) ((S.scaling L).symm w) := by
  rw [scaling_inverse_power_iff c S hL p v w]
  change Graph ((S.fock (L*c.hbar)).energy.mult (powerSymbol p)) v w ↔ _
  have hm : Measurable (fun a : Four => powerSymbol p (L*a.1)) :=
    (powerMeas p).comp (by fun_prop)
  rw [S.energy_graph (powerMeas p) v w, S.charge_graph hm v w]
  simp only [freeTotal_time, Finset.mul_sum, mul_assoc]

/-- Transport the weighted graph bound with the same norm on the output. -/
theorem rareReturn_ordered_scaledPrice (S : Sectors H) (c : Constants) {L p K : ℝ}
    (hL : 0 < L) {v : H.E} (hv : (S.fock (L*c.hbar)).energy.graphBound p v K) :
    (S.fock c.hbar).energy.graphBound p ((S.scaling L).symm v) K := by
  obtain ⟨w, hw, hn⟩ := hv
  exact ⟨(S.scaling L).symm w, (rareReturn_ordered_scaledGraph S c hL p v w).mp hw,
    ((S.scaling L).symm.norm_map w).le.trans hn⟩

/-- Realizing the weighted wave on the completed carrier gives the
maximal shifted-energy graph on the original occupation vector. -/
theorem rareReturn_ordered_waveGraph (S : Sectors H) (c : Constants) {L p : ℝ}
    {n : ℕ} {F : Sector n} {v w : H.E}
    (hv : S.wave n v =ᵐ[volume] F)
    (hw : S.wave n w =ᵐ[volume] fun k s =>
      (((1 + L*c.hbar*(∑ j, ‖k j‖)) ^ p : ℝ) : ℂ) * F k s)
    (hv₀ : ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0)
    (hw₀ : ∀ m, m ≠ n → S.wave m w =ᵐ[volume] 0) :
    Graph ((S.fock (L*c.hbar)).energy.power p) v w := by
  apply (S.energy_graph (powerMeas p) v w).mpr
  intro m
  by_cases h : m = n
  · subst m
    filter_upwards [hv, hw] with k hk hk'
    rw [hk, hk']
    have htime : (freeTotal (L*c.hbar) k).1 = L*c.hbar*(∑ j, ‖k j‖) := by
      rw [freeTotal_time, Finset.mul_sum]
    ext s
    change _ = powerSymbol p (freeTotal (L*c.hbar) k).1 * F k s
    simp only [powerSymbol, htime]
  · filter_upwards [hv₀ m h, hw₀ m h] with k hk hk'
    simp only [hk, hk', Pi.zero_apply, smul_zero]

/-- A bound on the total frequency of each nonzero occupation wave
controls every nonnegative shifted graph order without interpolation. -/
theorem rareReturn_ordered_sectorEnergy_price (S : Sectors H)
    {h B p : ℝ} (hh : 0 ≤ h) (hB : 0 ≤ B) (hp : 0 ≤ p) {v : H.E}
    (hSupport : ∀ n, ∀ᵐ k ∂volume, S.wave n v k ≠ 0 → (freeTotal h k).1 ≤ B) :
    (S.fock h).energy.graphBound p v ((1+B)^p * ‖v‖) := by
  let E := (S.fock h).energy
  let f (e : ℝ) := powerSymbol p (min B (max 0 e))
  have hf : Measurable f := (powerMeas p).comp (measurable_const.min (measurable_const.max measurable_id))
  let C : ℝ := (1+B)^p
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hF (e : ℝ) : ‖f e‖ ≤ C := by
    have hz : 0 ≤ min B (max 0 e) := le_min hB (le_max_left _ _)
    change ‖(((1 + min B (max 0 e)) ^ p : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (add_le_add_right (min_le_left _ _) 1) hp
  have hF' : IsBoundedBorel f := ⟨hf,C,hF⟩
  let w := E.bounded f v
  have hw : Graph (E.mult f) v w := graphBounded E hF' v
  refine ⟨w, (S.energy_graph (powerMeas p) v w).mpr ?_,
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (boundedNorm E hF' hC hF) (norm_nonneg _))⟩
  intro n
  filter_upwards [(S.energy_graph hf v w).mp hw n, hSupport n] with k hk hs
  rw [hk]
  by_cases hv : S.wave n v k = 0
  · rw [hv, smul_zero, smul_zero]
  have he : 0 ≤ (freeTotal h k).1 := by
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun _ _ => by positivity
  simp only [f, max_eq_right he, min_eq_right (hs hv)]

private theorem ordered_unitShell_preserving :
    MeasurePreserving (fun k : Shell 1 => (k 0, ())) volume (incidentMeasure spectator) :=
  unitIncident_preserving.comp (volume_preserving_funUnique (Fin 1) Space3)

/-- Conversion of the exact scalar return wave into the maximal energy
graph. The spin and particle normalizations remain those of the
completed symmetric carrier. -/
theorem rareReturn_ordered_scalarWave_price (S : Sectors H) (c : Constants)
    {L R p : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hp : 0 ≤ p)
    (g : Lp ℂ 2 (incidentMeasure spectator)) {v : H.E}
    (hv : S.wave 1 v =ᵐ[volume] fun k s =>
      if s = (fun _ => sc) then g (k 0, ()) else 0)
    (hv₀ : ∀ m, m ≠ 1 → S.wave m v =ᵐ[volume] 0)
    (hg : ∀ᵐ x ∂incidentMeasure spectator, g x ≠ 0 → ‖x.1‖ ≤ R/L) :
    (S.fock (L*c.hbar)).energy.graphBound p v ((1+c.hbar*R)^p * ‖g‖) := by
  classical
  let u : Lp ℂ 2 (volume : Measure (Shell 1)) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ ordered_unitShell_preserving g
  have hu : u =ᵐ[volume] fun k : Shell 1 => g (k 0, ()) :=
    Lp.coeFn_compMeasurePreserving g ordered_unitShell_preserving
  have hcoord (s : Spins 1) :
      spinCoord S 1 s v = if s = (fun _ => sc) then u else 0 := by
    apply Lp.ext
    by_cases hs : s = fun _ => sc
    · rw [ite_eq_left hs]
      filter_upwards [hv, hu, spinCoord_ae S v s] with k hk hku hs'
      simp only [hs', hk, ite_eq_left hs, hku]
    · rw [ite_eq_right hs]
      filter_upwards [hv, Lp.coeFn_zero ℂ 2 (volume : Measure (Shell 1)), spinCoord_ae S v s]
        with k hk hz hs'
      simp only [hs', hk, ite_eq_right hs, hz, Pi.zero_apply]
  have hNorm : ‖v‖ = ‖g‖ := by
    have hi := sector_only_pairing S hv₀ v
    rw [sector_pairing] at hi
    have h := congrArg Complex.re hi
    have hOne (s : Spins 1) : (⟪spinCoord S 1 s v, spinCoord S 1 s v⟫_ℂ).re =
        if s = (fun _ => sc) then ‖u‖^2 else 0 := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re]
      by_cases hs : s = fun _ => sc <;> simp [hcoord, hs]
    have hNorm₂ : ‖v‖^2 = ‖u‖^2 := by
      rw [Complex.re_sum] at h
      simp_rw [hOne] at h
      simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hNorm₂).trans
      (LinearIsometry.norm_map _ _)
  rw [← hNorm]
  apply rareReturn_ordered_sectorEnergy_price S (mul_nonneg hL.le c.quantum.le)
    (mul_nonneg c.quantum.le hR) hp
  intro n
  by_cases hn : n = 1
  · subst n
    filter_upwards [hv, ordered_unitShell_preserving.quasiMeasurePreserving.ae hg] with k hk hkR hkv
    have hnz : g (k 0, ()) ≠ 0 := fun h => hkv (by ext s; simp [hk, h])
    change g (k 0, ()) ≠ 0 → ‖k 0‖ ≤ R/L at hkR
    have h := (le_div_iff₀ hL).mp (hkR hnz)
    simp only [freeTotal_time, Fin.sum_univ_one]
    nlinarith only [mul_le_mul_of_nonneg_right h c.quantum.le]
  · exact (hv₀ n hn).mono fun k hk h => (h hk).elim

end QG.Scalar.Fields
