import QG.Scalar.Geometry.Dirichlet.FieldInput
import QG.Scalar.Geometry.Dirichlet.FirstVariationParts
import QG.Scalar.Geometry.Dirichlet.PerturbContinuity

/-! Integrability of all terms of the canonical action in the strong chart. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048

private def flatValues : ValueCoordinates := ((fun i j => kr i j), 0, 0)

private theorem fieldValues_continuous (c : Constants) (z : FieldInput) :
    Continuous (fun x => (fieldValues c z x).coords) := by
  have h (u : ScalarCompletion 2) : Continuous (fun x => scalarValue x u) :=
    (scalarDerivativeBCF [] (by simp) u).continuous
  exact (continuous_pi fun i => continuous_pi fun j =>
    continuous_const.add (h (metricInput c i j z))).prodMk
      ((h (lapseInput z)).prodMk (continuous_pi fun i => h (shiftInput i z)))

private theorem fieldValues_close (c : Constants) :
    ∃ C > (0 : ℝ), ∀ (y : Amp) (p : Auxiliary 2), X 2 y → ∀ x,
      ‖(fieldValues c (coordinates 2 y, p) x).coords - flatValues‖ ≤ C * (xNorm 2 y + ‖p‖) := by
  let M := ∑ i : Axis, ∑ j : Axis, ‖metricInput c i j‖
  let N := ‖lapseInput‖
  let V := ∑ i : Axis, ‖shiftInput i‖
  let K := 1 + M + N + V
  let A := 1 + ‖scalarDerivativeBCF [] (by simp)‖
  have hM : 0 ≤ M :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (metricInput c i j)
  have hN : 0 ≤ N := norm_nonneg lapseInput
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => norm_nonneg (shiftInput i)
  have hK : 0 < K := by dsimp only [K]; linarith
  have hA : 0 < A := by dsimp only [A]; positivity
  let C := A * K
  have hC : 0 < C := mul_pos hA hK
  refine ⟨C, hC, fun y p hy x => ?_⟩
  let z : FieldInput := (coordinates 2 y, p)
  let S := xNorm 2 y + ‖p‖
  have hx : 0 ≤ xNorm 2 y := Real.sqrt_nonneg _
  have hS : 0 ≤ S := add_nonneg hx (norm_nonneg _)
  have hz : ‖z‖ ≤ S := max_le
    ((coordinates_norm_le_xNorm hy).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left hx)
  have hread {L : FieldInput →L[ℝ] ScalarCompletion 2} (hL : ‖L‖ ≤ K) :
      ‖scalarValue x (L z)‖ ≤ C * S := by
    let Q := scalarDerivativeBCF [] (by simp)
    calc
      _ ≤ ‖Q (L z)‖ := (Q (L z)).norm_coe_le_norm x
      _ ≤ A * ‖L z‖ := Q.le_of_opNorm_le (le_add_of_nonneg_left zero_le_one) _
      _ ≤ A * (K * S) := mul_le_mul_of_nonneg_left (L.le_of_opNorm_le_of_le hL hz) hA.le
      _ = _ := (mul_assoc _ _ _).symm
  have hmetric (i j : Axis) : ‖metricInput c i j‖ ≤ K := by
    apply le_trans _ (show M ≤ K from by dsimp only [K]; linarith)
    exact (Finset.single_le_sum (fun k _ => norm_nonneg (metricInput c i k)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg (metricInput c k l))
        (Finset.mem_univ i))
  have hlapse : ‖lapseInput‖ ≤ K := show N ≤ K from by dsimp only [K]; linarith
  have hshift (i : Axis) : ‖shiftInput i‖ ≤ K := by
    apply le_trans _ (show V ≤ K from by dsimp only [K]; linarith)
    exact Finset.single_le_sum (fun j _ => norm_nonneg (shiftInput j)) (Finset.mem_univ i)
  have he : (fieldValues c z x).coords - flatValues =
      ((fun i j => scalarValue x (metricInput c i j z)),
        scalarValue x (lapseInput z), fun i => scalarValue x (shiftInput i z)) := by
    refine Prod.ext (funext fun i => funext fun j => ?_) (Prod.ext ?_ (funext fun i => ?_))
    · change kr i j + scalarValue x (metricInput c i j z) - kr i j = _
      ring
    · change scalarValue x (lapseInput z) - 0 = _
      rw [sub_zero]
    · change scalarValue x (shiftInput i z) - 0 = _
      rw [sub_zero]
  change ‖(fieldValues c z x).coords - flatValues‖ ≤ C * S
  rw [he, Prod.norm_def, Prod.norm_def]
  have hb : 0 ≤ C * S := mul_nonneg hC.le hS
  exact max_le ((pi_norm_le_iff_of_nonneg hb).2 fun i =>
    (pi_norm_le_iff_of_nonneg hb).2 fun j => hread (hmetric i j))
    (max_le (hread hlapse) ((pi_norm_le_iff_of_nonneg hb).2 fun i => hread (hshift i)))

private theorem rateEntry_continuousAt (c : Constants) (i j : RateIndex) {Z : ValueCoordinates}
    (hZ : 0 < (DensityValues.ofCoords Z).metric.det) :
    ContinuousAt (fun z : ValueCoordinates => rateEntry c (DensityValues.ofCoords z) i j) Z := by
  have hH : DensityValuesSmoothAt DensityValues.ofCoords 0 Z := by
    constructor
    · intro k l
      have h : Continuous (fun z : ValueCoordinates => z.1 k l) :=
        (continuous_apply l).comp ((continuous_apply k).comp continuous_fst)
      exact (contDiff_zero.mpr h).contDiffAt
    · exact (contDiff_zero.mpr continuous_snd.fst).contDiffAt
    · intro k
      exact (contDiff_zero.mpr ((continuous_apply k).comp continuous_snd.snd)).contDiffAt
  have hD (k : RateIndex) : DensityRatesSmoothAt (fun _ : ValueCoordinates => rateBasis k) 0 Z := by
    constructor <;> intros <;> exact contDiffAt_const
  exact (densityRatePair_smooth c hH (hD i) (hD j) hZ).continuousAt

private theorem rateEntry_near_flat (c : Constants) :
    ∃ δ > (0 : ℝ), ∃ K : ℝ, ∀ Z : ValueCoordinates, ‖Z - flatValues‖ < δ →
      0 < (DensityValues.ofCoords Z).metric.det ∧
        ∀ i j, ‖rateEntry c (DensityValues.ofCoords Z) i j‖ ≤ K := by
  have hflat : (DensityValues.ofCoords flatValues).metric = 1 := by
    ext i j
    simp [DensityValues.ofCoords, flatValues, Matrix.one_apply, kr]
  have hdet : 0 < (DensityValues.ofCoords flatValues).metric.det := by simp [hflat]
  have hp : ∀ᶠ Z in 𝓝 flatValues, 0 < (DensityValues.ofCoords Z).metric.det :=
    (isOpen_lt continuous_const valueCoord_det_continuous).mem_nhds hdet
  let L (Z : ValueCoordinates) (i j : RateIndex) := rateEntry c (DensityValues.ofCoords Z) i j
  have hc : ContinuousAt L flatValues := continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => rateEntry_continuousAt c i j hdet
  have hb : ∀ᶠ Z in 𝓝 flatValues, ‖L Z‖ < ‖L flatValues‖ + 1 :=
    hc.norm.tendsto.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp (hp.and hb)
  refine ⟨δ, hδ, ‖L flatValues‖ + 1, fun Z hZ => ?_⟩
  obtain ⟨hpos, hnorm⟩ := h (by simpa only [Metric.mem_ball, dist_eq_norm] using hZ)
  exact ⟨hpos, fun i j => ((norm_le_pi_norm (L Z i) j).trans (norm_le_pi_norm (L Z) i)).trans hnorm.le⟩

/-- All pointwise metric, lapse and shift values remain in one compact
positive-determinant coefficient set on a sufficiently small strong ball. -/
theorem compact_baseDensityValues (c : Constants) :
    ∃ r > (0 : ℝ), ∃ K : Set ValueCoordinates, IsCompact K ∧
      (∀ z ∈ K, 0 < (DensityValues.ofCoords z).metric.det) ∧
      ∀ (y : Amp) (p : Auxiliary 2), SmoothEnergy y → xNorm 2 y + ‖p‖ < r →
        ∀ x, (baseDensityValues c y (realizeAux p) x).coords ∈ K := by
  obtain ⟨C, hC, hclose⟩ := fieldValues_close c
  obtain ⟨δ, hδ, _, hcoeff⟩ := rateEntry_near_flat c
  refine ⟨(δ / 2) / C, div_pos (half_pos hδ) hC,
    Metric.closedBall flatValues (δ / 2), isCompact_closedBall _ _, ?_, ?_⟩
  · intro z hz
    exact (hcoeff z ((show ‖z - flatValues‖ ≤ δ / 2 from by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hz).trans_lt (half_lt_self hδ))).1
  · intro y p hy hp x
    rw [Metric.mem_closedBall, dist_eq_norm, ← fieldValues_eq_baseDensityValues c hy p]
    exact (hclose y p (hy 2) x).trans (by
      rw [mul_comm]
      exact ((lt_div_iff₀ hC).mp hp).le)

private theorem integrable_bounded_coefficient {f g b : Function3} {K : ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hb : Continuous b)
    (hK : ∀ x, ‖b x‖ ≤ K) : Integrable (fun x => b x * f x * g x) := by
  simpa only [mul_assoc, Pi.mul_apply] using (hf.integrable_mul hg).bdd_mul
    hb.aestronglyMeasurable (Eventually.of_forall hK)

private theorem ratePair_integrable (c : Constants) {H : Space3 → DensityValues}
    {D E : Space3 → DensityRates} {K : ℝ} (hH : Continuous (fun x => (H x).coords))
    (hpos : ∀ x, 0 < (H x).metric.det) (hK : ∀ x i j, ‖rateEntry c (H x) i j‖ ≤ K)
    (hD : ∀ i, MemLp (fun x => (D x).entry i) 2 volume)
    (hE : ∀ i, MemLp (fun x => (E x).entry i) 2 volume) :
    Integrable (fun x => densityRatePair c (H x) (D x) (E x)) := by
  simp_rw [densityRatePair_expand]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  have hc : Continuous (fun x => rateEntry c (H x) i j) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    change ContinuousAt ((fun z : ValueCoordinates => rateEntry c (DensityValues.ofCoords z) i j) ∘
      fun x => (H x).coords) x
    exact ContinuousAt.comp (f := fun x : Space3 => (H x).coords) (x := x)
      (rateEntry_continuousAt c i j (Z := (H x).coords) (hpos x)) hH.continuousAt
  exact integrable_bounded_coefficient (hD i) (hE j) hc (fun x => hK x i j)

private theorem noShift_close (H : DensityValues) (n : ℝ) (hn : ‖n‖ ≤ ‖H.lapseCorrection‖) :
    ‖(noShiftValues H n).coords - flatValues‖ ≤ ‖H.coords - flatValues‖ := by
  simp only [noShiftValues, DensityValues.coords, flatValues, Prod.norm_def, Prod.fst_sub,
    Prod.snd_sub, sub_zero, norm_zero]
  exact max_le_max le_rfl (max_le_max hn (norm_nonneg _))

private theorem noShiftRates_memLp {D : Space3 → DensityRates} {n : Space3 → Axis → ℝ}
    (hD : ∀ i, MemLp (fun x => (D x).entry i) 2 volume)
    (hn : ∀ i, MemLp (fun x => n x i) 2 volume) (i : RateIndex) :
    MemLp (fun x => (noShiftRates (D x) (n x)).entry i) 2 volume := by
  rcases i with ⟨k, i, j⟩ | ⟨i, j⟩ | ⟨⟩ | i | i | ⟨i, j⟩
  · exact hD (.inl (k, i, j))
  · exact hD (.inr (.inl (i, j)))
  · exact hD (.inr (.inr (.inl ())))
  · exact hD (.inr (.inr (.inr (.inl i))))
  · exact hn i
  · exact MemLp.zero

private theorem shiftPart_integrable {H : Space3 → DensityValues} {D : Space3 → DensityRates}
    {K : ℝ} (hH : Continuous (fun x => (H x).coords)) (hK : ∀ x, ‖(H x).coords‖ ≤ K)
    (hD : ∀ j, MemLp (fun x => (D x).entry j) 2 volume) (i : Axis) :
    Integrable (fun x => canonicalShiftPart (H x) (D x) i) := by
  have hV : Continuous (fun x => (H x).shift i) := (continuous_apply i).comp hH.snd.snd
  have hVb (x : Space3) : ‖(H x).shift i‖ ≤ K := by
    exact ((norm_le_pi_norm (H x).shift i).trans
      ((norm_snd_le (H x).coords.2).trans (norm_snd_le (H x).coords))).trans (hK x)
  have hm (j : Axis) : Continuous (fun x => (H x).metric i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hH.fst)
  have hmb (x : Space3) (j : Axis) : ‖(H x).metric i j‖ ≤ K :=
    ((norm_le_pi_norm ((H x).metric i) j).trans
      ((norm_le_pi_norm ((H x).coords.1) i).trans (norm_fst_le (H x).coords))).trans (hK x)
  have h₁ : Integrable (fun x => (H x).shift i * ((D x).scalarMomentum * (D x).scalarGrad i)) := by
    simpa only [mul_assoc, DensityRates.entry] using integrable_bounded_coefficient
      (hD (.inr (.inr (.inl ())))) (hD (.inr (.inr (.inr (.inl i))))) hV hVb
  have h₂ (k l : Axis) :
      Integrable (fun x => (H x).shift i * ((D x).momentum k l * (D x).metricGrad i k l)) := by
    simpa only [mul_assoc, DensityRates.entry] using integrable_bounded_coefficient
      (hD (.inr (.inl (k, l)))) (hD (.inl (i, k, l))) hV hVb
  have h₃ (k j : Axis) :
      Integrable (fun x => (D x).shiftGrad k i * ((H x).metric i j * (D x).momentum j k)) := by
    have h := integrable_bounded_coefficient (hD (.inr (.inr (.inr (.inr (.inr (k, i)))))))
      (hD (.inr (.inl (j, k)))) (hm j) (fun x => hmb x j)
    exact h.congr (Eventually.of_forall fun x => by
      change (H x).metric i j * (D x).shiftGrad k i * (D x).momentum j k = _
      ring)
  simp only [canonicalShiftPart, mul_add, Finset.mul_sum]
  apply (h₁.add (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => h₂ k l)).add
  simpa only [Finset.mul_sum] using
    ((integrable_finsetSum Finset.univ fun k _ => integrable_finsetSum Finset.univ
      fun j _ => h₃ k j).const_mul 2)

set_option maxHeartbeats 900000 in
private theorem zeroSource_finite_of_noShift (c : Constants) (y : Amp) (a : Aux)
    {R : ℝ} (hH : Continuous (fun x => (baseDensityValues c y a x).coords))
    (hbound : ∀ x, ‖(baseDensityValues c y a x).coords‖ ≤ R)
    (hD : ∀ i, MemLp (fun x => (baseDensityRates c y a x).entry i) 2 volume)
    (hp : ∀ {n : Space3 → ℝ} {g : Space3 → Axis → ℝ}, Continuous n →
      (∀ x, ‖n x‖ ≤ ‖(baseDensityValues c y a x).lapseCorrection‖) →
      (∀ i, MemLp (fun x => g x i) 2 volume) →
      Integrable (fun x => densityRatePair c
        (noShiftValues (baseDensityValues c y a x) (n x))
        (noShiftRates (baseDensityRates c y a x) (g x))
        (noShiftRates (baseDensityRates c y a x) (g x)))) :
    Energy.finite c y 0 a := by
  let H := baseDensityValues c y a
  let D := baseDensityRates c y a
  have hbulk : Integrable (fun x => canonicalBulkPart c (H x) (D x)) :=
    hp continuous_const (fun _ => by simp) (fun _ => MemLp.zero)
  have hlapse : Integrable (fun x => canonicalLapsePart c (H x) (D x)) :=
    (hp hH.snd.fst (fun _ => le_rfl) (fun i => hD (.inr (.inr (.inr (.inr (.inl i))))))).sub hbulk
  have hshift (i : Axis) : Integrable (fun x => canonicalShiftPart (H x) (D x) i) :=
    shiftPart_integrable hH hbound hD i
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Integrable (Energy.bulk c (Energy.data y) (Energy.potentials a))
    rw [funext (bulk_eq_canonicalPart c y a)]
    exact hbulk
  · change Integrable (Energy.lapse c (Energy.data y) (Energy.potentials a) (Energy.multipliers a).u)
    rw [funext (lapse_eq_canonicalPart c y a)]
    exact hlapse
  · intro i
    change Integrable (Energy.shift c (Energy.data y) (Energy.potentials a) i ((Energy.multipliers a).Y i))
    rw [funext (shift_eq_canonicalPart c y a i)]
    exact hshift i
  · change Integrable (Energy.source c y 0 a)
    rw [show Energy.source c y 0 a = 0 from funext fun x => Energy.source_off c y 0 a x rfl]
    exact integrable_zero _ _ _

/-- A bounded range of physical values with a uniform positive spatial
determinant and square-integrable rates suffices for all four terms of
the canonical zero-source action, including separate lapse and shifts. -/
theorem zeroSource_finite_of_bounded_values (c : Constants) (y : Amp) (a : Aux)
    {m R : ℝ} (hm : 0 < m)
    (hH : Continuous (fun x => (baseDensityValues c y a x).coords))
    (hbound : ∀ x, ‖(baseDensityValues c y a x).coords‖ ≤ R)
    (hdet : ∀ x, m ≤ (baseDensityValues c y a x).metric.det)
    (hD : ∀ i, MemLp (fun x => (baseDensityRates c y a x).entry i) 2 volume) :
    Energy.finite c y 0 a := by
  apply zeroSource_finite_of_noShift c y a hH hbound hD
  intro n g hn hnb hg
  let H := baseDensityValues c y a
  let K := Metric.closedBall (0 : ValueCoordinates) R ∩
    {v | m ≤ (DensityValues.ofCoords v).metric.det}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const valueCoord_det_continuous)
  let L (v : ValueCoordinates) (i j : RateIndex) :=
    rateEntry c (DensityValues.ofCoords v) i j
  have hL : ContinuousOn L K := fun v hv => (continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => rateEntry_continuousAt c i j (hm.trans_le hv.2)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hL
  have hmem (x : Space3) : (noShiftValues (H x) (n x)).coords ∈ K := by
    refine ⟨?_,hdet x⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine le_trans ?_ (hbound x)
    simp only [noShiftValues, DensityValues.coords, Prod.norm_def, norm_zero]
    exact max_le_max le_rfl (max_le_max (hnb x) (norm_nonneg _))
  refine ratePair_integrable c (K := B) (hH.fst.prodMk (hn.prodMk continuous_const))
    (fun x => hm.trans_le (hdet x)) (fun x i j => ?_)
    (noShiftRates_memLp hD hg) (noShiftRates_memLp hD hg)
  exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (L _) i)).trans (hB _ (hmem x))

set_option maxHeartbeats 900000 in
/-- A small ball of actual value coordinates and square-integrable rates
suffice for finiteness of every zero-source action summand. -/
theorem zeroSource_finite_of_values_close (c : Constants) :
    ∃ δ > (0 : ℝ), ∀ (y : Amp) (a : Aux),
      Continuous (fun x => (baseDensityValues c y a x).coords) →
      (∀ x, ‖(baseDensityValues c y a x).coords - ((fun i j => kr i j), 0, 0)‖ < δ) →
      (∀ i, MemLp (fun x => (baseDensityRates c y a x).entry i) 2 volume) →
      Energy.finite c y 0 a := by
  obtain ⟨δ, hδ, K, hcoeff⟩ := rateEntry_near_flat c
  refine ⟨δ, hδ, fun y a hH hbound hD => ?_⟩
  have hsize (x : Space3) : ‖(baseDensityValues c y a x).coords‖ ≤ δ + ‖flatValues‖ := by
    calc
      ‖(baseDensityValues c y a x).coords‖ =
          ‖(baseDensityValues c y a x).coords - flatValues + flatValues‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hbound x).le le_rfl)
  apply zeroSource_finite_of_noShift c y a hH hsize hD
  intro n g hn hnb hg
  let H := baseDensityValues c y a
  have hnclose (x : Space3) : ‖(noShiftValues (H x) (n x)).coords - flatValues‖ < δ :=
    (noShift_close _ _ (hnb x)).trans_lt (hbound x)
  exact ratePair_integrable c (hH.fst.prodMk (hn.prodMk continuous_const))
    (fun x => (hcoeff _ (hnclose x)).1) (fun x => (hcoeff _ (hnclose x)).2)
    (noShiftRates_memLp hD hg) (noShiftRates_memLp hD hg)

/-- Every small strong input with smooth free energy has all canonical
zero-source action summands integrable against spatial volume. -/
theorem realizeAux_finite (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (y : Amp) (p : Auxiliary 2), SmoothEnergy y →
      xNorm 2 y + ‖p‖ < r → Energy.finite c y 0 (realizeAux p) := by
  obtain ⟨C, hC, hclose⟩ := fieldValues_close c
  obtain ⟨δ, hδ, hfinite⟩ := zeroSource_finite_of_values_close c
  refine ⟨δ / C, div_pos hδ hC, fun y p hy hr => ?_⟩
  have he (x : Space3) := fieldValues_eq_baseDensityValues c hy p x
  apply hfinite
  · simpa only [← he] using fieldValues_continuous c (coordinates 2 y, p)
  · intro x
    rw [← he]
    exact (hclose y p (hy 2) x).trans_lt (by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp hr)
  · intro i
    exact (memLp_congr_ae (fieldRate_ae c hy p i)).mp (Lp.memLp _)

end QG.Scalar.Geometry.Dirichlet
