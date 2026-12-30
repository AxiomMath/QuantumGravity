import QG.Scalar.Fields.Flight.Columns.FlightFrameCoefficientSpectrum

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open scoped ContDiff BoundedContinuousFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set E}
  {f g : E → Function3}

open private frameSpectrumWeight frameSpectrumWeight_memLp frameSpectrum_reality
  from QG.Scalar.Fields.Flight.Time.FlightFrameSpectrum
open private radial_angularInverse_of_reality from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftProduct

private theorem flight_frame_gradient_bounds (hf : FlightFrameCoefficient I f) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ K, ∀ (i : Axis) (l : List Axis), l.length ≤ n →
      let g := spatialDerivative (partialD (f t) i) l
      MemLp g 2 volume ∧ lpNorm g 2 volume ≤ B := by
  classical
  have hWord (j : Axis) (l : List Axis) :
      ∃ B ≥ (0 : ℝ), ∀ t ∈ K,
        let g := spatialDerivative (f t) (j :: l)
        MemLp g 2 volume ∧ lpNorm g 2 volume ≤ B := by
    obtain ⟨u, hu, he⟩ := (hf.word hI l).strong
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hKI)
    refine ⟨max 0 C, le_max_left _ _, fun t ht => ?_⟩
    have hRep : spatialDerivative (f t) (j :: l) = ⇑(scalarDerivativeBCF [j] (by simp) (u t)) := by
      change partialD (spatialDerivative (f t) l) j = _
      rw [he t (hKI ht), scalarDerivativeBCF_partialD]
    dsimp only
    rw [hRep]
    have hae := scalarDerivativeBCF_ae_L2 [j] (by simp) (by simp) (u t)
    refine ⟨(Lp.memLp _).ae_eq hae.symm, ?_⟩
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hae, ← Lp.norm_def]
    exact (scalarDerivativeL2_bound [j] (by simp) (by simp) (u t)).trans
      ((hC t ht).trans (le_max_right 0 C))
  choose C hC₀ hC using fun q : Axis × Orders n => hWord q.1 (List.ofFn q.2.2)
  refine ⟨∑ q, C q, Finset.sum_nonneg (fun q _ => hC₀ q), ?_⟩
  intro t ht i l hl g
  have happ : g = spatialDerivative (f t) (l ++ [i]) := by
    simp only [g, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
  obtain ⟨j, tail, he⟩ := List.exists_cons_of_ne_nil (l := l ++ [i]) (by simp)
  have htail : tail.length ≤ n := by
    have hlen := congrArg List.length he
    simp at hlen
    omega
  let q : Axis × Orders n := (j, ⟨⟨tail.length, by omega⟩, tail.get⟩)
  have hq : List.ofFn q.2.2 = tail := List.ofFn_get tail
  have hCq : C q ≤ ∑ r, C r := Finset.single_le_sum (fun r _ => hC₀ r) (Finset.mem_univ q)
  have hg := hC q t ht
  dsimp only at hg
  rw [hq] at hg
  rw [happ, he]
  exact ⟨hg.1, hg.2.trans hCq⟩

theorem FlightFrameCoefficient.moments (hf : FlightFrameCoefficient I f) (hI : IsOpen I)
    {K : Set E} (hK : IsCompact K) (hKI : K ⊆ I) (m : ℕ) :
    ∃ D ≥ (0:ℝ), ∀ t ∈ K, ∃ d : Space3 → ℂ, Measurable d ∧ Integrable d ∧
      (∀ x, radialAngularInverse d x = (f t x : ℂ)) ∧
      (let h := fun k : Space3 => (1+‖k‖)^m * ‖d k‖
       Integrable h ∧ lpNorm h 1 volume ≤ D) := by
  let N := max (m + 2) 10
  have hN₁₀ : 10 ≤ N := le_max_right _ _
  have hNm : m + 2 ≤ N := le_max_left _ _
  obtain ⟨B, hB, hJets⟩ := flight_frame_gradient_bounds hf hI hK hKI N
  let C : ℝ := (Fintype.card Axis : ℝ) *
    (2^(m+2) * (‖angularFourierL2‖ * (1 + (Fintype.card Axis : ℝ)^(m+2)))) * B
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨u, _, he⟩ := hf.strong
  refine ⟨lpNorm frameSpectrumWeight 2 volume * C, mul_nonneg lpNorm_nonneg hC, ?_⟩
  intro t ht
  have htI := hKI ht
  have hSmooth : ContDiff ℝ ∞ (f t) :=
    contDiffOn_univ.mp (hf.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => show (t, x) ∈ I ×ˢ univ from ⟨htI, hx⟩))
  have hEnd : Tendsto (f t) (Bornology.cobounded Space3) (𝓝 0) := by
    rw [he t htI]
    exact scalarValue_tendsto (u t)
  let H (i : Axis) : SpatialLpJets 2 N (partialD (f t) i) :=
    ⟨fun n => partialD_smooth (hSmooth.of_le (by simp)) i, fun l hl => (hJets t ht i l hl).1⟩
  let H₂ (i : Axis) := (H i).lower (show 2 ≤ N by omega)
  let H₁₀ (i : Axis) := (H i).lower hN₁₀
  let Hm (i : Axis) := (H i).lower hNm
  obtain ⟨d, hd, hdInt, _, hPhys, hGrad⟩ :=
    radial_homogeneous_spectrum (hSmooth.of_le (by simp)) hEnd H₂
  have hReal := frameSpectrum_reality H₁₀ (fun i => hGrad i)
  refine ⟨d, hd, hdInt, fun x => (radial_angularInverse_of_reality hReal x).trans
    (congrArg Complex.ofReal (congrFun hPhys x).symm), ?_⟩
  let p (k : Space3) := (1 + ‖k‖^2) * ((1 + ‖k‖)^m * (‖k‖ * ‖d k‖))
  let q (k : Space3) := (1 + ‖k‖)^m * ‖d k‖
  have hp : MemLp p 2 volume ∧ lpNorm p 2 volume ≤ C :=
    radial_homogeneous_spectrum_price hd Hm (fun i l hl => (hJets t ht i l (hl.trans hNm)).2)
      (fun i => hGrad i)
  have hEq : q =ᵐ[volume] frameSpectrumWeight • p := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    let r := ‖k‖ * (1 + ‖k‖ ^ 2)
    have hr : r ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hk) (by positivity)
    calc
      q k = r⁻¹ * (r * q k) := by rw [← mul_assoc, inv_mul_cancel₀ hr, one_mul]
      _ = (frameSpectrumWeight • p) k := by
        change r⁻¹ * (r * q k) = r⁻¹ * p k
        dsimp only [r, p, q]
        ring
  have hq : MemLp q 1 volume := (frameSpectrumWeight_memLp.smul hp.1).ae_eq hEq.symm
  have hHolder : lpNorm q 1 volume ≤ lpNorm frameSpectrumWeight 2 volume * lpNorm p 2 volume := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul,
      eLpNorm_congr_ae hEq]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top frameSpectrumWeight_memLp.eLpNorm_ne_top
      hp.1.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm frameSpectrumWeight_memLp.aestronglyMeasurable
        hp.1.aestronglyMeasurable)
  exact ⟨memLp_one_iff_integrable.mp hq, hHolder.trans (mul_le_mul_of_nonneg_left hp.2 lpNorm_nonneg)⟩

end QG.Scalar.Fields
