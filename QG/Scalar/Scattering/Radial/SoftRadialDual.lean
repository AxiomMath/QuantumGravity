import QG.Scalar.Scattering.Radial.SoftRadialChart
import QG.Scalar.Scattering.Radial.SoftRadialComponent
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestDual

/-! The outgoing PV limit on the anisotropic scale. Pull both columns to
the same base. Only the image of the angular kernel needs to converge. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass
open private ae_softRadialPull_prod from QG.Scalar.Scattering.Radial.SoftRadialPull

private abbrev TripleL2 :=
  RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure 1))

variable {a w : ℝ} {c : Constants}

private theorem chartPull_spin (ϑ : Cutoff) (ha : 0 < a) (i : Spins 3)
    (f : TripleL2) (g : Spins 3 → TripleL2)
    (h : ∀ᵐ z ∂occupationLogMassProduct 1, f z =
      ∑ j, fixedTotalSpinCoeff (momentumAt ϑ z.1.1 z.2) z.1.2 j i * g j z) :
    softChartPull ha f = ∑ j, softRestMultiply ϑ a j i (softChartPull ha (g j)) := by
  let U := softChartPull ha
  let F (j) := softRestMultiply ϑ a j i (U (g j))
  have hU (v : TripleL2) : ∀ᵐ z ∂softRestBaseMeasure.prod (volume : Measure ℝ), U v z =
      if z.1 ∈ softRestDomain a then ((a^5 : ℝ) : ℂ) * v (softRestChart a z.1,z.2) else 0 :=
    softRadialPull_ae (pow_pos ha 5) (softRestDomain_measurable a) (softRestChart_preserving ha) v
  have hlegs : ∀ᵐ z ∂occupationLogMassProduct 1, massShell z.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_snd.ae (ae_occupationRestMeasure_massShell 1))
  have hp := ae_softRadialPull_prod (pow_pos ha 5) (softRestDomain_measurable a)
    (softRestChart_preserving ha) (h.and hlegs)
  have hF (j) : ∀ᵐ z ∂softRestBaseMeasure.prod (volume : Measure ℝ), F j z =
      softRestSpin ϑ a j i z * U (g j) z := softRestMultiply_ae _ _ _ _ _
  change U f = ∑ j, F j
  apply Lp.ext
  filter_upwards [hU f,hp,ae_all_iff.mpr (fun j => hU (g j)),ae_all_iff.mpr hF,
    Lp.coeFn_finsetSum Finset.univ F] with z hf hz hg hF' hsum
  rw [hf,hsum,Finset.sum_apply]
  by_cases hcut : z.1 ∈ softRestDomain a
  · obtain ⟨he,hq⟩ := hz hcut
    rw [ite_eq_left hcut,he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hF',hg,ite_eq_left hcut,softRestSpin_eq ϑ ha j i z hq.1]
    exact mul_left_comm _ _ _
  simp only [ite_eq_right hcut,hF',hg,mul_zero,Finset.sum_const_zero]

theorem softChart_residual (ϑ : Cutoff) (hw : WidthValid (some w)) (ha : 0 < a)
    {u : Sector 3} (hu : Ordered (cartesian c u)) (t : ℝ) (σ : ℂ) (i : Spins 3) :
    let Y := labTimedSector (-t) (timedActiveRadialResidual ϑ (some w) t σ u)
    let G j := softChartPull ha (softRestComponent ϑ (n := 1) hu j)
    softChartPull ha (softLogPacket ϑ (softPacketSpin c Y i)) =
      ∑ j, softRestMultiply ϑ a j i
        (productRadialConjugate ϑ measurable_fst (radialFourierOperator ϑ w) t (G j) - σ • G j) := by
  intro Y G
  let T := radialFourierOperator ϑ w
  let g := softRestComponent ϑ (n := 1) hu
  let f := softLogPacket ϑ (softPacketSpin c Y i)
  have h : ∀ᵐ z ∂occupationLogMassProduct 1, f z =
      ∑ j, fixedTotalSpinCoeff (momentumAt ϑ z.1.1 z.2) z.1.2 j i *
        (productRadialConjugate ϑ measurable_fst T t (g j) - σ • g j) z := by
    filter_upwards [softLogPacket_ae c ϑ (softLabResidual_ordered ϑ hw (n := 1) hu t σ).1 i,
      softRestComponent_residual ϑ hw (n := 1) hu t σ i] with z h₁ h₂
    exact h₁.trans h₂
  rw [chartPull_spin ϑ ha i f _ h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sub,map_smul]
  have he : softChartPull ha (productRadialConjugate ϑ measurable_fst T t (g j)) =
      productRadialConjugate ϑ measurable_fst T t (G j) :=
    softRadialPull_conjugate (pow_pos ha 5) (softRestDomain_measurable a)
      (softRestChart_preserving ha) ϑ measurable_fst T t (g j)
  rw [he]

/-- Free conjugation on an arbitrary bounded ordered sequence can be
tested against the moving angular images in the last-leg chart. -/
theorem softRadial_dual (ϑ : Cutoff) (hw : WidthValid (some w))
    {a t : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0))
    (out : Bool) (ht : Tendsto t atTop (times out))
    {u v : ℕ → Sector 3} {g : Sector 3} {L : ℝ}
    (hu : ∀ n, Ordered (cartesian c (u n))) (hb : ∀ n, normSector (cartesian c (u n)) ≤ L)
    (hv : ∀ᶠ n in atTop, ∀ i, MemLp (fun k => cartesian c (v n) k i) 2 volume)
    (hg : ∀ i, MemLp (fun k => cartesian c g k i) 2 volume)
    (hconv : Tendsto (fun n => normSector (cartesian c (v n - g))) atTop (𝓝 0)) :
    let σ := if out then Complex.I else -Complex.I
    Tendsto (fun n => softRead
      (labTimedSector (-(t n)) (timedActiveRadialResidual ϑ (some w) (t n) σ (u n)))
      (softZoom (a n) (v n))) atTop (𝓝 0) := by
  intro σ
  let Y n := labTimedSector (-(t n)) (timedActiveRadialResidual ϑ (some w) (t n) σ (u n))
  let U n := (softChartPull (ha n)).comp (softLogPacket ϑ)
  let F (j : Spins 3) n := softChartPull (ha n) (softRestComponent ϑ (n := 1) (hu n) j)
  let G (i : Spins 3) n := U n (softPacketSpin c (softZoom (a n) (v n)) i)
  have hF (j) (n) : ‖F j n‖ ≤ L := by
    unfold F
    rw [LinearIsometry.norm_map]
    exact (softRestComponent_le ϑ (n := 1) (hu n) j).trans (hb n)
  let K (j : Spins 3) n := productRadialConjugate ϑ measurable_fst
    (radialFourierOperator ϑ w) (t n) (F j n) - σ • F j n
  have hterm (i j : Spins 3) : Tendsto
      (fun n => ⟪softRestMultiply ϑ (a n) j i (K j n),G i n⟫_ℂ) atTop (𝓝 0) :=
    softRestDual_tendsto ϑ (show 0 < w ∧ w ≤ 1 from hw).1 j i hlim out ht (hF j)
      (softChart_zoom_tendsto c ϑ ha hlim hv hg hconv i)
  have h := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => hterm i j
  simp only [Finset.sum_const_zero] at h
  refine h.congr' ?_
  filter_upwards [hv] with n hn
  rw [softPacketSpin_read c (softLabResidual_ordered ϑ hw (n := 1) (hu n) (t n) σ).1
    (softZoom_memLp c (ha n) hn)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (U n).inner_map_map]
  change _ = ⟪softChartPull (ha n) (softLogPacket ϑ (softPacketSpin c (Y n) i)),G i n⟫_ℂ
  rw [softChart_residual ϑ hw (ha n) (hu n) (t n) σ i,sum_inner]

end QG.Scalar.Scattering
