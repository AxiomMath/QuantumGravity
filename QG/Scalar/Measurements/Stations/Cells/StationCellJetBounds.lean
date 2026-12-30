import QG.Scalar.Measurements.Stations.Cells.StationCellAngularRate
import QG.Scalar.Measurements.Stations.Cells.StationCellInverseRate
import QG.Scalar.Measurements.Stations.Cells.StationCellJets
import QG.Scalar.Measurements.Stations.Cells.StationCellNormalized
import QG.Scalar.Measurements.Stations.Cells.StationCellRateBound
import QG.Scalar.Measurements.Stations.Cells.StationCellUniform

/-! The uniform radial derivative estimate of `sp:III:jetcell`. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {n j d : ℕ} {U K : Set StationCellPoint} {C : StationCellCore}
  {p : StationCellPoint}

private theorem stationCell_mix_regular (B : StationCellBasis n) :
    StationCellRegular (U ×ˢ univ)
      (fun q : StationCellPoint × (Fin n × Bool → ℝ) => stationCellMix B.test q.2) := by
  unfold stationCellMix
  apply StationCellRegular.sum
  intro i _
  have h : AnalyticOnNhd ℝ (fun q : StationCellPoint × (Fin n × Bool → ℝ) => q.2 i)
      (U ×ˢ univ) := fun q _ =>
    ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt q.2).comp (f := Prod.snd) analyticAt_snd
  exact (StationCellRegular.parameter h).mul (StationCellRegular.fixed (B.smooth i).1)

/-- Before division by the width, bound each coefficient uniformly in
the cell parameters and the entire unit sphere of bump coefficients. -/
theorem StationCellCore.Analytic.coeff_bound (h : C.Analytic U)
    (hK : IsCompact K) (hKU : K ⊆ U) (B : StationCellBasis n) (j l : ℕ) :
    ∃ A ≥ (0 : ℝ), ∀ p ∈ K, ∀ u : Fin n × Bool → ℝ, (∑ i, (u i)^2) = 1 →
      ∀ k : Fin (j+1), ∀ ξ ∈ StationCellInterval,
        |stationCellRate (C.wave p).rate
          ((C.wave p).normalized.jet (stationCellMix B.test u) j k.val) l ξ| ≤ A := by
  have hW := (h.wave j).normalized_fst (Fin n × Bool → ℝ)
  have hR : StationCellRegular (U ×ˢ univ)
      (fun q : StationCellPoint × (Fin n × Bool → ℝ) => (C.wave q.1).rate) :=
    StationCellRegular.of_analytic hW.rate
  exact stationCellUniform (j := j) hK hKU
    (f := fun k q => stationCellRate (C.wave q.1).rate
      ((C.wave q.1).normalized.jet (stationCellMix B.test q.2) j k.val) l)
    (fun k => hR.rate (hW.jet (stationCell_mix_regular B) le_rfl k.val) l)

private theorem stationCell_jet_rate (h : C.Analytic U) (hp : p ∈ U) (hw : 0 < p.2)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3))
    (hM : ∀ i, i < d → ∀ k, k < i + 2 → (C.wave p).moment f i k = 0)
    {a : ℝ} {F : ℕ → ℝ → ℝ} (J : StationCellJets C p f a d F)
    (hj : j ≤ d) (l : ℕ) {ξ : ℝ} (hξ : ξ ∈ StationCellInterval) :
    p.2^l * iteratedDeriv l (F j) (C.coordinate p ξ) =
      ∑ k : Fin (j+1), (a * p.2^2)^k.val / p.2^j *
        stationCellRate (C.wave p).rate ((C.wave p).normalized.jet f j k.val) l ξ := by
  have ht := (h.transverse hp hf hs hM a hj).1
  have hW := (h.wave d).normalized_fst ℝ
  have hJ (k : ℕ) (x : ℝ) (hx : x ∈ StationCellInterval) :
      ContDiffAt ℝ ∞ ((C.wave p).normalized.jet f j k) x :=
    (hW.jet (StationCellRegular.fixed hf) hj k).1 (p,0) ⟨hp,mem_univ _⟩ x hx
  refine (stationCellReparam_iterated (J.read j hj) hw (h.rate hp)
    (fun x hx => (h.coordinate hp x hx).2) (J.smooth j hj) ht l hξ).trans ?_
  exact (C.wave p).transverse_rate f a j l
    (fun m x hx => (stationCellRate_smooth (h.rate hp x hx).1 ht.contDiffAt m).differentiableAt
      (by simp))
    (fun k m x hx => (stationCellRate_smooth (h.rate hp x hx).1 (hJ k x hx) m).differentiableAt
      (by simp)) hξ

/-- Width is w/N on the affine grid. The bound is uniform before
choosing N, the programmed parameters, harmonic or kernel vector. -/
theorem StationCellCore.Analytic.jet_bound (h : C.Analytic U)
    (hK : IsCompact K) (hKU : K ⊆ U) (B : StationCellBasis n)
    {w : ℝ} (hw : 0 < w) (hj : j ≤ d) (l : ℕ) :
    ∃ A > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ p ∈ K, p.2 = w/N →
      ∀ u : Fin n × Bool → ℝ, (∑ i, (u i)^2) = 1 →
        (stationCellMatrix d C.wave B p).mulVec u = 0 →
      ∀ m ≥ (0:ℝ), ∀ F, StationCellJets C p (stationCellMix B.test u) (m*(m+1)) d F →
      ∀ x : ℝ, |iteratedDeriv l (F j) x| ≤ A * (N:ℝ)^(j+l) * (1+m/N)^(2*j) := by
  obtain ⟨D,hD,hd⟩ := h.coeff_bound hK hKU B j l
  obtain ⟨A,hA,ha⟩ := stationCellRateBound j l hw hD
  refine ⟨A,hA,?_⟩
  intro N hN p hp he u hu hu' m hm F J x
  have ht : 0 < p.2 := he.symm ▸ div_pos hw (Nat.cast_pos.mpr hN)
  by_cases hx : x ∈ Ioo (C.coordinate p (-(1/2))) (C.coordinate p (1/2))
  · have hx' := Ioo_subset_Icc_self hx
    rw [← stationCellImage (h.increasing (hKU hp) ht)] at hx'
    obtain ⟨ξ,hξ,rfl⟩ := hx'
    obtain ⟨hf,hs⟩ := stationCellMix_smooth B.test B.smooth u
    have hM := (h.wave d).cancel B (hKU hp) hu'
    have hr := stationCell_jet_rate h (hKU hp) ht hf hs hM J hj l hξ
    rw [he] at hr
    exact ha hN hm _ (fun k => hd p hp u hu k ξ hξ) _ hr
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h' => hx (J.support j hj h'))
    rw [hz.iteratedDeriv_eq l]
    simp only [Pi.zero_def,iteratedDeriv_const,ite_self,abs_zero]
    positivity

end QG.Scalar.Measurements.Stations
