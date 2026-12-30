import QG.Scalar.Scattering.Radial.RadialTranslateComposition
import QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits
import QG.Spectral.Cuts
import QG.Spectral.Powers
import Mathlib.Topology.Baire.Lemmas

/-! Uniform energy graph bounds from the pointwise tests at a free end. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Canonical.RadialGroup
open ScalarModel Recognition QG.Spectral QG.Scalar.Scattering

open private graph_add energy_power_free free_cancel from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c}

private def endDate (out : Bool) (n : ℕ) : ℝ := if out then n else -(n : ℝ)

private theorem endDate_tendsto (out : Bool) : Tendsto (endDate out) atTop (times out) := by
  cases out
  · exact tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  · exact tendsto_natCast_atTop_atTop

/-- A pointwise identity translate in each positive energy graph forces a
same-order operator bound. A Baire argument on the inverse-power
parametrization chooses a single signed date, and the free evolution
transports its bound to every date. -/
theorem uniformTranslateGraphBound_of_identity_translate (U : Unitary x.H x.H)
    (out : Bool) (hU : translates x U out 1) :
    UniformTranslateGraphBound x U out := by
  apply uniformTranslateGraphBound_of_graphBound _ _ out
  intro q hq
  let E := x.F.energy
  let g := powerSymbol q
  let J := inversePower E q
  have hJ := (inversePowerAt (fockEnergy_nonnegative x.F) hq.le).1
  have hgraph (w : x.H.E) : Graph (E.power q) (J w) w := by
    simpa only [zero_smul, add_zero] using hJ.graph w
  let F (n k : ℕ) : Op x.H := E.bounded (cut g k) ∘L freeTranslate x U (endDate out n) ∘L J
  let S (i : ℕ × ℕ) : Set x.H.E := ⋂ k, {w | ‖F i.1 k w‖ ≤ (i.2 : ℝ)}
  have hS (i : ℕ × ℕ) : IsClosed (S i) :=
    isClosed_iInter fun k => isClosed_le (F i.1 k).continuous.norm continuous_const
  have hcover : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro w
    let v : (E.power q).domain := ⟨J w, (hgraph w).choose⟩
    have ht := (endDate_tendsto out).eventually (hU.2 q hq v 1 one_pos)
    obtain ⟨n, z, hz, hzn⟩ := ht.exists
    change Graph (E.power q) (freeTranslate x U (endDate out n) (J w) - (1 : Op x.H) (J w)) z at hz
    rw [one_apply_eq_self] at hz
    have hsum := graph_add hz (hgraph w)
    rw [sub_add_cancel] at hsum
    obtain ⟨m, hm⟩ := exists_nat_ge (1 + ‖w‖)
    apply mem_iUnion.mpr
    refine ⟨(n,m), mem_iInter.mpr ?_⟩
    exact (sharpCutBound E (powerMeas q) _ _).mp ⟨_, hsum,
      (norm_add_le z w).trans ((add_le_add hzn le_rfl).trans hm)⟩
  obtain ⟨⟨n,m⟩,w₀,hw₀⟩ := nonempty_interior_of_iUnion_of_closed hS hcover
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w₀ hw₀
  let C := 2 * (m : ℝ) / (r/2)
  have hC : 0 ≤ C := by positivity
  have hF (k : ℕ) : ‖F n k‖ ≤ C := by
    apply opNorm_le_of_unit_norm hC
    intro w hw
    let a : ℂ := (r/2 : ℝ)
    have hnorm : ‖a‖ = r/2 := by
      exact (Complex.norm_real _).trans (abs_of_pos (half_pos hr))
    have hmemb : w₀ + a • w ∈ Metric.ball w₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm, hw, mul_one]
      exact half_lt_self hr
    have h₁ := mem_iInter.mp (interior_subset (hball hmemb) : w₀ + a • w ∈ S (n,m)) k
    have h₀ := mem_iInter.mp (interior_subset hw₀ : w₀ ∈ S (n,m)) k
    change ‖F n k (w₀ + a • w)‖ ≤ (m : ℝ) at h₁
    change ‖F n k w₀‖ ≤ (m : ℝ) at h₀
    have hb := (norm_sub_le (F n k (w₀ + a • w)) (F n k w₀)).trans (add_le_add h₁ h₀)
    rw [map_add, add_sub_cancel_left, map_smul, norm_smul, hnorm, ← two_mul] at hb
    exact (le_div_iff₀ (half_pos hr)).mpr (by rwa [mul_comm])
  have hs (v w : x.H.E) (hw : Graph (E.power q) v w) :
      E.graphBound q (freeTranslate x U (endDate out n) v) (C * ‖w‖) := by
    have hv : J w = v := by simpa only [zero_smul, sub_zero] using (hJ v w).mp hw
    apply (sharpCutBound E (powerMeas q) _ _).mpr
    intro k
    simpa only [F, comp_apply, hv] using (F n k).le_of_opNorm_le (hF k) w
  refine ⟨C,hC,fun v w hw => ?_⟩
  let t := endDate out n
  obtain ⟨y,hy,hyn⟩ := hs _ _ (energy_power_free x q (-t) hw)
  change Graph (E.power q) (x.F.free (-t) (U (x.F.free t (x.F.free (-t) v)))) y at hy
  rw [free_cancel] at hy
  have h := energy_power_free x q t hy
  rw [free_cancel] at h
  exact ⟨_,h,by simpa only [free_norm] using hyn⟩

end QG.Canonical.RadialGroup
