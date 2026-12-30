import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferConstraintProjection
import QG.Scalar.Fields.Peierls.WaitAuxiliaryEinsteinTrace

/-! In an actual ADM development, the physical time rates equal the
Hamiltonian generator at the same slice. -/

noncomputable section
open Filter Matrix QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open scoped Topology

namespace QG.Scalar.Geometry.ADM

set_option maxRecDepth 4500
set_option maxHeartbeats 2100000

/-- A local solution of the spatial Einstein equations carries the
canonical generator's momentum rate. The rate defect is multiplied
by a nonzero lapse-volume coefficient and by the invertible metric
on both indices. -/
theorem RegularADM.momentum_time_eq_generator {h P : ScalarModel.Four → Mat3} {N φ : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hP : (fun y => P (t,y)) = z.momentum c p)
    (hPd : ∀ i j, DifferentiableAt ℝ (fun q => P q i j) (t,r))
    (hPs : (P (t,r)).IsSymm)
    (hK : ∀ i j : Axis, (fun q => secondForm h N V q i j) =ᶠ[𝓝 (t,r)]
      fun q => canonicalSecondForm c.gamma (h q) (P q) i j)
    (hφ : ∀ i : Axis, d4 φ i.succ (t,r) = partialD z.phi i r)
    (hφn : normalD V φ (t,r) = N (t,r) * (z.pi r / Real.sqrt (h (t,r)).det))
    (hEq : ein (admMetric h N V) (t,r) =
      (c.gamma / 2) • ScalarModel.stress (admMetric h N V) φ (t,r)) :
    ∀ i j : Axis, HasDerivAt (fun s => P (s,r) i j)
      ((generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).momentum i j) t := by
  let X := generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r
  let D : Mat3 := Matrix.of fun i j => d4 (fun q => P q i j) 0 (t,r) - X.momentum i j
  have hVel (i j : Axis) : HasDerivAt (fun s => P (s,r) i j) (X.momentum i j + D i j) t := by
    have hEmbed : DifferentiableAt ℝ (fun s : ℝ => (s,r)) t :=
      differentiableAt_id.prodMk (differentiableAt_const (c := r))
    have hDiff : DifferentiableAt ℝ (fun s => P (s,r) i j) t :=
      DifferentiableAt.comp t (g := fun q => P q i j) (hPd i j) hEmbed
    convert hDiff.hasDerivAt using 1
    rw [← d4_time (hPd i j)]
    change X.momentum i j + (_ - X.momentum i j) = _
    ring
  have hSpatial (i j : Axis) :=
    H.spatialEinstein_sub_stress_eq_rateDefect c z p hh hP hPd hPs hK hφ hφn D hVel i j
  let g := h (t,r)
  have hZero : (c.gamma / (N (t,r) * Real.sqrt g.det)) • (g * D * g) = 0 := by
    ext i j
    have hi := hSpatial i j
    dsimp only at hi
    rw [hEq, sub_self, Matrix.zero_apply] at hi
    exact hi.symm
  have hPos : g.PosDef := H.positive.self_of_nhds.1
  have hγ : 0 < c.gamma := mul_pos (mul_pos (by norm_num) Real.pi_pos) c.gravity
  have hCoeff : c.gamma / (N (t,r) * Real.sqrt g.det) ≠ 0 := by
    exact (div_pos hγ (mul_pos H.positive.self_of_nhds.2 (Real.sqrt_pos.mpr hPos.det_pos))).ne'
  have hProd : g * D * g = 0 := (smul_eq_zero.mp hZero).resolve_left hCoeff
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hPos.det_pos.ne'
  have hD : D = 0 := calc
    D = (g⁻¹ * g) * D * (g * g⁻¹) := by
      rw [Matrix.nonsing_inv_mul _ hu,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul,Matrix.mul_one]
    _ = g⁻¹ * (g * D * g) * g⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hProd,Matrix.mul_zero,Matrix.zero_mul]
  intro i j
  simpa only [hD, Matrix.zero_apply, add_zero, X] using hVel i j

/-- The canonical metric rate is the ADM Legendre metric velocity. -/
theorem RegularADM.metric_time_eq_generator {h : ScalarModel.Four → Mat3} {N : Function4}
    {V : Axis → Function4} {t : ℝ} {r : Space3} (H : RegularADM h N V (t,r))
    (c : Constants) (z : Fields) (p : Potentials)
    (hh : (fun y => h (t,y)) = z.metric c p)
    (hK : ∀ i j : Axis, secondForm h N V (t,r) i j =
      canonicalSecondForm c.gamma (h (t,r)) (z.momentum c p r) i j) :
    ∀ i j : Axis, d4 (fun q => h q i j) 0 (t,r) =
      (generator c z p (fun y => N (t,y)) (fun a y => V a (t,y)) r).metric i j := by
  intro i j
  have hSymm := Matrix.isHermitian_iff_isSymm.mp H.positive.self_of_nhds.1.1
  have hn : N (t,r) ≠ 0 := H.positive.self_of_nhds.2.ne'
  have hE := hK i j
  unfold secondForm lapseCurvature normalD shiftLower at hE
  have hLie : lieMetric (z.metric c p) (fun k y => V k (t,y)) i j r =
      ∑ k, (V k (t,r) * d4 (fun q => h q i j) k.succ (t,r) +
        h (t,r) j k * d4 (V k) i.succ (t,r) + h (t,r) i k * d4 (V k) j.succ (t,r)) := by
    simp only [lieMetric, entryD, ← hh, ← d4_space ((H.spatial i j).differentiableAt two_ne_zero),
      ← d4_space ((H.shift _).differentiableAt two_ne_zero), hSymm.apply j _]
  rw [metric_component]
  unfold metricRate normalSpeed
  rw [hLie, ← congrFun hh r]
  simp only [canonicalSecondForm, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at hE
  simp only [Finset.sum_add_distrib]
  have he := (div_eq_iff hn).mp hE
  linear_combination 2 * he

end QG.Scalar.Geometry.ADM
