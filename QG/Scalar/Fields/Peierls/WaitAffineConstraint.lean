import QG.Scalar.Fields.Peierls.WaitConstraintProjection
import QG.Scalar.Fields.Peierls.WaitBoundaryJets
import QG.Scalar.Fields.Peierls.WaitBoundaryPairParameter

/-! Linearized canonical constraints from a homogeneous spacetime variation. -/

noncomputable section

open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open QG.Scalar.Geometry.ADM QG.Canonical.ProperChange
open private ricci_congr from QG.Scalar.Geometry.Spacetime.IsometryConnection
open private matrix_det_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth

set_option maxHeartbeats 1700000

/-- The unrestricted canonical slice of an affine spacetime variation,
using the geometric Legendre momentum in both sectors. -/
def affineLegendreSlice (c : Constants) (g : Metric4) (φ : Function4)
    (u : Source) (t s : ℝ) : SliceData :=
  let G := affineMetric g u.1 s
  let Ψ := affineScalar φ u.2 s
  (fun r => spatialBlock (G (t,r)), fun r => boundaryGeometricMomentum c G (t,r),
    fun r => Ψ (t,r), fun r => scalarPi (G,Ψ) (t,r))

/-- On an open symmetric positive ADM patch, the affine Legendre slice
has the exact canonical constraints induced by the affine Euler derivative. -/
theorem affineLegendreSlice_constraint_derivative {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {t : ℝ} {O : Set (ℝ × Four)} (hO : IsOpen O)
    (hAll : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y : Space3, (s,t,y) ∈ O)
    (hReg : ∀ z ∈ O, let G := affineMetric g u.1 z.1 z.2
      G.IsSymm ∧ (spatialBlock G).PosDef ∧ 0 < blockLapseSq G)
    (hH : ∀ i j, ContDiffOn ℝ ∞
      (fun z : ℝ × Four => spatialBlock (affineMetric g u.1 z.1 z.2) i j) O)
    (hN : ContDiffOn ℝ ∞ (fun z : ℝ × Four => blockLapse (affineMetric g u.1 z.1 z.2)) O)
    (hV : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × Four => shiftOf (affineMetric g u.1 z.1 z.2) i) O)
    (hΨ : ContDiffOn ℝ ∞ (fun z : ℝ × Four => affineScalar φ u.2 z.1 z.2) O)
    (hSol : ∀ y, fieldEq c g φ (t,y) = 0)
    (hEq : ∀ y, HasDerivAt (fun s : ℝ => fieldEq c (g + s • u.1) (φ + s • u.2) (t,y)) 0 0)
    (hC₀ : SliceConstrained c (affineLegendreSlice c g φ u t 0)) (r : Space3) :
    let z s := sliceFields c (affineLegendreSlice c g φ u t s)
    HasDerivAt (fun s => QG.Geometry.SpatialSimilarity.scalarResidual c (z s) slicePotentials r) 0 0 ∧
      ∀ j, HasDerivAt (fun s => QG.Geometry.SpatialSimilarity.momentumResidual c (z s) slicePotentials r j) 0 0 := by
  let x : Four := (t,r)
  let G := affineMetric g u.1
  let Ψ := affineScalar φ u.2
  let h (s : ℝ) (q : Four) := spatialBlock (G s q)
  let N (s : ℝ) (q : Four) := blockLapse (G s q)
  let V (s : ℝ) (i : Axis) (q : Four) := shiftOf (G s q) i
  let Q (s : ℝ) := admFrame (V s) x
  let Z s := sliceFields c (affineLegendreSlice c g φ u t s)
  have hAt : (0,x) ∈ O := hAll.self_of_nhds r
  have hp (s : ℝ) (q : Four) (hq : (s,q) ∈ O) : ∀ᶠ y in 𝓝 q, (s,y) ∈ O :=
    ((continuous_const.prodMk continuous_id).continuousAt :
      Tendsto (fun y : Four => (s,y)) (𝓝 q) (𝓝 (s,q))).eventually (hO.mem_nhds hq)
  have hReconstruct (s : ℝ) (q : Four) (hq : (s,q) ∈ O) : admMetric (h s) (N s) (V s) q = G s q :=
    reconstruct_of_blocks (hReg _ hq).1
      (isUnit_iff_ne_zero.mpr (hReg _ hq).2.1.det_pos.ne') (hReg _ hq).2.2.le
  have hLocal (s : ℝ) (q : Four) (hq : (s,q) ∈ O) {f : ℝ × Four → ℝ}
      (hf : ContDiffOn ℝ ∞ f O) : ContDiffAt ℝ ∞ (fun y => f (s,y)) q :=
    (hf.contDiffAt (hO.mem_nhds hq)).comp q (contDiff_const.prodMk contDiff_id).contDiffAt
  have hR (s : ℝ) (q : Four) (hq : (s,q) ∈ O) : RegularADM (h s) (N s) (V s) q :=
    ⟨fun i j => (hLocal s q hq (hH i j)).of_le (by simp), (hLocal s q hq hN).of_le (by simp),
      fun i => (hLocal s q hq (hV i)).of_le (by simp),
      (hp s q hq).mono fun y hy => ⟨(hReg _ hy).2.1, Real.sqrt_pos.2 (hReg _ hy).2.2⟩⟩
  have hPS := (boundaryJets_contDiffOn (h := h) (N := N) (V := V) c hO hH hN hV
    (fun z hz => ⟨(hReg z hz).2.1.det_pos, Real.sqrt_pos.2 (hReg z hz).2.2⟩)).2.2
  have hScalar (s : ℝ) (q : Four) (hq : (s,q) ∈ O) :
      scalarLegendreRate (h s) (N s) (V s) (Ψ s) q = scalarPi (G s,Ψ s) q := by
    unfold scalarLegendreRate scalarPi
    rw [show lapseOf (G s q) = N s q by
      rw [← hReconstruct s q hq, admMetric]
      exact Canonical.Energy.lapseOf_assemble (h s q) (N s q) _
        (hReg _ hq).2.1 (Real.sqrt_pos.2 (hReg _ hq).2.2)]
    rfl
  have hProjection (s : ℝ) (hs : ∀ y : Space3, (s,t,y) ∈ O) :
      let E := (Q s)ᵀ * (ein (G s) x - (c.gamma / 2) • stress (G s) (Ψ s) x) * Q s
      E 0 0 = -(N s x)^2 * c.gamma / (2 * Real.sqrt (h s x).det) *
        QG.Geometry.SpatialSimilarity.scalarResidual c (Z s) slicePotentials r ∧
      ∀ j : Axis, E 0 j.succ = -(N s x) * c.gamma / (2 * Real.sqrt (h s x).det) *
        QG.Geometry.SpatialSimilarity.momentumResidual c (Z s) slicePotentials r j := by
    have he := framedEinsteinResidual_legendreConstraints (c := c) (φ := Ψ s)
      (fun y => hR s (t,y) (hs y))
      (fun y => (hLocal s (t,y) (hs y) hΨ).differentiableAt (by simp))
      (fun y i j => (hLocal s (t,y) (hs y) (hPS i j)).of_le (by simp)) r
    dsimp only at he ⊢
    have hA : (fun y => h s (t,y), fun y => tensorLegendreRate c (h s) (N s) (V s) (t,y),
        fun y => Ψ s (t,y), fun y => scalarLegendreRate (h s) (N s) (V s) (Ψ s) (t,y)) =
        affineLegendreSlice c g φ u t s :=
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun y => hScalar s (t,y) (hs y))))
    have hG : admMetric (h s) (N s) (V s) =ᶠ[𝓝 x] G s :=
      (hp s x (hs r)).mono fun q hq => hReconstruct s q hq
    have hEin : ein (admMetric (h s) (N s) (V s)) x = ein (G s) x := by
      simp only [ein, ricci_congr hG, hG.self_of_nhds]
    have hStress : stress (admMetric (h s) (N s) (V s)) (Ψ s) x = stress (G s) (Ψ s) x := by
      simp only [stress, hG.self_of_nhds]
    rw [hA,hEin,hStress] at he
    exact he
  have hBaseReg := hReg (0,x) hAt
  have hDet : IsUnit (g x).det := by
    have h : admMetric (h 0) (N 0) (V 0) x = g x :=
      (hReconstruct 0 x hAt).trans (congrFun (affineMetric_zero g u.1) x)
    rw [← h, admMetric, det_assemble _ _ _
      (Matrix.isHermitian_iff_isSymm.mp (hR 0 x hAt).positive.self_of_nhds.1.1)]
    have hpos := (hR 0 x hAt).positive.self_of_nhds
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr (sq_pos_of_pos hpos.2).ne') hpos.1.det_pos.ne')
  have hLine : ContDiffAt ℝ ∞ (fun s : ℝ => (s,x)) 0 :=
    (contDiff_id.prodMk contDiff_const).contDiffAt
  have hParam {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ ∞ f O) :
      DifferentiableAt ℝ (fun s => f (s,x)) 0 :=
    ((hf.contDiffAt (hO.mem_nhds hAt)).comp 0 hLine).differentiableAt (by simp)
  have hFrame (i j : Index) : DifferentiableAt ℝ (fun s => Q s i j) 0 := by
    have hU (i : Axis) : DifferentiableAt ℝ (fun s => V s i x) 0 :=
      hParam (hV i)
    change DifferentiableAt ℝ (fun s => shiftFrame (fun i => V s i x) i j) 0
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun _ => ?_) j <;> exact differentiableAt_const _
    · refine Fin.cases ?_ (fun _ => ?_) j
      · exact (hU a).neg
      · exact differentiableAt_const _
  have hEntries (i j : Axis) : ContDiffAt ℝ ∞ (fun s => h s x i j) 0 := by
    have hc : ContDiffAt ℝ ∞ (fun z : ℝ × Four => h z.1 z.2 i j) (0,x) :=
      (hH i j).contDiffAt (hO.mem_nhds hAt)
    exact (hc.comp 0 hLine : ContDiffAt ℝ ∞ ((fun z : ℝ × Four => h z.1 z.2 i j) ∘
      (fun s : ℝ => (s,x))) 0)
  have hVolume : ContDiffAt ℝ ∞ (fun s => (h s x).det) 0 :=
    matrix_det_smooth (A := fun s => h s x) hEntries
  have hVol : DifferentiableAt ℝ (fun s => Real.sqrt (h s x).det) 0 :=
    (hVolume.sqrt hBaseReg.2.1.det_pos.ne').differentiableAt (by simp)
  have hVol₀ := (Real.sqrt_pos.2 hBaseReg.2.1.det_pos).ne'
  have hN₀ := (Real.sqrt_pos.2 hBaseReg.2.2).ne'
  have hγ : c.gamma ≠ 0 :=
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  have hDen := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hVol₀
  refine ⟨?_,fun j => ?_⟩
  · apply hasDerivAt_constraint_of_framedEinsteinResidual hDet (hSol r) (hEq r) hFrame 0 0
      (((((hParam hN).pow 2).neg).mul_const c.gamma).div (hVol.const_mul 2) hDen)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hN₀)) hγ) hDen) (hC₀ r).1
    exact hAll.mono fun s hs => (hProjection s hs).1.symm
  · apply hasDerivAt_constraint_of_framedEinsteinResidual hDet (hSol r) (hEq r) hFrame 0 j.succ
      ((((hParam hN).neg).mul_const c.gamma).div (hVol.const_mul 2) hDen)
      (div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hN₀) hγ) hDen) ((hC₀ r).2 j)
    exact hAll.mono fun s hs => ((hProjection s hs).2 j).symm

end QG.Scalar.Fields
