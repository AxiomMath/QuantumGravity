import QG.Scalar.Geometry.Normalization.CalibrationLoadedVariance
import QG.Spectral.Core
import Mathlib.Analysis.MeanInequalities

/-! Read the first graph after the signed physical wait on the original
prepared columns. Subtract the scalar read before comparing endpoints. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson QG.Canonical.BH.Calibration
  PriorGaussian Recognition QG.Spectral

open private columnLp columnLp_norm columnLp_summable
  from QG.Scalar.Geometry.Normalization.CalibrationGraphVariance

variable {c : Constants} {x : Realized c} {p : Prior} {n : ℕ}
  {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ} {w : Field x}
  {A : Canonical.BH.Continuation g J} {a : ℝ}

/-- The endpoint graph, the read defect on the reference endpoint, and
the wait defect on the once-inserted columns supply the pulled-back error.
All three sequences are in the square sum on the same column index.
The scalar read is removed before applying the physical graph to the
difference of endpoint columns. -/
theorem signedWait_graph_defect {H : Hilbert} (V W : Unitary H H) (C : Spectrum H)
    (m : ℝ) (v b : ℕ → H.E) (r k z : lp (fun _ : ℕ => H.E) 2)
    (hr : ∀ j, Graph (C.mult fun u => ((u - m : ℝ) : ℂ)) (V (v j) - W (v j)) (r j))
    (hk : ∀ j, Graph (C.mult fun u => ((u - m : ℝ) : ℂ)) (W (v j)) (W (b j) + k j))
    (hz : ∀ j, z j = W (b j) - V (b j)) :
    ∃ d : ℕ → H.E, (∀ j, Graph C.operator (V (v j)) (V (d j))) ∧
      Summable (fun j => ‖d j - m • v j - b j‖ ^ 2) ∧
      (∑' j, ‖d j - m • v j - b j‖ ^ 2) ≤ (‖r‖ + ‖k‖ + ‖z‖) ^ 2 := by
  let q (j : ℕ) := r j + (W (b j) + k j)
  let d (j : ℕ) := V.symm (q j + m • V (v j))
  have hd (j : ℕ) : Graph C.operator (V (v j)) (V (d j)) := by
    have hAdd := graphMem.mpr
      (((C.mult fun u => ((u - m : ℝ) : ℂ))).graph.add_mem (graphMem.mp (hr j)) (graphMem.mp (hk j)))
    have hShift : Graph (C.mult fun u => ((u - m : ℝ) : ℂ)) (V (v j)) (q j) := by
      simpa only [sub_add_cancel, q] using hAdd
    have hOriginal := (shiftGraph C (-m) (V (v j)) (q j + m • V (v j))).mp
    dsimp only [d]
    rw [V.apply_symm_apply]
    apply hOriginal
    simpa only [sub_eq_add_neg, neg_smul, add_neg_cancel_right] using hShift
  let E := r + k + z
  have hNorm (j : ℕ) : ‖d j - m • v j - b j‖ = ‖E j‖ := by
    dsimp only [d]
    have hScale : V (m • v j) = m • V (v j) :=
      (V.toLinearEquiv.restrictScalars ℝ).map_smul m (v j)
    rw [← V.norm_map, map_sub, map_sub, V.apply_symm_apply, hScale]
    congr 1
    change q j + m • V (v j) - m • V (v j) - V (b j) = r j + k j + z j
    dsimp only [q]
    rw [hz]
    abel
  refine ⟨d, hd, ?_, ?_⟩
  · simpa only [hNorm] using columnLp_summable E
  · simp_rw [hNorm]
    rw [← columnLp_norm E]
    exact pow_le_pow_left₀ (norm_nonneg E)
      ((norm_add_le (r + k) z).trans (add_le_add_left (norm_add_le r k) _)) 2

/-- A Hilbert-column endpoint estimate and a second shifted-energy
estimate interpolate in the square sum to the first shifted-energy
graph needed for the physical probe. Both use the same unnormalized
columns in the same cut frame. -/
theorem signedWait_endpoint_energy_midpoint {H : Hilbert} (E : Spectrum H)
    (hE : E.nonnegative) (v y : lp (fun _ : ℕ => H.E) 2)
    (hy : ∀ j, Graph (E.power 2) (v j) (y j)) :
    ∃ u : lp (fun _ : ℕ => H.E) 2,
      (∀ j, Graph (E.power 1) (v j) (u j)) ∧ ‖u‖ ^ 2 ≤ ‖v‖ * ‖y‖ := by
  have hMid (j : ℕ) : ∃ u, Graph (E.power 1) (v j) u ∧ ‖u‖ ^ 2 ≤ ‖v j‖ * ‖y j‖ := by
    simpa only [zero_add, div_self (by norm_num : (2 : ℝ) ≠ 0)] using
      powerMidpoint hE (by norm_num : (0 : ℝ) ≤ 2) ((powerZero E _ _).mpr rfl) (hy j)
  choose u hu hBound using hMid
  obtain ⟨hProduct, hSum⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun j => norm_nonneg (v j)) (fun j => norm_nonneg (y j))
    (by simpa only [Real.rpow_two] using columnLp_summable v)
    (by simpa only [Real.rpow_two] using columnLp_summable y)
  have hSummable := Summable.of_nonneg_of_le (fun j => sq_nonneg ‖u j‖) hBound hProduct
  refine ⟨columnLp u hSummable, hu, ?_⟩
  rw [columnLp_norm]
  refine (hSummable.tsum_le_tsum hBound hProduct).trans ?_
  rw [show (1 / 2 : ℝ) = 1 / (2 : ℕ) by norm_num] at hSum
  simp only [Real.rpow_two, ← columnLp_norm, Nat.cast_ofNat, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)] at hSum
  exact hSum

/-- Differentiate the exact reference Weyl covariance at zero. The
linear scalar phase becomes the scalar read of the reference endpoint.
A scalar phase of the reference wait itself commutes with both Weyl
groups and does not enter this covariance equation. -/
theorem signedWait_reference_stone_graph {H : Hilbert} {B C : Spectrum H}
    {U T : ℝ → Unitary H H} (hB : Stone B T) (hC : Stone C U)
    (W : Unitary H H) (m : ℝ)
    (hW : ∀ s (v : H.E), U s (W v) =
      Complex.exp (Complex.I * ((s * m : ℝ) : ℂ)) • W (T s v))
    {v b : H.E} (hb : Graph B.operator v b) :
    Graph (C.mult fun e => ((e - m : ℝ) : ℂ)) (W v) (W b) := by
  have hAtZero : T 0 v = v := by
    rw [hB.1]
    change B.bounded (wave 0) v = v
    rw [waveZero, boundedOne]
  let phase (s : ℝ) := Complex.exp (Complex.I * ((s * m : ℝ) : ℂ))
  have hPhase : HasDerivAt phase (Complex.I * (m : ℂ)) 0 := by
    simpa [phase] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const m).ofReal_comp).const_mul Complex.I).cexp
  have hp : phase 0 = 1 := by simp [phase]
  let WL := W.toLinearIsometry.toContinuousLinearMap
  have hDeriv := (WL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hB.2 v b).mpr hb)
  change HasDerivAt (fun s => W (T s v)) (W (Complex.I • b)) 0 at hDeriv
  have hAffine := hPhase.smul hDeriv
  rw [hp, one_smul, hAtZero, map_smul, mul_smul, ← smul_add] at hAffine
  have hOutput : Graph C.operator (W v) (W b + m • W v) := by
    apply (hC.2 _ _).mp
    exact hAffine.congr_of_eventuallyEq (Eventually.of_forall fun s => hW s v)
  have hShift := (shiftGraph C (-m) _ _).mpr hOutput
  simpa only [sub_eq_add_neg, neg_smul, add_neg_cancel_right] using hShift

/-- The signed comparison on a prepared control uses the original full
load, its inverse on the original state, and the actual signed wait.
The comparison unitary must act also on the inverse-probe graph columns. -/
theorem loadedControlFirstGraph_of_signedWait (T : Control p w A a n)
    (R t : ℝ) (f : Amp) (s : Amp) (hs : recentered T.diff x R s) (e : ℝ) :
    let L := length c R
    let U := loadOrder w R (A.y a) s (multiplier T.diff T.mass • T.velocity)
    let ρ := calibrationTransport U.symm (T.ρ R)
    let V := U.trans (x.wait (L * (t - a)))
    let B := w.freeΦ (dilate L ((A.tangent a t).inverse f))
    let C := w.Φ (dilate L f)
    (∀ q, Amplitude q → ρ.read (unitaryOp (x.F.D (dilate L q))) =
      Complex.exp (-(gaussian p n (A.tangent a p.date) q / 2 : ℝ) : ℂ)) →
    ∀ (W : Unitary x.H x.H) (m : ℝ) (b : ℕ → x.H.E)
      (r k z : lp (fun _ : ℕ => x.H.E) 2),
      (∀ j, Graph B.operator (ρ.vec j) (b j)) →
      (∀ j, Graph (C.mult fun u => ((u - m : ℝ) : ℂ))
        (V (ρ.vec j) - W (ρ.vec j)) (r j)) →
      (∀ j, Graph (C.mult fun u => ((u - m : ℝ) : ℂ))
        (W (ρ.vec j)) (W (b j) + k j)) →
      (∀ j, z j = W (b j) - V (b j)) →
      ‖r‖ + ‖k‖ + ‖z‖ ≤ e → loadedControlFirstGraph T R t f e := by
  intro L U ρ V B C hρ W m b r k z hb hr hk hz hPrice
  obtain ⟨d, hd, hSum, hBound⟩ := signedWait_graph_defect V W C m ρ.vec b r k z hr hk hz
  exact ⟨s, hs, hρ, m, b, d, hb, hd, hSum, hBound.trans
    (pow_le_pow_left₀ (by positivity) hPrice 2)⟩

end QG.Scalar.Geometry
