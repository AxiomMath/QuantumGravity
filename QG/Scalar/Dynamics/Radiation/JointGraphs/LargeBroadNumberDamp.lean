import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

/-! Two count dampings of a Weyl displacement on the physical Fock space. -/

noncomputable section
open Set Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry.PhysicalNumberWindow
open private damp_coherent damp_norm dampSymbol_bb undoSymbol undoSymbol_bb damp_undo number_graph_split
  from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

set_option autoImplicit false

variable {H : Hilbert} {hbar : ℝ}

private theorem damp_displacement_damp (F : Fock H hbar) {g : Amp} (hg : Amplitude g)
    (v : H.E) :
    damp F (1/2) (F.D g (damp F (1/2) v)) =
      (Real.exp (-(3/10) * (normAmp g)^2) : ℂ) •
        F.D ((2/5 : ℝ) • g) (damp F (1/4) (F.D ((2/5 : ℝ) • g) v)) := by
  let U (f : Amp) : Op H := (F.D f).toContinuousLinearEquiv.toContinuousLinearMap
  let a : ℂ := (1/2 : ℝ)
  let b : ℂ := (1/4 : ℝ)
  let α : ℂ := (2/5 : ℝ)
  let z := α • g
  let C : ℂ := Real.exp (-(3/10) * (normAmp g)^2)
  have hz : Amplitude z := amplitude_smul α hg
  change damp F (1/2) (F.D g (damp F (1/2) v)) =
    C • F.D z (damp F (1/4) (F.D z v))
  have heq : damp F (1/2) * U g * damp F (1/2) = C • (U z * damp F (1/4) * U z) := by
    let e := fun f : {f : Amp // Amplitude f} => F.expVec f.1
    have hTotal : Total e := by
      apply (totalSpan e).mpr
      rw [show Set.range e = F.expVec '' {f | Amplitude f} by
        ext u
        exact ⟨fun ⟨f, hf⟩ => ⟨f.1, f.2, hf⟩, fun ⟨f, hf, hu⟩ => ⟨⟨f, hf⟩, hu⟩⟩]
      exact F.total
    apply onTotal hTotal
    intro f
    let u : Amp := f.1
    let w : Amp := b • (z + u)
    have hu : Amplitude u := f.2
    have hau : Amplitude (a • u) := amplitude_smul a hu
    have hw : Amplitude w := amplitude_smul b (amplitude_add hz hu)
    change damp F (1/2) (F.D g (damp F (1/2) (F.expVec u))) =
      C • F.D z (damp F (1/4) (F.D z (F.expVec u)))
    rw [damp_coherent F (by norm_num : (0:ℝ) < 1/2) (by norm_num) hu,
      F.ordinary _ _ hg hau, map_smul,
      damp_coherent F (by norm_num : (0:ℝ) < 1/2) (by norm_num) (amplitude_add hg hau),
      F.ordinary _ _ hz hu, map_smul,
      damp_coherent F (by norm_num : (0:ℝ) < 1/4) (by norm_num) (amplitude_add hz hu),
      map_smul, F.ordinary _ _ hz hw]
    have hArg : a • (g + a • u) = z + w := by
      dsimp only [w, z]
      rw [smul_add, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      congr 1 <;> (congr 1; dsimp only [a,b,α]; push_cast; norm_num)
    have hMix : pairAmp z w = α*b*(α * pairAmp g g + pairAmp g u) := by
      dsimp only [w, z]
      rw [pair_smul_left, show starRingEnd ℂ α = α by dsimp only [α]; exact Complex.conj_ofReal _, pair_smul_right,
        pair_add_right hz hu hg, pair_smul_right]
      ring
    rw [hArg, smul_smul, smul_smul, show C = Complex.exp (-(3/10) * ((normAmp g : ℂ)^2)) by
      dsimp only [C]; rw [Complex.ofReal_exp]; push_cast; ring,
      ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg (fun t : ℂ => t • F.expVec (z+w))
    apply congrArg Complex.exp
    rw [hMix]
    simp only [z, pair_smul_left, pair_smul_right, α, a, b, Complex.conj_ofReal]
    rw [← pair_norm_sq hg]
    push_cast
    ring
  exact DFunLike.congr_fun heq v

private theorem undo_bound (F : Fock H hbar) {K : ℝ} (hK : 0 ≤ K) (v : H.E) :
    ‖F.number.bounded (undoSymbol (1/2) K) v‖ ≤ 2^K * ‖v‖ := by
  obtain ⟨hB, hPt⟩ := undoSymbol_bb (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hK
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (boundedNorm _ hB (by positivity) hPt) (norm_nonneg _)) |>.trans_eq ?_
  norm_num

private theorem undo_after_damp (F : Fock H hbar) {K : ℝ} (hK : 0 ≤ K) (v : H.E) :
    F.number.bounded (undoSymbol (1/2) K) (damp F (1/2) v) = F.number.P (Iic K) v := by
  have hD := dampSymbol_bb (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have hU := (undoSymbol_bb (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hK).1
  rw [Geometry.PhysicalNumberWindow.damp, boundedMul _ hU hD, mul_comm, ← boundedMul _ hD hU]
  exact damp_undo F (by norm_num) (by norm_num) hK v

/-- Input count tails have graph cost and the low input and output counts
are separated by exponential damping across the original displacement. -/
theorem broad_displaced_count_bound (F : Fock H hbar) {g : Amp} (hg : Amplitude g)
    {K G : ℝ} (hK : 0 ≤ K) {p : ℕ} {v : H.E} (hv : F.number.graphBound p v G) :
    ‖F.number.P (Iic K) (F.D g v)‖ ≤
      ((1+K)^(-(p:ℝ)) + 2^(2*K) * Real.exp (-(3/10) * (normAmp g)^2)) * G := by
  let N := F.number
  let P := N.P (Iic K)
  let W := F.D g
  let w := N.bounded (undoSymbol (1/2) K) v
  have hGraph := number_graph_split F hK hv
  have hLow : ‖P (W (P v))‖ ≤ 2^(2*K) * Real.exp (-(3/10) * (normAmp g)^2) * G := by
    dsimp only [P,N,W]
    rw [← undo_after_damp F hK, ← damp_undo F (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hK v]
    change ‖F.number.bounded (undoSymbol (1/2) K) (damp F (1/2) (F.D g (damp F (1/2) w)))‖ ≤ _
    refine (undo_bound F hK _).trans ?_
    rw [damp_displacement_damp F hg, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), LinearIsometryEquiv.norm_map]
    have hD : ‖damp F (1/4) (F.D ((2/5 : ℝ) • g) w)‖ ≤ ‖w‖ := by
      refine ((damp F (1/4)).le_of_opNorm_le (damp_norm F (by norm_num) (by norm_num)) _).trans_eq ?_
      rw [one_mul, LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD.trans
      ((undo_bound F hK v).trans (mul_le_mul_of_nonneg_left hGraph.1 (by positivity))))
      (Real.exp_nonneg _)) (by positivity)).trans_eq ?_
    rw [show 2*K = K+K by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    ring
  have hHigh : ‖P (W (v-P v))‖ ≤ (1+K)^(-(p:ℝ)) * G := by
    have hP (u : H.E) : ‖P u‖ ≤ ‖u‖ := by
      dsimp only [P]
      rw [← boundedInd N measurableSet_Iic]
      simpa only [one_mul] using (N.bounded (ind (Iic K))).le_of_opNorm_le
        (boundedNorm N (indBB measurableSet_Iic) zero_le_one
          (fun r => by by_cases hr : r ∈ Iic K <;> simp [ind, hr])) u
    exact (hP _).trans (by simpa only [LinearIsometryEquiv.norm_map] using hGraph.2)
  change ‖P (W v)‖ ≤ _
  rw [show P (W v) = P (W (v-P v)) + P (W (P v)) by rw [← map_add, ← map_add, sub_add_cancel]]
  exact (norm_add_le _ _).trans ((add_le_add hHigh hLow).trans_eq (by ring))

end QG.Scalar.Dynamics.Radiation
