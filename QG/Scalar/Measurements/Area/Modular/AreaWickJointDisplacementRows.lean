import QG.Scalar.Measurements.Area.Modular.AreaWickAnnihilationGraph
import QG.Scalar.Measurements.Area.Modular.AreaWickJointLabelRows
import QG.Scalar.Measurements.Area.Modular.AreaWickJointRemovalParseval

/-! Transport of the joint half graph by the literal outer Weyl displacement. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields
open QG.Boson.Removal
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

variable {H : Hilbert}

/-- Weyl transport adds the coherent coefficient to the normalized
annihilation row, including for a complex displacement label. -/
theorem areaWick_displacement_annihilation_row (S : Sectors H)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    {X Y : Spectrum H} (hX : Stone X (fun t => S.displacement (t • f)))
    (hY : Stone Y (fun t => S.displacement (t • (Complex.I • f))))
    {v a b : H.E} (ha : Graph X.operator v a) (hb : Graph Y.operator v b) :
    ∃ a' b', Graph X.operator (S.displacement g v) a' ∧
      Graph Y.operator (S.displacement g v) b' ∧
      (1/2 : ℂ) • (b' - Complex.I • a') =
        S.displacement g ((1/2 : ℂ) • (b - Complex.I • a) + pairAmp f g • v) := by
  let W := S.displacement g
  let x : ℝ := 2 * (pairAmp g f).im
  let y : ℝ := 2 * (pairAmp g (Complex.I • f)).im
  refine ⟨W (a + x • v), W (b + y • v),
    weyl_graph (fun ha hb z => S.displacement_mul ha hb z) S.displacement_zero hX hf hg ha,
    weyl_graph (fun ha hb z => S.displacement_mul ha hb z) S.displacement_zero hY
      (amplitude_smul _ hf) hg hb, ?_⟩
  have hCoef : (1/2 : ℂ) * ((y : ℂ) - Complex.I * (x : ℂ)) = pairAmp f g := by
    rw [← pair_conj]
    apply Complex.ext <;>
      simp [x, y, pair_smul_right, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im]
  change (1/2 : ℂ) • (W (b + y • v) - Complex.I • W (a + x • v)) =
    W ((1/2 : ℂ) • (b - Complex.I • a) + pairAmp f g • v)
  rw [← map_smul, ← map_sub, ← map_smul]
  congr 1
  rw [← hCoef, ← Complex.coe_smul x, ← Complex.coe_smul y]
  simp only [smul_add, smul_sub, mul_smul, sub_smul]
  abel

/-- Joint Parseval on the graph of the shifted number plus momentum
operator, with every chosen Stone output certified by its graph. -/
theorem areaWick_joint_annihilation_rows_of_graph (S : Sectors H) (b : WhiteBasis)
    (X Y : ℕ → Spectrum H)
    (hModes : ∀ i, Amplitude (areaWickJointMode b i) ∧
      Amplitude (weightAmp (labelWeight 1) (areaWickJointMode b i)))
    (hX : ∀ i, Stone (X i) (fun t => S.displacement (t • areaWickJointMode b i)))
    (hY : ∀ i, Stone (Y i) (fun t => S.displacement (t • (Complex.I • areaWickJointMode b i))))
    {v y : H.E} (hy : Graph ((S.jointEnergy 1 1).power 1) v y)
    (a d : ℕ → H.E) (ha : ∀ i, Graph (X i).operator v (a i))
    (hd : ∀ i, Graph (Y i).operator v (d i)) :
    HasSum (fun i => ‖(1/2 : ℂ) • (d i - Complex.I • a i)‖^2)
      ((⟪v,y⟫_ℂ).re - ‖v‖^2) := by
  let E := S.jointEnergy 1 1
  have hE : E.nonnegative := (S.jointScale zero_lt_one zero_le_one).nonnegative
  have hv := (graphInverse_iff hE 1 v y).mp (by simpa only [Nat.cast_one] using hy)
  obtain ⟨A, B, hA, hB, hSum⟩ := areaWick_joint_annihilation_rows S b X Y hModes hX hY
  have h := hSum y
  have hDiag : (⟪v,v⟫_ℂ).re = ‖v‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [← hv, inner_sub_right, Complex.sub_re, hDiag] at h
  exact h.congr_fun fun i => by
    rw [graphUnique (ha i) (hv.symm ▸ hA i y), graphUnique (hd i) (hv.symm ▸ hB i y)]

/-- The quantitative half-graph price of the outer displacement uses
only its square-root weighted label. The two first graph inputs certify
domain membership and carry no quantitative bound. -/
theorem areaWick_displacement_jointHalfGraph_of_rows (S : Sectors H) (b : WhiteBasis)
    (X Y : ℕ → Spectrum H)
    (hModes : ∀ i, Amplitude (areaWickJointMode b i) ∧
      Amplitude (weightAmp (labelWeight 1) (areaWickJointMode b i)))
    (hX : ∀ i, Stone (X i) (fun t => S.displacement (t • areaWickJointMode b i)))
    (hY : ∀ i, Stone (Y i) (fun t => S.displacement (t • (Complex.I • areaWickJointMode b i))))
    {g : Amp} (hg : Amplitude g)
    (hgW : Amplitude (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g))
    {v y y' z : H.E} (hy : Graph ((S.jointEnergy 1 1).power 1) v y)
    (hy' : Graph ((S.jointEnergy 1 1).power 1) (S.displacement g v) y')
    (hz : Graph ((S.jointEnergy 1 1).power (1/2)) v z) :
    (S.jointEnergy 1 1).graphBound (1/2) (S.displacement g v)
      (Real.sqrt (2 * ‖z‖^2 +
        4 * normAmp (weightAmp (fun k => Real.sqrt (areaWickJointLeg k)) g)^2 * ‖v‖^2)) := by
  let E := S.jointEnergy 1 1
  let G₁ := graphInverse E 1
  have hE : E.nonnegative := (S.jointScale zero_lt_one zero_le_one).nonnegative
  have hv : v = G₁ y :=
    (graphInverse_iff hE 1 v y).mp (by simpa only [Nat.cast_one] using hy)
  obtain ⟨A, B, hA, hB, _⟩ := areaWick_joint_annihilation_rows S b X Y hModes hX hY
  let a (i : ℕ) := A i y
  let d (i : ℕ) := B i y
  have ha (i : ℕ) : Graph (X i).operator v (a i) := hv.symm ▸ hA i y
  have hd (i : ℕ) : Graph (Y i).operator v (d i) := hv.symm ▸ hB i y
  choose a' d' ha' hd' hRow using fun i =>
    areaWick_displacement_annihilation_row S (hModes i).1 hg (hX i) (hY i) (ha i) (hd i)
  let q (i : ℕ) := (1/2 : ℂ) • (d i - Complex.I • a i)
  obtain ⟨G, hG, hSum⟩ := areaWick_joint_label_rows b hgW
  have hIn := areaWick_joint_annihilation_rows_of_graph S b X Y hModes hX hY hy a d ha hd
  have hOut := areaWick_joint_annihilation_rows_of_graph S b X Y hModes hX hY hy' a' d' ha' hd'
  have hPt (i : ℕ) : ‖(1/2 : ℂ) • (d' i - Complex.I • a' i)‖^2 ≤
      2 * ‖q i‖^2 + (2 * ‖v‖^2) * ‖pairAmp (areaWickJointMode b i) g‖^2 := by
    rw [hRow i, LinearIsometryEquiv.norm_map]
    change ‖q i + pairAmp (areaWickJointMode b i) g • v‖^2 ≤ _
    let u := pairAmp (areaWickJointMode b i) g • v
    calc
      _ ≤ (‖q i‖ + ‖u‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * ‖q i‖^2 + 2 * ‖u‖^2 := by
        nlinarith [sq_nonneg (‖q i‖ - ‖u‖)]
      _ = _ := by simp only [u, norm_smul, mul_pow]; ring
  have hS := hasSum_le hPt hOut ((hIn.mul_left 2).add (hSum.mul_left (2 * ‖v‖^2)))
  obtain ⟨w, hw, hwN⟩ := areaWick_halfGraph_diag hE hy'
  obtain ⟨z', hz', hzN⟩ := areaWick_halfGraph_diag hE hy
  rw [← graphUnique hz hz'] at hzN
  rw [← hwN, ← hzN, LinearIsometryEquiv.norm_map] at hS
  refine ⟨w, hw, Real.le_sqrt_of_sq_le ?_⟩
  have hGN := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * ‖v‖^2 by positivity)
  linarith [sq_nonneg ‖v‖]

end QG.Scalar.Laboratory
