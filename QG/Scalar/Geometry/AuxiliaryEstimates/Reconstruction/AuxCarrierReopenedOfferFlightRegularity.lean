import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierOfferEndJet
import QG.Scalar.Geometry.Spacetime.ADMDerivatives

/-! Higher spatial regularity of the canonical fixed-slice ADM readouts. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian
open QG.Scalar.Geometry.ADM
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem lapseOf_eq_det_ratio (g : Tensor) :
    lapseOf g = Real.sqrt (-g.det / (spatialBlock g).det) := by
  have he : g⁻¹ 0 0 = (spatialBlock g).det / g.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]
  rw [lapseOf, he, inv_div, neg_div]

private theorem det_contDiffAt {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : ScalarModel.Four → Matrix ι ι ℝ} {p : ScalarModel.Four} {n : ℕ}
    (h : ∀ i j, ContDiffAt ℝ n (fun q => H q i j) p) :
    ContDiffAt ℝ n (fun q => (H q).det) p := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_prod fun i _ => h (σ i) i)

private theorem flight_adm_regularAt {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {p : ScalarModel.Four} (h : Lab.Flight c Z I q) (hp : p.1 ∈ I) (n : ℕ) :
    ContDiffAt ℝ n (fun y => lapseOf (Z.1 y)) p ∧
    (∀ i, ContDiffAt ℝ n (fun y => shiftOf (Z.1 y) i) p) ∧
    (∀ i j, ContDiffAt ℝ n (fun y => densitized c Z.1 y i j) p) ∧
    ContDiffAt ℝ n (scalarPi Z) p := by
  let g := Z.1
  let H := fun y => spatialBlock (g y)
  let N := fun y => lapseOf (g y)
  let V := fun y i => shiftOf (g y) i
  obtain ⟨_,hDef,hDet⟩ := h.signature p hp
  have hg (i j : Index) : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) (fun y => g y i j) p := h.metric p hp i j _
  have hG (i j : Axis) : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) (fun y => H y i j) p := hg i.succ j.succ
  have hlow : (n : ℕ∞ω) ≤ ↑(n+1) := by exact_mod_cast Nat.le_succ n
  have hNpos : 0 < N p := by
    change 0 < lapseOf (g p)
    rw [lapseOf_eq_det_ratio]
    exact Real.sqrt_pos.mpr (div_pos (neg_pos.mpr hDet) hDef.det_pos)
  have hNL : ContDiffAt ℝ n N p := by
    change ContDiffAt ℝ n (fun y => lapseOf (g y)) p
    simp only [lapseOf_eq_det_ratio]
    refine ContDiffAt.sqrt ((det_contDiffAt (fun i j => (hg i j).of_le hlow)).neg.div
      (det_contDiffAt (fun i j => (hG i j).of_le hlow)) hDef.det_pos.ne') ?_
    exact (div_pos (neg_pos.mpr hDet) hDef.det_pos).ne'
  have hInv (i j : Axis) : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) (fun y => (H y)⁻¹ i j) p :=
    contDiffAt_mat3_iff.mp
      (mat3_inv_smooth_at (contDiffAt_mat3_iff.mpr hG) (isUnit_iff_ne_zero.mpr hDef.det_pos.ne')) i j
  have hV (i : Axis) : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) (fun y => V y i) p := by
    change ContDiffAt ℝ (↑(n+1) : ℕ∞ω) (fun y => ∑ j : Axis, (H y)⁻¹ i j * g y 0 j.succ) p
    exact ContDiffAt.sum fun j _ => (hInv i j).mul (hg 0 j.succ)
  have hD {f : Function4} (hf : ContDiffAt ℝ (↑(n+1) : ℕ∞ω) f p) (k : Index) :
      ContDiffAt ℝ n (d4 f k) p :=
    (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiffAt_const
  have hVol : ContDiffAt ℝ n (fun y => Real.sqrt (H y).det) p :=
    (det_contDiffAt (fun i j => (hG i j).of_le hlow)).sqrt hDef.det_pos.ne'
  have hK (i j : Axis) : ContDiffAt ℝ n (fun y => Kslice g y i j) p := by
    have hDg := hD (hg i.succ j.succ)
    simp only [Kslice, Matrix.of_apply]
    exact ((hDg 0).sub (ContDiffAt.sum fun k _ =>
      ((((hV k).of_le hlow).mul (hDg k.succ)).add (((hG k j).of_le hlow).mul (hD (hV k) i.succ))).add
        (((hG i k).of_le hlow).mul (hD (hV k) j.succ)))).div
      (contDiffAt_const.mul hNL) (mul_ne_zero (by norm_num) hNpos.ne')
  have hI (i j : Axis) : ContDiffAt ℝ n (fun y => (H y)⁻¹ i j) p := (hInv i j).of_le hlow
  refine ⟨hNL,fun i => (hV i).of_le hlow,fun i j => ?_,?_⟩
  · simp only [densitized, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, dot3, Matrix.mul_apply]
    exact (hVol.div_const c.gamma).mul
      ((ContDiffAt.sum fun k _ => (ContDiffAt.sum fun l _ => (hI i l).mul (hK l k)).mul (hI k j)).sub
        ((ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => (hI k l).mul (hK k l)).mul (hI i j)))
  · have hφ := hD (h.scalar p hp (n+1))
    exact (hVol.div hNL hNpos.ne').mul
      ((hφ 0).sub (ContDiffAt.sum fun i _ => ((hV i).of_le hlow).mul (hφ i.succ)))

/-- Every finite order of the fixed-slice canonical ADM readouts, including
the momentum densities. The phase and time are fixed. -/
theorem flight_offerDensity_regular_orders {c : Constants} {Z : Development} {I : Set ℝ}
    {q : ScalarModel.Four} {t : ℝ} (h : Lab.Flight c Z I q) (ht : t ∈ I) (n : ℕ) :
    ContDiff ℝ n (fun x => (offerDensityValues Z (t,x)).lapseCorrection) ∧
    (∀ i, ContDiff ℝ n (fun x => (offerDensityValues Z (t,x)).shift i)) ∧
    (∀ i j, ContDiff ℝ n (fun x => (offerDensityRates c Z (t,x)).momentum i j)) ∧
    ContDiff ℝ n (fun x => (offerDensityRates c Z (t,x)).scalarMomentum) := by
  have hSlice (x : Space3) : ContDiffAt ℝ n (fun y : Space3 => (t,y)) x :=
    contDiffAt_const.prodMk contDiffAt_id
  exact ⟨contDiff_iff_contDiffAt.mpr (fun x =>
    (((flight_adm_regularAt (p := (t,x)) h ht n).1).comp x (hSlice x)).sub contDiffAt_const),
    fun i => contDiff_iff_contDiffAt.mpr (fun x =>
      ((flight_adm_regularAt (p := (t,x)) h ht n).2.1 i).comp x (hSlice x)),
    fun i j => contDiff_iff_contDiffAt.mpr (fun x =>
      ((flight_adm_regularAt (p := (t,x)) h ht n).2.2.1 i j).comp x (hSlice x)),
    contDiff_iff_contDiffAt.mpr (fun x =>
      (flight_adm_regularAt (p := (t,x)) h ht n).2.2.2.comp x (hSlice x))⟩

end QG.Scalar.Geometry.AuxiliaryPrice
