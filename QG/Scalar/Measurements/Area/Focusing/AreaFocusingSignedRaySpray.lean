import QG.Scalar.Fields.Reconstruction.CausalNormal

/-! Joint regularity of the geodesic spray with signed amplitude as a frozen state. -/

noncomputable section

open Set Matrix
open QG.ScalarModel QG.Scalar.Fields QG.Scalar.Geometry.Gauge
open scoped ContDiff

namespace QG.Scalar.Laboratory

private theorem signedSpatialD4_contDiffOn {V : Set (ℝ × Four)} (hV : IsOpen V)
    {n : ℕ} {f : ℝ × Four → ℝ} (hf : ContDiffOn ℝ (n+1 : ℕ) f V) (i : Index) :
    ContDiffOn ℝ n (fun p : ℝ × Four => d4 (fun x => f (p.1,x)) i p.2) V := by
  apply ((hf.fderivWithin hV.uniqueDiffOn (by exact_mod_cast Nat.le_refl (n+1))).clm_apply
    (contDiffOn_const (c := ((0 : ℝ),unit4 i)))).congr
  intro p hp
  have hfd : DifferentiableAt ℝ f p :=
    (hf.contDiffAt (hV.mem_nhds hp)).differentiableAt (by positivity)
  have hSlice : HasFDerivAt (fun x : Four => (p.1,x))
      ((0 : Four →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Four)) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have h := hfd.hasFDerivAt.comp p.2 hSlice
  rw [d4,fderivWithin_of_isOpen hV hp]
  change fderiv ℝ (f ∘ fun x : Four => (p.1,x)) p.2 (unit4 i) = _
  rw [h.fderiv]
  rfl

private theorem familyDet_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {n : ℕ} {G : E → Tensor}
    (hG : ∀ i j, ContDiffOn ℝ n (fun p => G p i j) V) :
    ContDiffOn ℝ n (fun p => (G p).det) V := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro e _
  apply contDiffOn_const.mul
  exact contDiffOn_prod fun i _ => hG (e i) i

private theorem signedMetricInverse_contDiffOn {V : Set (ℝ × Four)} {n : ℕ}
    {g : ℝ → Metric4} (hg : ∀ i j, ContDiffOn ℝ n (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0) (i j : Index) :
    ContDiffOn ℝ n (fun p : ℝ × Four => (g p.1 p.2)⁻¹ i j) V := by
  have hMinor (a b : Index) : ContDiffOn ℝ n
      (fun p : ℝ × Four => ((g p.1 p.2).updateRow j (Pi.single i 1)) a b) V := by
    by_cases ha : a = j
    · subst a
      simpa only [Matrix.updateRow_self] using
        (contDiffOn_const (c := (Pi.single i (1 : ℝ) : Index → ℝ) b))
    · simpa only [Matrix.updateRow_ne ha] using hg a b
  apply (((familyDet_contDiffOn hg).inv hInv).mul (familyDet_contDiffOn hMinor)).congr
  intro p _
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  rfl

/-- Spatial Christoffel coefficients of the actual parameterized metrics.
The derivative differentiates only in the spacetime slot. -/
theorem signedMetricConnection_contDiffOn {V : Set (ℝ × Four)} (hV : IsOpen V)
    {n : ℕ} {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (n+1 : ℕ) (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0) (i j k : Index) :
    ContDiffOn ℝ n (fun p : ℝ × Four => connection (g p.1) p.2 i j k) V := by
  have hi := signedMetricInverse_contDiffOn
    (fun a b => (hg a b).of_le (by exact_mod_cast Nat.le_succ n)) hInv
  simp only [connection]
  apply ContDiffOn.div_const
  apply ContDiffOn.sum
  intro a _
  exact (hi i a).mul (((signedSpatialD4_contDiffOn hV (hg a k) j).add
    (signedSpatialD4_contDiffOn hV (hg a j) k)).sub (signedSpatialD4_contDiffOn hV (hg j k) a))

/-- The actual affine spray, with zero derivative for the signed amplitude. -/
def signedGeodesicSpray (g : ℝ → Metric4) (z : (ℝ × Four) × Four) : (ℝ × Four) × Four :=
  let w := geodesicSpray (g z.1.1) (z.1.2,z.2)
  ((0,w.1),w.2)

/-- A nondegenerate joint `C^(n+1)` family of metrics gives a joint `C^n`
signed spray over the open nondegenerate spacetime-amplitude set. -/
theorem signedGeodesicSpray_contDiffOn {V : Set (ℝ × Four)} (hV : IsOpen V)
    {n : ℕ} {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (n+1 : ℕ) (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0) :
    ContDiffOn ℝ n (signedGeodesicSpray g) (V ×ˢ univ) := by
  change ContDiffOn ℝ n
    (fun z : (ℝ × Four) × Four => ((0,z.2),-connectionAlong (g z.1.1) z.1.2 z.2 z.2))
      (V ×ˢ univ)
  refine (contDiffOn_const.prodMk contDiff_snd.contDiffOn).prodMk ?_
  apply ContDiffOn.neg
  have hΓ (i j k : Index) : ContDiffOn ℝ n (fun z : (ℝ × Four) × Four =>
      connection (g z.1.1) z.1.2 i j k) (V ×ˢ univ) :=
    (signedMetricConnection_contDiffOn hV hg hInv i j k).comp contDiff_fst.contDiffOn
      (fun _ hz => hz.1)
  have hv (j : Index) : ContDiffOn ℝ n (fun z : (ℝ × Four) × Four =>
      at4 z.2 j) (V ×ˢ univ) := by
    simp_rw [← coordinate_apply]
    exact ((coordinate j).contDiff.comp contDiff_snd).contDiffOn
  have hSum (i : Index) : ContDiffOn ℝ n (fun z : (ℝ × Four) × Four =>
      ∑ j, ∑ k, connection (g z.1.1) z.1.2 i j k * at4 z.2 j * at4 z.2 k) (V ×ˢ univ) :=
    ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => ((hΓ i j k).mul (hv j)).mul (hv k)
  unfold connectionAlong
  apply ContDiffOn.sum
  intro i _
  simp_rw [← connectionAlong_at4,connectionAlong_entries]
  exact (hSum i).smul (contDiffOn_const (c := unit4 i))

end QG.Scalar.Laboratory
