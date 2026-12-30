import QG.Scalar.Measurements.NullFaces.Charts.FaceKomarCut

/-! First-jet formula and estimates for the literal Komar cut density. -/

noncomputable section

open MeasureTheory Metric
open QG.ScalarModel QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (matrixD_apply)
open scoped Matrix.Norms.Frobenius Topology

namespace QG.Scalar.Laboratory

open private densityInv from QG.Scalar.Geometry.Spacetime.ScalarDivergence
open private massElement_ray from QG.Scalar.Fields.Reconstruction.StressVariation

set_option autoImplicit false

/-- Variation of the inverse metric multiplied by the metric volume density. -/
def faceKomarDensityInvRate (g m : Metric4) (p : Four) (i j : Index) : ℝ :=
  massElement (g p) *
    ((contract (m p) (g p)⁻¹ / 2) * (g p)⁻¹ i j - raise (g p) (m p) i j)

/-- Variation of the covariant derivative of the fixed displacement. -/
def faceKomarVectorDerivativeRate (g m : Metric4) (X : Four → Four) (i a : Index)
    (p : Four) : ℝ :=
  ∑ k, connectionVariation g m p a i k * at4 (X p) k

private theorem faceKomarVariation_firstJet {c : Constants} {g m : Metric4} {X : Four → Four}
    {p : Four} (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => m q i j) p) (hms : (m p).IsSymm)
    (hd : (g p).det < 0) (a b : Index) :
    faceKomarVariation c g m X a b p = c.gamma⁻¹ *
      ∑ k, (faceKomarDensityInvRate g m p b k * faceVectorDerivative g X k a p +
        densityInv g p b k * faceKomarVectorDerivativeRate g m X k a p -
        (faceKomarDensityInvRate g m p a k * faceVectorDerivative g X k b p +
          densityInv g p a k * faceKomarVectorDerivativeRate g m X k b p)) := by
  have hUnit : IsUnit (g p).det := isUnit_iff_ne_zero.mpr hd.ne
  have hW (i j : Index) :
      HasDerivAt (fun t => densityInv (affineMetric g m t) p i j)
        (faceKomarDensityInvRate g m p i j) 0 := by
    have h := (massElement_ray (g p) (m p) hms hd).mul
      (hasDerivAt_inverseMetric_entry (g p) (m p) hUnit i j)
    simp only [Matrix.neg_apply, zero_smul, add_zero] at h
    convert h using 1
    · rfl
    · unfold faceKomarDensityInvRate
      ring
  have hX (i j : Index) :
      HasDerivAt (fun t => faceVectorDerivative (affineMetric g m t) X i j p)
        (faceKomarVectorDerivativeRate g m X i j p) 0 := by
    unfold faceVectorDerivative faceKomarVectorDerivativeRate
    exact (HasDerivAt.fun_sum fun k _ =>
      (hasDerivAt_connection_affine hg hm hUnit j i k).mul_const (at4 (X p) k)).const_add _
  unfold faceKomarVariation faceKomarDensity
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hW b k).mul (hX k a)).sub ((hW a k).mul (hX k b))).const_mul c.gamma⁻¹
  simpa only [affineMetric_zero, Pi.mul_apply, Pi.sub_apply, add_comm] using h.deriv

/-- The exactly varied cut density uses the metric and perturbation first
jets and the displacement first jet. The scalar perturbation enters through
its value in the original potential. -/
theorem faceKomarCutDensity_firstJet {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p)
    (hms : (u.1 p).IsSymm) (hd : (g p).det < 0) (a b : Index) :
    faceKomarCutDensity c g φ u X a b p =
      c.gamma⁻¹ *
        (∑ k, (faceKomarDensityInvRate g u.1 p b k * faceVectorDerivative g X k a p +
          densityInv g p b k * faceKomarVectorDerivativeRate g u.1 X k a p -
          (faceKomarDensityInvRate g u.1 p a k * faceVectorDerivative g X k b p +
            densityInv g p a k * faceKomarVectorDerivativeRate g u.1 X k b p))) +
      (at4 (X p) a * einsteinScalarBoundaryFlux c g φ u b p -
        at4 (X p) b * einsteinScalarBoundaryFlux c g φ u a p) := by
  rw [faceKomarCutDensity, faceKomarVariation_firstJet hg hm hms hd]

private theorem abs_add_le_of_bounds {a b A B : ℝ} (hA : |a| ≤ A) (hB : |b| ≤ B) :
    |a + b| ≤ A + B :=
  (abs_add_le ..).trans (add_le_add hA hB)

private theorem abs_sub_le_of_bounds {a b A B : ℝ} (hA : |a| ≤ A) (hB : |b| ≤ B) :
    |a - b| ≤ A + B :=
  (abs_sub ..).trans (add_le_add hA hB)

private theorem abs_mul_le_of_bounds {a b A B : ℝ} (hA : |a| ≤ A) (hB : |b| ≤ B) :
    |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul hA hB (abs_nonneg _) ((abs_nonneg _).trans hA)

private theorem abs_sum4_le_of_bounds {f : Index → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ 4 * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ i, |f i|) ≤ ∑ _ : Index, B := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp


private theorem abs_raise_le {G M : Tensor} {B H : ℝ}
    (hI : ∀ i j, |G⁻¹ i j| ≤ B) (hH : ∀ i j, |M i j| ≤ H) (i j : Index) :
    |raise G M i j| ≤ 16 * B ^ 2 * H := by
  simp only [raise, Matrix.mul_apply]
  calc
    _ ≤ 4 * ((4 * (B * H)) * B) := abs_sum4_le_of_bounds fun k =>
      abs_mul_le_of_bounds (abs_sum4_le_of_bounds fun l => abs_mul_le_of_bounds (hI i l) (hH l k))
        (hI k j)
    _ = _ := by ring

private theorem faceKomarCutDensity_abs_le_connection {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {X : Four → Four} {p : Four} {B V D H CΓ Ψ : ℝ}
    (hγ : |c.gamma⁻¹| ≤ B) (hρ : |massElement (g p)| ≤ B)
    (hI : ∀ i j, |(g p)⁻¹ i j| ≤ B) (hΦ : ∀ i, |d4 φ i p| ≤ B)
    (hV : ∀ i, |at4 (X p) i| ≤ V)
    (hDX : ∀ i j, |faceVectorDerivative g X i j p| ≤ D)
    (hH : ∀ i j, |u.1 p i j| ≤ H)
    (hConnRate : ∀ a i j, |connectionVariation g u.1 p a i j| ≤ CΓ)
    (hΨ : |u.2 p| ≤ Ψ)
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p)
    (hms : (u.1 p).IsSymm) (hd : (g p).det < 0) (a b : Index) :
    |faceKomarCutDensity c g φ u X a b p| ≤
      192 * B ^ 4 * D * H + 96 * B ^ 3 * V * CΓ + 8 * B ^ 3 * V * Ψ := by
  have hContract : |contract (u.1 p) (g p)⁻¹| ≤ 16 * B * H := by
    unfold contract
    calc
      _ ≤ 4 * (4 * (H * B)) := abs_sum4_le_of_bounds fun i =>
        abs_sum4_le_of_bounds fun j => abs_mul_le_of_bounds (hH i j) (hI i j)
      _ = _ := by ring
  have hW (i j : Index) : |densityInv g p i j| ≤ B ^ 2 := by
    simp only [densityInv, Matrix.smul_apply, smul_eq_mul, pow_two]
    exact abs_mul_le_of_bounds hρ (hI i j)
  have hWrate (i j : Index) : |faceKomarDensityInvRate g u.1 p i j| ≤ 24 * B ^ 3 * H := by
    have hHalf : |contract (u.1 p) (g p)⁻¹ / 2| ≤ (16 * B * H) / 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact div_le_div_of_nonneg_right hContract (by norm_num)
    unfold faceKomarDensityInvRate
    calc
      _ ≤ B * (((16 * B * H) / 2) * B + 16 * B ^ 2 * H) :=
        abs_mul_le_of_bounds hρ (abs_sub_le_of_bounds (abs_mul_le_of_bounds hHalf (hI i j)) (abs_raise_le hI hH i j))
      _ = _ := by ring
  have hDXrate (i a : Index) : |faceKomarVectorDerivativeRate g u.1 X i a p| ≤ 4 * (CΓ * V) := by
    unfold faceKomarVectorDerivativeRate
    exact abs_sum4_le_of_bounds fun k => abs_mul_le_of_bounds (hConnRate a i k) (hV k)
  let CQ := 192 * B ^ 4 * D * H + 32 * B ^ 3 * CΓ * V
  have hQ : |faceKomarVariation c g u.1 X a b p| ≤ CQ := by
    rw [faceKomarVariation_firstJet hg hm hms hd]
    let T := (24 * B ^ 3 * H) * D + B ^ 2 * (4 * (CΓ * V))
    have hT (i j k : Index) : |faceKomarDensityInvRate g u.1 p i k * faceVectorDerivative g X k j p +
        densityInv g p i k * faceKomarVectorDerivativeRate g u.1 X k j p| ≤ T :=
      abs_add_le_of_bounds (abs_mul_le_of_bounds (hWrate i k) (hDX k j))
        (abs_mul_le_of_bounds (hW i k) (hDXrate k j))
    calc
      _ ≤ B * (4 * (T + T)) := abs_mul_le_of_bounds hγ (abs_sum4_le_of_bounds fun k =>
        abs_sub_le_of_bounds (hT b a k) (hT a b k))
      _ = _ := by dsimp [T, CQ]; ring
  let CΘ := 32 * B ^ 3 * CΓ + 4 * B ^ 3 * Ψ
  have hΘ (a : Index) : |einsteinScalarBoundaryFlux c g φ u a p| ≤ CΘ := by
    unfold einsteinScalarBoundaryFlux
    have hT₁ : |∑ i, ∑ j, (g p)⁻¹ i j * connectionVariation g u.1 p a j i| ≤ 4 * (4 * (B * CΓ)) :=
      abs_sum4_le_of_bounds fun i => abs_sum4_le_of_bounds fun j =>
        abs_mul_le_of_bounds (hI i j) (hConnRate a j i)
    have hT₂ : |∑ i, ∑ j, (g p)⁻¹ i a * connectionVariation g u.1 p j j i| ≤ 4 * (4 * (B * CΓ)) :=
      abs_sum4_le_of_bounds fun i => abs_sum4_le_of_bounds fun j =>
        abs_mul_le_of_bounds (hI i a) (hConnRate j j i)
    calc
      _ ≤ B * (B * (4 * (4 * (B * CΓ)) + 4 * (4 * (B * CΓ))) + Ψ * (4 * (B * B))) :=
        abs_mul_le_of_bounds hρ (abs_sub_le_of_bounds
          (abs_mul_le_of_bounds hγ (abs_sub_le_of_bounds hT₁ hT₂))
          (abs_mul_le_of_bounds hΨ (abs_sum4_le_of_bounds fun j =>
            abs_mul_le_of_bounds (hI a j) (hΦ j))))
      _ = _ := by dsimp [CΘ]; ring
  calc
    |faceKomarCutDensity c g φ u X a b p| ≤ CQ + (V * CΘ + V * CΘ) := by
      unfold faceKomarCutDensity
      exact abs_add_le_of_bounds hQ (abs_sub_le_of_bounds
        (abs_mul_le_of_bounds (hV a) (hΘ b)) (abs_mul_le_of_bounds (hV b) (hΘ a)))
    _ = _ := by dsimp [CQ, CΘ]; ring

/-- In fixed Cartesian coordinates the bound is uniform over all entries
and over any set of points with the same componentwise background bound
`B`. The perturbation bounds are entrywise bounds on the indicated jets. -/
theorem faceKomarCutDensity_abs_le {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {p : Four} {B V DV H DH Ψ : ℝ}
    (hB : 1 ≤ B)
    (hγ : |c.gamma⁻¹| ≤ B) (hρ : |massElement (g p)| ≤ B)
    (hI : ∀ i j, |(g p)⁻¹ i j| ≤ B)
    (hG : ∀ i j k, |d4 (fun q => g q i j) k p| ≤ B)
    (hΦ : ∀ i, |d4 φ i p| ≤ B)
    (hV : ∀ i, |at4 (X p) i| ≤ V)
    (hDV : ∀ i j, |d4 (fun q => at4 (X q) j) i p| ≤ DV)
    (hH : ∀ i j, |u.1 p i j| ≤ H)
    (hDH : ∀ i j k, |d4 (fun q => u.1 q i j) k p| ≤ DH)
    (hΨ : |u.2 p| ≤ Ψ)
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p)
    (hms : (u.1 p).IsSymm) (hd : (g p).det < 0) (a b : Index) :
    |faceKomarCutDensity c g φ u X a b p| ≤
      14000 * B ^ 6 * (V * (DH + Ψ + H) + DV * H) := by
  have hB₀ : 0 ≤ B := by linarith
  have hV₀ : 0 ≤ V := (abs_nonneg _).trans (hV 0)
  have hDV₀ : 0 ≤ DV := (abs_nonneg _).trans (hDV 0 0)
  have hH₀ : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  have hDH₀ : 0 ≤ DH := (abs_nonneg _).trans (hDH 0 0 0)
  have hΨ₀ : 0 ≤ Ψ := (abs_nonneg _).trans hΨ
  have hNum {m : Metric4} {M : ℝ} (hM : ∀ i j k, |d4 (fun q => m q i j) k p| ≤ M)
      (i j k : Index) : |connectionNumerator m p i j k| ≤ 3 * M := by
    simp only [connectionNumerator, matrixD_apply]
    exact (abs_sub_le_of_bounds (abs_add_le_of_bounds (hM i k j) (hM i j k))
      (hM j k i)).trans_eq (by ring)
  have hConn (a i j : Index) : |connection g p a i j| ≤ 6 * B ^ 2 := by
    rw [connection_eq_sum, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (4 * (B * (3 * B))) / 2 := div_le_div_of_nonneg_right
        (abs_sum4_le_of_bounds fun k => abs_mul_le_of_bounds (hI a k) (hNum hG k i j)) (by norm_num)
      _ = _ := by ring
  let CΓ := 96 * B ^ 3 * H + 6 * B * DH
  have hConnRate (a i j : Index) : |connectionVariation g u.1 p a i j| ≤ CΓ := by
    simp only [connectionVariation, Matrix.neg_apply, abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (4 * ((16 * B ^ 2 * H) * (3 * B) + B * (3 * DH))) / 2 :=
        div_le_div_of_nonneg_right (abs_sum4_le_of_bounds fun k => abs_add_le_of_bounds
          (abs_mul_le_of_bounds (by simpa only [abs_neg] using abs_raise_le hI hH a k) (hNum hG k i j))
          (abs_mul_le_of_bounds (hI a k) (hNum hDH k i j))) (by norm_num)
      _ = _ := by dsimp [CΓ]; ring
  have hDX (i a : Index) : |faceVectorDerivative g X i a p| ≤ DV + 24 * B ^ 2 * V := by
    unfold faceVectorDerivative
    exact (abs_add_le_of_bounds (hDV i a) (abs_sum4_le_of_bounds fun k =>
      abs_mul_le_of_bounds (hConn a i k) (hV k))).trans_eq (by ring)
  have hB₄ : B ^ 4 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  have hB₃ : B ^ 3 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  calc
    |faceKomarCutDensity c g φ u X a b p| ≤
        192 * B ^ 4 * (DV + 24 * B ^ 2 * V) * H + 96 * B ^ 3 * V * CΓ + 8 * B ^ 3 * V * Ψ :=
      faceKomarCutDensity_abs_le_connection hγ hρ hI hΦ hV hDX hH hConnRate hΨ hg hm hms hd a b
    _ = 192 * B ^ 4 * (DV * H) + 13824 * B ^ 6 * (V * H) +
        576 * B ^ 4 * (V * DH) + 8 * B ^ 3 * (V * Ψ) := by
      dsimp [CΓ]
      ring
    _ ≤ 192 * B ^ 6 * (DV * H) + 13824 * B ^ 6 * (V * H) +
        576 * B ^ 6 * (V * DH) + 8 * B ^ 6 * (V * Ψ) := by gcongr
    _ ≤ 14000 * B ^ 6 * (DV * H) + 14000 * B ^ 6 * (V * H) +
        14000 * B ^ 6 * (V * DH) + 14000 * B ^ 6 * (V * Ψ) := by
      gcongr <;> norm_num
    _ = _ := by ring


/-- The covariant first jets give a bound with no separate constraint
on the derivatives of the chart metric. All bounds are componentwise. -/
theorem faceKomarCutDensity_abs_le_covariant {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {p : Four} {B V D H N Ψ : ℝ}
    (hB : 1 ≤ B)
    (hγ : |c.gamma⁻¹| ≤ B) (hρ : |massElement (g p)| ≤ B)
    (hI : ∀ i j, |(g p)⁻¹ i j| ≤ B) (hΦ : ∀ i, |d4 φ i p| ≤ B)
    (hV : ∀ i, |at4 (X p) i| ≤ V)
    (hDX : ∀ i j, |faceVectorDerivative g X i j p| ≤ D)
    (hH : ∀ i j, |u.1 p i j| ≤ H)
    (hN : ∀ i j k, |covariantMetricVariation g u.1 p i j k| ≤ N)
    (hΨ : |u.2 p| ≤ Ψ)
    (hg : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p)
    (hm : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hms : (u.1 p).IsSymm)
    (hd : (g p).det < 0) (a b : Index) :
    |faceKomarCutDensity c g φ u X a b p| ≤ 576 * B ^ 4 * (V * (N + Ψ) + D * H) := by
  have hB₀ : 0 ≤ B := by linarith
  have hV₀ : 0 ≤ V := (abs_nonneg _).trans (hV 0)
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hDX 0 0)
  have hH₀ : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  have hN₀ : 0 ≤ N := (abs_nonneg _).trans (hN 0 0 0)
  have hΨ₀ : 0 ≤ Ψ := (abs_nonneg _).trans hΨ
  have hRate (a i j : Index) : |connectionVariation g u.1 p a i j| ≤ 6 * B * N := by
    rw [connectionVariation_eq_covariant hms (connection_torsion_of_eventually_symm hgs),
      abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (4 * (B * (N + N + N))) / 2 := div_le_div_of_nonneg_right
        (abs_sum4_le_of_bounds fun k => abs_mul_le_of_bounds (hI a k)
          (abs_sub_le_of_bounds (abs_add_le_of_bounds (hN i k j) (hN j k i)) (hN k i j)))
        (by norm_num)
      _ = _ := by ring
  refine (faceKomarCutDensity_abs_le_connection hγ hρ hI hΦ hV hDX hH hRate hΨ hg hm hms hd a b).trans ?_
  have hB₃ : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ hB (by norm_num)
  calc
    _ = 192 * B ^ 4 * (D * H) + 576 * B ^ 4 * (V * N) + 8 * B ^ 3 * (V * Ψ) := by ring
    _ ≤ 192 * B ^ 4 * (D * H) + 576 * B ^ 4 * (V * N) + 8 * B ^ 4 * (V * Ψ) := by gcongr
    _ ≤ 576 * B ^ 4 * (D * H) + 576 * B ^ 4 * (V * N) + 576 * B ^ 4 * (V * Ψ) := by
      gcongr <;> norm_num
    _ = _ := by ring

/-- An entrywise bound on the transverse spatial Komar density bounds
the entire cut charge against the actual solid-angle measure. -/
theorem faceKomarSphericalCharge_abs_le {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {r C : ℝ}
    (hC : ∀ (n : Angle) (i : Axis), |faceKomarCutDensity c g φ u X 0 i.succ
      (0, r • n.val)| ≤ C) :
    |faceKomarSphericalCharge c g φ u X r| ≤ r ^ 2 * (3 * C * solid.real Set.univ) := by
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  let f : Angle → ℝ := fun n => ∑ i : Axis,
    n.val i * faceKomarCutDensity c g φ u X 0 i.succ (0, r • n.val)
  have hf (n : Angle) : ‖f n‖ ≤ 3 * C := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Axis, 1 * C := Finset.sum_le_sum fun i _ => by
        have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
        have hi : |n.val i| ≤ 1 := by
          simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n.val i
        exact abs_mul_le_of_bounds hi (hC n i)
      _ = _ := by simp
  change |r ^ 2 * ∫ n, f n ∂solid| ≤ _
  rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
  have hInt : |∫ n, f n ∂solid| ≤ 3 * C * solid.real Set.univ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := solid) (f := f) (Filter.Eventually.of_forall hf)
  exact mul_le_mul_of_nonneg_left hInt (sq_nonneg r)

/-- Put the pointwise first-jet estimate into the cut bound used by the
two puncture power estimates. Keep the angular mass factor explicit. -/
theorem faceKomarSphericalCharge_abs_le_corner {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {r B V DV H DH Ψ : ℝ}
    (hK : ∀ (n : Angle) (i : Axis), |faceKomarCutDensity c g φ u X 0 i.succ
      (0,r • n.val)| ≤ 14000 * B ^ 6 * (V * (DH + Ψ + H) + DV * H)) :
    |faceKomarSphericalCharge c g φ u X r| ≤
      (42000 * B ^ 6 * solid.real Set.univ) * faceWard_cornerBound r V DV H DH Ψ := by
  refine (faceKomarSphericalCharge_abs_le hK).trans_eq ?_
  unfold faceWard_cornerBound
  ring

end QG.Scalar.Laboratory
