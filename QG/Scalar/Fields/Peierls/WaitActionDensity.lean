import QG.Scalar.Fields.Peierls.WaitAffineRegularity

/-! Smooth local Einstein–Hilbert–scalar action densities with two variations. -/

noncomputable section

open Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open private parameter_det_smooth parameter_inv_smooth from QG.Scalar.Fields.Peierls.WaitAffineRegularity

/-- The covariant Einstein–Hilbert–scalar density in the sign convention. -/
def einsteinScalarActionDensity (c : Constants) (g : Metric4) (φ : Function4) (p : Four) : ℝ :=
  (c.gamma⁻¹ * contract (g p)⁻¹ (ricci g p) -
    (∑ i, ∑ j, (g p)⁻¹ i j * (d4 φ i p * d4 φ j p)) / 2) * massElement (g p)

theorem einsteinScalarActionDensity_eq (c : Constants) (g : Metric4) (φ : Function4) (p : Four) :
    einsteinScalarActionDensity c g φ p =
      c.gamma⁻¹ * contract (g p)⁻¹ (ricciScalarDefect c.gamma g φ p) * massElement (g p) := by
  have hγ : c.gamma ≠ 0 := (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos) c.gravity).ne'
  simp only [einsteinScalarActionDensity, contract, ricciScalarDefect, Matrix.of_apply,
    mul_sub, Finset.sum_sub_distrib]
  have h (i : Index) :
      (∑ j, (g p)⁻¹ i j * (c.gamma / 2 * (d4 φ i p * d4 φ j p))) =
        (c.gamma / 2) * ∑ j, (g p)⁻¹ i j * (d4 φ i p * d4 φ j p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h, ← Finset.mul_sum]
  field_simp

theorem parameter_einsteinScalarActionDensity_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set (E × Four)} (hU : IsOpen U)
    {G : E × Four → Tensor} {Φ : E × Four → ℝ}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) (hΦ : ContDiffOn ℝ ∞ Φ U)
    (hD : ∀ z ∈ U, (G z).det < 0) (c : Constants) :
    ContDiffOn ℝ ∞ (fun z : E × Four => einsteinScalarActionDensity c
      (fun q => G (z.1,q)) (fun q => Φ (z.1,q)) z.2) U := by
  have hnz (z : E × Four) (hz : z ∈ U) : (G z).det ≠ 0 := (hD z hz).ne
  simp only [einsteinScalarActionDensity_eq, contract, massElement]
  exact (contDiffOn_const.mul (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (parameter_inv_smooth hG hnz i j).mul (parameter_ricciScalarDefect_smooth hU hG hΦ hnz c.gamma i j))).mul
      ((parameter_det_smooth hG).neg.sqrt fun z hz => neg_ne_zero.mpr (hnz z hz))

/-- The common two-parameter density is smooth near the unperturbed point. -/
theorem twoParameter_einsteinScalarActionDensity_smooth {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S) (hus : ContDiffOn ℝ ∞ u.2 S)
    (hv : ∀ i j, ContDiffOn ℝ ∞ (fun q => v.1 q i j) S) (hvs : ContDiffOn ℝ ∞ v.2 S)
    {p : Four} (hp : p ∈ S) (hd : (g p).det < 0) :
    ContDiffAt ℝ ∞ (fun a : ℝ × ℝ => einsteinScalarActionDensity c
      (affineMetric (affineMetric g u.1 a.1) v.1 a.2)
      (affineScalar (affineScalar φ u.2 a.1) v.2 a.2) p) (0,0) := by
  let E := ℝ × ℝ
  let G (z : E × Four) := affineMetric (affineMetric g u.1 z.1.1) v.1 z.1.2 z.2
  let Φ (z : E × Four) := affineScalar (affineScalar φ u.2 z.1.1) v.2 z.1.2 z.2
  let V : Set (E × Four) := Prod.snd ⁻¹' S
  let U := V ∩ (fun z => (G z).det) ⁻¹' Iio 0
  have hmaps : MapsTo Prod.snd V S := fun _ h => h
  have hG (i j : Index) : ContDiffOn ℝ ∞ (fun z => G z i j) V := by
    change ContDiffOn ℝ ∞ (fun z : E × Four =>
      g z.2 i j + z.1.1 * u.1 z.2 i j + z.1.2 * v.1 z.2 i j) V
    exact (((hg i j).comp contDiff_snd.contDiffOn hmaps).add
      ((contDiff_fst.comp contDiff_fst).contDiffOn.mul
        ((hu i j).comp contDiff_snd.contDiffOn hmaps))).add
      ((contDiff_snd.comp contDiff_fst).contDiffOn.mul
        ((hv i j).comp contDiff_snd.contDiffOn hmaps))
  have hΦ : ContDiffOn ℝ ∞ Φ V :=
    ((hφ.comp contDiff_snd.contDiffOn hmaps).add
      ((contDiff_fst.comp contDiff_fst).contDiffOn.mul (hus.comp contDiff_snd.contDiffOn hmaps))).add
      ((contDiff_snd.comp contDiff_fst).contDiffOn.mul (hvs.comp contDiff_snd.contDiffOn hmaps))
  have hU : IsOpen U := (parameter_det_smooth hG).continuousOn.isOpen_inter_preimage
    (hS.preimage continuous_snd) isOpen_Iio
  have ha : (((0,0) : E),p) ∈ U := by
    refine ⟨hp, ?_⟩
    change (G ((0,0),p)).det < 0
    simpa only [G, affineMetric_zero] using hd
  have hA := parameter_einsteinScalarActionDensity_smooth hU (fun i j => (hG i j).mono inter_subset_left)
    (hΦ.mono inter_subset_left) (fun z hz => hz.2) c
  exact (hA.contDiffAt (hU.mem_nhds ha)).comp (0,0) (contDiff_id.prodMk contDiff_const).contDiffAt

/-- Equality of the two coordinate mixed derivatives of an actual smooth density. -/
theorem deriv_swap_coordinates {F : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F (0,0)) :
    deriv (fun s => deriv (fun t => F (t,s)) 0) 0 =
      deriv (fun t => deriv (fun s => F (t,s)) 0) 0 := by
  let X : ℝ × ℝ := (1,0)
  let Y : ℝ × ℝ := (0,1)
  let O : ℝ × ℝ := (0,0)
  let D := fderiv ℝ (fderiv ℝ F) O
  have hd : HasFDerivAt (fderiv ℝ F) D O :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have ha (v : ℝ × ℝ) : HasFDerivAt (fun z => fderiv ℝ F z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp D) O :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp O hd
  have hx (s : ℝ) : HasDerivAt (fun t : ℝ => (t,s)) X 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) s)
  have hy (t : ℝ) : HasDerivAt (fun s : ℝ => (t,s)) Y 0 :=
    (hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id' (0 : ℝ))
  have hX : HasDerivAt (fun s => fderiv ℝ F (0,s) X) (D Y X) 0 :=
    (ha X).comp_hasDerivAt_of_eq 0 (hy 0) rfl
  have hY : HasDerivAt (fun t => fderiv ℝ F (t,0) Y) (D X Y) 0 :=
    (ha Y).comp_hasDerivAt_of_eq 0 (hx 0) rfl
  have h₁ : HasDerivAt (fun s => deriv (fun t => F (t,s)) 0) (D Y X) 0 := by
    apply hX.congr_of_eventuallyEq
    have ht : Filter.Tendsto (fun s : ℝ => ((0 : ℝ),s)) (𝓝 0) (𝓝 O) :=
      (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [ht.eventually (hF.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hx s) rfl).deriv
  have h₂ : HasDerivAt (fun t => deriv (fun s => F (t,s)) 0) (D X Y) 0 := by
    apply hY.congr_of_eventuallyEq
    have ht : Filter.Tendsto (fun t : ℝ => (t,(0 : ℝ))) (𝓝 0) (𝓝 O) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [ht.eventually (hF.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hy t) rfl).deriv
  rw [h₁.deriv, h₂.deriv]
  exact hF.isSymmSndFDerivAt (by norm_num) Y X

end QG.Scalar.Fields
