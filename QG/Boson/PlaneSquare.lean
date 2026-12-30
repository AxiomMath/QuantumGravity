import QG.ScalarModel.WickField
import QG.Boson.Products
import QG.Recognition.Square
import QG.Boson.PlaneSquare.Geometry

/-! Integrability and square summability for one spin coefficient of the cubic plane kernel. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Boson
open ScalarModel Recognition

private abbrev Plane := Space3 × Space3

private def tensor {A : Type*} [Mul A] (u v : Space3 → A) (p : Plane) : A :=
  u p.1 * v p.2

private theorem tensor_mem {𝕜 : Type*} [RCLike 𝕜] {u v : Space3 → 𝕜}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) : MemLp (tensor u v) 2 volume := by
  have hm : AEStronglyMeasurable (tensor u v) volume :=
    (hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [memLp_two_iff_integrable_sq_norm hm]
  simpa only [tensor, norm_mul, mul_pow, Measure.volume_eq_prod] using (hu.integrable_norm_pow (by decide)).mul_prod (hv.integrable_norm_pow (by decide))

private theorem tensor_sq {𝕜 : Type*} [RCLike 𝕜] (u v : Space3 → 𝕜) :
    ∫ p, ‖tensor u v p‖ ^ 2 =
      (∫ k, ‖u k‖ ^ 2) * (∫ k, ‖v k‖ ^ 2) := by
  simp only [tensor, norm_mul, mul_pow]
  exact integral_prod_mul (μ := (volume : Measure Space3)) (ν := volume)
    (fun k => ‖u k‖ ^ 2) (fun k => ‖v k‖ ^ 2)

theorem plane_integral_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Plane → E} {T : Plane → Plane}
    (hp : MeasurePreserving T volume volume)
    (hg : AEStronglyMeasurable G volume) : (∫ p, G (T p)) = ∫ p, G p := by
  have h := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hg)
  rw [hp.map_eq] at h
  exact h.symm

def firstLeg (a : Component) (K : Shell 3 → ℂ) (f : Amp) (p : Plane) : ℂ :=
  K (planeTriple (-p.1 - p.2, p.1)) * f (-p.1 - p.2) a

theorem firstLeg_meas (a : Component) {K : Shell 3 → ℂ} {f : Amp}
    (hK : Measurable K) (hf : Amplitude f) :
    AEStronglyMeasurable (firstLeg a K f) volume := by
  have hm : Measurable (fun p : Plane => planeTriple (-p.1 - p.2, p.1)) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_fst.neg.sub measurable_snd
    · exact measurable_fst
    · exact (measurable_fst.neg.sub measurable_snd).neg.sub measurable_fst
  exact (hK.comp hm).aestronglyMeasurable.mul
    ((hf.1 a).aestronglyMeasurable.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 2))

private theorem firstLeg_mem_bound (a : Component) {K : Shell 3 → ℂ} {M : Space3 → ℝ} {f : Amp}
    (hK : Measurable K) (hM : MemLp M 2 volume) (hKM : ∀ k, ‖K k‖ ≤ M (k 1))
    (hf : Amplitude f) :
    MemLp (firstLeg a K f) 2 volume ∧
      (∫ p, ‖firstLeg a K f p‖ ^ 2) ≤ (∫ k, M k ^ 2) * (∫ k, ‖f k a‖ ^ 2) := by
  let T (p : Plane) := (p.1, -p.1 - p.2)
  have hT : MeasurePreserving T volume volume := plane_pair 0 2 (by decide)
  let B := tensor M (fun k => ‖f k a‖)
  have hB : MemLp B 2 volume := tensor_mem hM (hf.1 a).norm
  have hBT := hB.comp_measurePreserving hT
  have hB2 := (memLp_two_iff_integrable_sq_norm hBT.aestronglyMeasurable).mp hBT
  have hn (p : Plane) : 0 ≤ B (T p) :=
    mul_nonneg ((norm_nonneg _).trans (hKM (planeTriple (-p.1 - p.2, p.1)))) (norm_nonneg _)
  have hp (p : Plane) : ‖firstLeg a K f p‖ ≤ B (T p) := by
    rw [firstLeg, norm_mul]
    exact mul_le_mul_of_nonneg_right (hKM (planeTriple (-p.1 - p.2, p.1))) (norm_nonneg _)
  have hsq (p : Plane) : ‖firstLeg a K f p‖ ^ 2 ≤ ‖B (T p)‖ ^ 2 := by
    rw [Real.norm_of_nonneg (hn p)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp p) 2
  have hmeas := firstLeg_meas a hK hf
  have hm : MemLp (firstLeg a K f) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine hB2.mono' (hmeas.norm.pow 2) (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hsq p
  refine ⟨hm, (integral_mono (sqInt hm) hB2 hsq).trans_eq ?_⟩
  calc
    _ = ∫ p, ‖B p‖ ^ 2 :=
      plane_integral_comp (G := fun p => ‖B p‖ ^ 2) hT (hB.aestronglyMeasurable.norm.pow 2)
    _ = _ := by
      change (∫ p, ‖tensor M (fun k => ‖f k a‖) p‖ ^ 2) = _
      rw [tensor_sq]
      simp only [Real.norm_eq_abs, sq_abs]

private theorem spinTriple_reparam (a b d : Component) (K : Shell 3 → ℂ) (f g h : Amp) :
    spinTriple a b d K f g h =
      (fun p => firstLeg a K f p * tensor (fun k => g k b) (fun k => h k d) p) ∘
        fun p => (p.2, -p.1 - p.2) := by
  funext p
  have he : -p.2 - (-p.1 - p.2) = p.1 := by abel
  simp only [spinTriple, Function.comp_apply, firstLeg, tensor, he, mul_assoc]

private theorem spinTriple_inner_of_firstLeg (a b d : Component)
    {K : Shell 3 → ℂ} {f g h : Amp}
    (hm : MemLp (firstLeg a K f) 2 volume) (hg : Amplitude g) (hh : Amplitude h) :
    (∫ p, spinTriple a b d K f g h p) =
      ⟪sqRep volume (star (firstLeg a K f)),
        sqRep volume (tensor (fun k => g k b) (fun k => h k d))⟫_ℂ := by
  have hT : MeasurePreserving (fun p : Plane => (p.2, -p.1 - p.2)) volume volume :=
    plane_pair 1 2 (by decide)
  have ht := tensor_mem (hg.1 b) (hh.1 d)
  rw [spinTriple_reparam, sqInner hm.star ht]
  simp only [Function.comp_apply, Pi.star_apply, Complex.star_def, starRingEnd_self_apply]
  exact plane_integral_comp hT (hm.aestronglyMeasurable.mul ht.aestronglyMeasurable)

variable {K : Shell 3 → ℂ} {M : Space3 → ℝ} {f g h : Amp}
    (a b d : Component) (hK : Measurable K) (hM : MemLp M 2 volume)
    (hKM : ∀ k, ‖K k‖ ≤ M (k 1)) (hf : Amplitude f) (hg : Amplitude g) (hh : Amplitude h)

include hK hM hKM hf hg hh

theorem spinTriple_integrable : Integrable (spinTriple a b d K f g h) volume := by
  have hT : MeasurePreserving (fun p : Plane => (p.2, -p.1 - p.2)) volume volume :=
    plane_pair 1 2 (by decide)
  rw [spinTriple_reparam]
  exact hT.integrable_comp_of_integrable
    ((firstLeg_mem_bound a hK hM hKM hf).1.integrable_mul (tensor_mem (hg.1 b) (hh.1 d)))

private theorem spinTriple_inner :
    (∫ p, spinTriple a b d K f g h p) =
      ⟪sqRep volume (star (firstLeg a K f)),
        sqRep volume (tensor (fun k => g k b) (fun k => h k d))⟫_ℂ :=
  spinTriple_inner_of_firstLeg a b d (firstLeg_mem_bound a hK hM hKM hf).1 hg hh

omit hK hM hKM hf hg hh

theorem component_sq_le (i : Component) (hf : Amplitude f) :
    (∫ k, ‖f k i‖ ^ 2) ≤ normAmp f ^ 2 := by
  have he : (pairAmp f f).re = ∑ j : Component, ∫ k, ‖f k j‖ ^ 2 := by
    change RCLike.re (∫ k, ∑ j, conj (f k j) * f k j) = _
    rw [← integral_re (amplitude_integrable hf hf)]
    simp only [map_sum, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
      Complex.ofReal_re]
    exact integral_finsetSum _ fun j _ => sqInt (hf.1 j)
  have hn (j : Component) : 0 ≤ ∫ k, ‖f k j‖ ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  rw [normAmp, he, Real.sq_sqrt (Finset.sum_nonneg fun j _ => hn j)]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

private theorem component_sqrt_le (i : Component) (hf : Amplitude f) :
    Real.sqrt (∫ k, ‖f k i‖ ^ 2) ≤ normAmp f :=
  (Real.sqrt_le_sqrt (component_sq_le i hf)).trans_eq
    (Real.sqrt_sq (Real.sqrt_nonneg _))

include hK hM hKM hf hg hh

theorem spinTriple_bound :
    ‖∫ p, spinTriple a b d K f g h p‖ ≤
      Real.sqrt (∫ k, M k ^ 2) * normAmp f * normAmp g * normAmp h := by
  have hm := firstLeg_mem_bound a hK hM hKM hf
  have ht := tensor_mem (hg.1 b) (hh.1 d)
  have hfirst : ‖sqRep volume (star (firstLeg a K f))‖ ≤
      Real.sqrt (∫ k, M k ^ 2) * normAmp f := by
    have he := Real.sqrt_le_sqrt hm.2
    rw [Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)] at he
    have hn : ‖sqRep volume (star (firstLeg a K f))‖ =
        Real.sqrt (∫ p, ‖firstLeg a K f p‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (sqRep volume (star (firstLeg a K f)))), sqNorm hm.1.star]
      simp only [Pi.star_apply, norm_star]
    rw [hn]
    exact he.trans (mul_le_mul_of_nonneg_left (component_sqrt_le a hf) (Real.sqrt_nonneg _))
  have hlast : ‖sqRep volume (tensor (fun k => g k b) (fun k => h k d))‖ ≤
      normAmp g * normAmp h := by
    rw [← Real.sqrt_sq (norm_nonneg (sqRep volume _)), sqNorm ht, tensor_sq,
      Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
    exact mul_le_mul (component_sqrt_le b hg) (component_sqrt_le d hh)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [spinTriple_inner a b d hK hM hKM hf hg hh]
  calc
    _ ≤ _ := norm_inner_le_norm _ _
    _ ≤ (Real.sqrt (∫ k, M k ^ 2) * normAmp f) * (normAmp g * normAmp h) :=
      mul_le_mul hfirst hlast (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

omit hK hM hKM hf hg hh

private abbrev SpinPlane := PiLp 2 (fun _ : Component × Component =>
  Lp ℂ 2 (volume : Measure Plane))

private def spinTensor (f g : Amp) : SpinPlane :=
  WithLp.toLp 2 fun i => sqRep volume (tensor (fun k => f k i.1) (fun k => g k i.2))

private theorem pairAmp_sum {u v : Amp} (hu : Amplitude u) (hv : Amplitude v) :
    (∑ i : Component, ∫ k, conj (u k i) * v k i) = pairAmp u v := by
  exact (integral_finsetSum (μ := (volume : Measure Space3))
    (f := fun i k => conj (u k i) * v k i) _
    (fun i _ => (hu.1 i).star.integrable_mul (hv.1 i))).symm

private theorem spinTensor_inner {u v u' v' : Amp}
    (hu : Amplitude u) (hv : Amplitude v) (hu' : Amplitude u') (hv' : Amplitude v') :
    ⟪spinTensor u v, spinTensor u' v'⟫_ℂ = pairAmp u u' * pairAmp v v' := by
  rw [PiLp.inner_apply]
  calc
    _ = ∑ i : Component × Component,
        (∫ k, conj (u k i.1) * u' k i.1) * (∫ k, conj (v k i.2) * v' k i.2) := by
      apply Finset.sum_congr rfl
      intro i _
      change ⟪sqRep volume (tensor (fun k => u k i.1) (fun k => v k i.2)),
        sqRep volume (tensor (fun k => u' k i.1) (fun k => v' k i.2))⟫_ℂ = _
      rw [sqInner (tensor_mem (hu.1 i.1) (hv.1 i.2)) (tensor_mem (hu'.1 i.1) (hv'.1 i.2)),
        ← integral_prod_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun p => by simp only [tensor, map_mul]; ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ x : Component, ∑ y : Component,
        (∫ k, conj (u k x) * u' k x) * (∫ k, conj (v k y) * v' k y)) = _
      rw [← Fintype.sum_mul_sum, pairAmp_sum hu hu', pairAmp_sum hv hv']

private theorem spinTensor_orthonormal {e : ℕ → Amp} (he : RealFrame e) :
    Orthonormal ℂ (fun ij : ℕ × ℕ => spinTensor (e ij.1) (e ij.2)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [spinTensor_inner (he.1 _).1 (he.1 _).1 (he.1 _).1 (he.1 _).1, he.2.1, he.2.1]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [Prod.ext_iff, h₁, h₂]

/-- Bessel's bound with a square-integrable first leg. -/
theorem spinTriple_hs_of_firstLeg {e : ℕ → Amp} (he : RealFrame e)
    (hm : MemLp (firstLeg a K f) 2 volume) :
    Summable (fun ij : ℕ × ℕ => ‖∫ p, spinTriple a b d K f (e ij.1) (e ij.2) p‖ ^ 2) ∧
      (∑' ij : ℕ × ℕ, ‖∫ p, spinTriple a b d K f (e ij.1) (e ij.2) p‖ ^ 2) ≤
        ∫ p, ‖firstLeg a K f p‖ ^ 2 := by
  let u := sqRep volume (star (firstLeg a K f))
  let z : SpinPlane := PiLp.single 2 (b, d) u
  let v (ij : ℕ × ℕ) := spinTensor (e ij.1) (e ij.2)
  have horth : Orthonormal ℂ v := spinTensor_orthonormal he
  have hnorm (ij : ℕ × ℕ) : ‖⟪v ij, z⟫_ℂ‖ =
      ‖∫ p, spinTriple a b d K f (e ij.1) (e ij.2) p‖ := by
    rw [norm_inner_symm, spinTriple_inner_of_firstLeg a b d hm (he.1 _).1 (he.1 _).1]
    congr 1
    rw [PiLp.inner_apply, Fintype.sum_eq_single (b, d)]
    · simp only [z, PiLp.single_eq_same]
      rfl
    · intro i hi
      simp [z, hi]
  have hh := horth.inner_products_summable z
  have hb := horth.tsum_inner_products_le z
  simp_rw [hnorm] at hh hb
  refine ⟨hh, hb.trans ?_⟩
  change ‖(PiLp.single 2 (b, d) u : SpinPlane)‖ ^ 2 ≤ _
  rw [PiLp.norm_single]
  change ‖sqRep volume (star (firstLeg a K f))‖ ^ 2 ≤ _
  rw [sqNorm hm.star]
  simp only [Pi.star_apply, norm_star]
  exact le_rfl

include hK hM hKM hf

/-- Each selected spin coefficient is square summable over ordered frame pairs. -/
theorem spinTriple_hs {e : ℕ → Amp} (he : RealFrame e) :
    Summable (fun ij : ℕ × ℕ => ‖∫ p, spinTriple a b d K f (e ij.1) (e ij.2) p‖ ^ 2) ∧
      (∑' ij : ℕ × ℕ, ‖∫ p, spinTriple a b d K f (e ij.1) (e ij.2) p‖ ^ 2) ≤
        (∫ k, M k ^ 2) * (∫ k, ‖f k a‖ ^ 2) := by
  have hm := firstLeg_mem_bound a hK hM hKM hf
  obtain ⟨hs, hb⟩ := spinTriple_hs_of_firstLeg a b d he hm.1
  exact ⟨hs, hb.trans hm.2⟩

end QG.Boson
