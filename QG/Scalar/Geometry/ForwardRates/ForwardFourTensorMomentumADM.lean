import QG.Scalar.Geometry.ForwardRates.ForwardFourMomentumProducts
import QG.Scalar.Geometry.ForwardRates.ForwardFourProjectedADM

/-! The native tensor momentum velocity in the ordered spatial Lebesgue rows. -/

noncomputable section
open Set Metric MeasureTheory Matrix ContinuousLinearMap
open scoped ContDiff ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Geometry.Hamiltonian QG.Canonical
  QG.Canonical.BH.RegularFlow

open private matrix_det_smooth matrix_inv_smooth from QG.Scalar.Geometry.Dirichlet.PerturbSmooth

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {U : Set E} {S : ι → Set E} [Fact (UniqueDiffOn ℝ U)]

private theorem word_sum {m : ℕ} {I : Type} [Fintype I] {f : I → ι → E → Function3}
    (hf : ∀ i, MomentumWord n U S 2 m (f i)) :
    MomentumWord n U S 2 m (fun t z x => ∑ i, f i t z x) :=
  (MomentumWord.sum hf).congr_on fun _ _ _ => funext fun _ => Finset.sum_apply _ _ _

private theorem rate_sum {m : ℕ} {I : Type} [Fintype I] {f : I → ι → E → Function3}
    (hf : ∀ i, MomentumRate n U S m (f i)) :
    MomentumRate n U S m (fun t z x => ∑ i, f i t z x) :=
  (MomentumRate.sum hf).congr_on fun _ _ _ => funext fun _ => Finset.sum_apply _ _ _

private theorem native_momentum_words {m : ℕ} (hm : m ≤ 3) {y : ι → E → Amp} {a : ι → E → Aux}
    (c : Constants)
    (hCoeff : ∀ (f : ValueCoordinates → ℝ),
      (∀ v, 0 < (DensityValues.ofCoords v).metric.det → ∀ m : ℕ, ContDiffAt ℝ m f v) →
      let F (t : ι) (z : E) := f ∘ fun x => (baseDensityValues c (y t z) (a t z) x).coords
      MomentumWord n U S ∞ m F ∧
        ∀ {g}, MomentumRate n U S m g → MomentumRate n U S m (fun t z x => F t z x * g t z x))
    (hRate : ∀ i : RateIndex, MomentumRate n U S m
      (fun t z x => (baseDensityRates c (y t z) (a t z) x).entry i))
    (i j : Axis) :
    MomentumWord n U S 2 m (fun t z x =>
      (Hamiltonian.generator c (Energy.data (y t z)) (Energy.potentials (a t z))
        (1 + (a t z).2.1) (a t z).2.2 x).momentum i j) := by
  let h (t : ι) (z : E) := (Energy.data (y t z)).metric c (Energy.potentials (a t z))
  let P (t : ι) (z : E) := (Energy.data (y t z)).momentum c (Energy.potentials (a t z))
  let N (t : ι) (z : E) := (1 + (a t z).2.1 : Function3)
  let V (t : ι) (z : E) := (a t z).2.2
  let w (t : ι) (z : E) := (Energy.data (y t z)).pi
  let D (k : Axis) (t : ι) (z : E) := partialD (Energy.data (y t z)).phi k
  let B (t : ι) (z : E) (x : Space3) := (h t z x)⁻¹
  let s (t : ι) (z : E) (x : Space3) := Real.sqrt (h t z x).det
  have sh (v : ValueCoordinates) (m : ℕ) (p q : Axis) :
      ContDiffAt ℝ m (fun u : ValueCoordinates => (DensityValues.ofCoords u).metric p q) v :=
    ((ContinuousLinearMap.proj q ∘L ContinuousLinearMap.proj p ∘L
      ContinuousLinearMap.fst ℝ _ _ : ValueCoordinates →L[ℝ] ℝ).contDiff).contDiffAt
  have ss (v : ValueCoordinates) (hv : 0 < (DensityValues.ofCoords v).metric.det) (m : ℕ) :
      ContDiffAt ℝ m (fun u : ValueCoordinates => Real.sqrt (DensityValues.ofCoords u).metric.det) v :=
    (matrix_det_smooth (sh v m)).sqrt hv.ne'
  have hh (p q : Axis) := hCoeff (fun v => (DensityValues.ofCoords v).metric p q)
    (fun v _ m => sh v m p q)
  have hb (p q : Axis) := hCoeff (fun v => (DensityValues.ofCoords v).metric⁻¹ p q)
    (fun v hp m => matrix_inv_smooth (sh v m) hp.ne' p q)
  have hn := hCoeff (fun v => 1 + (DensityValues.ofCoords v).lapseCorrection)
    (fun _ _ _ => contDiffAt_const.add contDiffAt_snd.fst)
  have hv (k : Axis) := hCoeff (fun v => (DensityValues.ofCoords v).shift k) (fun _ _ _ =>
    ((ContinuousLinearMap.proj k ∘L ContinuousLinearMap.snd ℝ _ _ ∘L
      ContinuousLinearMap.snd ℝ _ _ : ValueCoordinates →L[ℝ] ℝ).contDiff).contDiffAt)
  have hs := hCoeff (fun v => Real.sqrt (DensityValues.ofCoords v).metric.det) ss
  have his := hCoeff (fun v => (Real.sqrt (DensityValues.ofCoords v).metric.det)⁻¹)
    (fun v hp m => (ss v hp m).inv (Real.sqrt_pos.2 hp).ne')
  have hsg := hCoeff (fun v => Real.sqrt (DensityValues.ofCoords v).metric.det / c.gamma)
    (fun v hp m => (ss v hp m).div_const _)
  have hgs := hCoeff (fun v => c.gamma / Real.sqrt (DensityValues.ofCoords v).metric.det)
    (fun v hp m => contDiffAt_const.div (ss v hp m) (Real.sqrt_pos.2 hp).ne')
  have mulWord {f g : ι → E → Function3}
      (H : MomentumWord n U S ∞ m f ∧
        ∀ {g}, MomentumRate n U S m g → MomentumRate n U S m (fun t z x => f t z x * g t z x))
      (G : MomentumWord n U S 2 m g) : MomentumWord n U S 2 m (fun t z x => f t z x * g t z x) :=
    H.1.mul G
  have rp (p q : Axis) : MomentumRate n U S m (fun t z x => P t z x p q) :=
    hRate (.inr (.inl (p,q)))
  have rd (k p q : Axis) : MomentumRate n U S m (fun t z => entryD (h t z) k p q) :=
    hRate (.inl (k,p,q))
  have rn (k : Axis) : MomentumRate n U S m (fun t z => partialD (N t z) k) := by
    refine (hRate (.inr (.inr (.inr (.inr (.inl k)))))).congr_on fun t z _ => ?_
    funext x
    change partialD (a t z).2.1 k x = partialD (fun u => 1 + (a t z).2.1 u) k x
    simp only [partialD, fderiv_const_add]
  have rv (k p : Axis) : MomentumRate n U S m (fun t z => partialD (V t z p) k) :=
    hRate (.inr (.inr (.inr (.inr (.inr (k,p))))))
  have rw₀ : MomentumRate n U S m w := hRate (.inr (.inr (.inl ())))
  have ra (k : Axis) : MomentumRate n U S m (D k) := hRate (.inr (.inr (.inr (.inl k))))
  have rΓ (k p q : Axis) : MomentumRate n U S m (fun t z x => gamma3 (h t z) x k p q) := by
    have hTerm (b : Axis) := (hb k b).2 (((rd p b q).add (rd q b p)).sub (rd b p q))
    refine ((rate_sum hTerm).scale (2⁻¹ : ℝ)).congr_on fun t z _ => ?_
    funext x
    simp only [gamma3, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm (2⁻¹ : ℝ)]
    rfl
  let R (t : ι) (z : E) (x : Space3) := Matrix.of (ricci3 (h t z) x)
  have rR (p q : Axis) : MomentumWord n U S 2 m (fun t z x => R t z x p q) := by
    exact word_sum fun k => (((rΓ k p q).two.diff k).sub ((rΓ k p k).two.diff q)).add
      (word_sum fun l => ((rΓ k k l).mul (rΓ l p q) hm).sub ((rΓ k q l).mul (rΓ l p k) hm))
  let H (t : ι) (z : E) := CurvatureChange.hessian (h t z) (N t z)
  have rH (p q : Axis) : MomentumWord n U S 2 m (fun t z x => H t z x p q) :=
    ((rn q).two.diff p).sub (word_sum fun k => (rΓ k p q).mul (rn k) hm)
  have dotB {F : ι → E → Metric3}
      (hF : ∀ p q, MomentumWord n U S 2 m (fun t z x => F t z x p q)) :
      MomentumWord n U S 2 m (fun t z x => dot3 (B t z x) (F t z x)) :=
    word_sum fun p => word_sum fun q => mulWord (hb p q) (hF p q)
  have raiseB {F : ι → E → Metric3}
      (hF : ∀ p q, MomentumWord n U S 2 m (fun t z x => F t z x p q)) :
      MomentumWord n U S 2 m (fun t z x => raised (B t z x) (F t z x) i j) := by
    have hTerm (p q : Axis) := mulWord (hb i p) (mulWord (hb j q) (hF p q))
    refine (word_sum fun p => word_sum (hTerm p)).congr_on fun t z _ => ?_
    funext x
    simp only [Hamiltonian.raised, Matrix.of_apply, mul_assoc]
    rfl
  have hCurv : MomentumWord n U S 2 m (fun t z x => CurvatureChange.load (h t z) (N t z) x i j) := by
    have hScalar := (dotB rR).scale (2⁻¹ : ℝ)
    have hTrace := mulWord (hb i j) hScalar
    have hHess := (mulWord (hb i j) (dotB rH)).sub (raiseB rH)
    refine (mulWord hn ((raiseB rR).sub hTrace) |>.add hHess).congr_on fun t z _ => ?_
    funext x
    simp only [CurvatureChange.load, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, scalar3, dot3, R, B,
      Matrix.of_apply, Pi.one_apply, Function.comp_apply, baseDensityValues, densityValues, DensityValues.ofCoords,
      DensityValues.coords, Energy.multipliers, N, h, div_eq_mul_inv]
    ring
  have hHP (p q : Axis) : MomentumRate n U S m (fun t z x => (h t z x * P t z x) p q) :=
    rate_sum fun k => (hh p k).2 (rp k q)
  have hHPh (p q : Axis) : MomentumRate n U S m (fun t z x => (h t z x * P t z x * h t z x) p q) := by
    refine (rate_sum fun k => (hh k q).2 (hHP p k)).congr_on fun t z _ => ?_
    funext x
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPh (p q : Axis) : MomentumRate n U S m (fun t z x => (P t z x * h t z x) p q) := by
    refine (rate_sum fun k => (hh k q).2 (rp p k)).congr_on fun t z _ => ?_
    funext x
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPhP : MomentumWord n U S 2 m (fun t z x => (P t z x * h t z x * P t z x) i j) :=
    word_sum fun k => (hPh i k).mul (rp k j) hm
  have hT : MomentumRate n U S m (fun t z x => dot3 (h t z x) (P t z x)) :=
    rate_sum fun p => rate_sum fun q => (hh p q).2 (rp p q)
  have hSq : MomentumWord n U S 2 m (fun t z x => square (h t z x) (P t z x)) := by
    refine ((word_sum fun p => word_sum fun q => (rp p q).mul (hHPh p q) hm).sub
      ((hT.mul hT hm).scale (2⁻¹ : ℝ))).congr_on fun t z _ => ?_
    funext x
    simp only [square, dot3, pow_two, div_eq_mul_inv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm (2⁻¹ : ℝ)]
  have hGr : MomentumWord n U S 2 m (fun t z x => gradPair (B t z x) (fun k => D k t z x)) :=
    word_sum fun p => word_sum fun q => ((hb p q).2 (ra p)).mul (ra q) hm
  have hW : MomentumRate n U S m (fun t z x => w t z x / s t z x) := by
    refine (his.2 rw₀).congr_on fun t z _ => ?_
    funext x
    simp only [div_eq_mul_inv, mul_comm, Function.comp_apply]
    rfl
  let F (t : ι) (z : E) (x : Space3) := dyad (fun k => D k t z x) (fun k => D k t z x)
  have hF (p q : Axis) : MomentumWord n U S 2 m (fun t z x => F t z x p q) := (ra p).mul (ra q) hm
  have hPress : MomentumWord n U S 2 m (fun t z x => pressure c.gamma (h t z x) (P t z x)
      (w t z x) (fun k => D k t z x) i j) := by
    have hK := ((hPhP.scale 2).sub (hT.mul (rp i j) hm)).sub
      (mulWord (hb i j) (hSq.scale (2⁻¹ : ℝ)))
    have hMatter := (mulWord (hb i j) ((hGr.sub (hW.mul hW hm)).scale (4⁻¹ : ℝ))).sub
      ((raiseB hF).scale (1 / 2))
    refine (mulWord hgs hK |>.add (mulWord hs hMatter)).congr_on fun t z _ => ?_
    funext x
    simp only [pressure, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, pow_two, div_eq_mul_inv,
      Function.comp_apply, baseDensityValues, densityValues, DensityValues.ofCoords,
      DensityValues.coords, h, B, s, F]
    ring
  have hLie : MomentumWord n U S 2 m (fun t z x => momentumLie (P t z) (V t z) x i j) := by
    refine (word_sum fun k => ((mulWord (hv k) ((rp i j).two.diff k)).add
      ((rv k k).mul (rp i j) hm)).sub ((rp k j).mul (rv k i) hm) |>.sub ((rp i k).mul (rv k j) hm))
      |>.congr_on (fun _ _ _ => rfl)
  exact hLie.sub ((mulWord hsg hCurv).add (mulWord hn hPress))

/-- The exact order-three tensor momentum rate has uniformly bounded
parameter derivatives on the order-four ball, before applying spatial TT.
Its representatives use the ordered spatial derivatives on Euclidean volume. -/
theorem continuation_phaseFour_tensorMomentumADM_uniform
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {Y : K → StrongPhaseFourParameter → Amp} {S : K → Set StrongPhaseFourParameter}
    (hy : ∀ t z, z ∈ S t → SmoothEnergy (Y t z))
    (he : ∀ t z, z ∈ S t → coordinates 4 (A.y t) + z.1 = coordinates 4 (Y t z))
    (hb : ∀ t z, z ∈ S t → PhaseFourSmoothAuxiliary z) (n : ℕ) (r : ℝ)
    {m M : ℝ} (hm : 0 < m) (hM : m ≤ M)
    (hDet : ∀ t z, z ∈ S t → ∀ x,
      m ≤ (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ∧
      (baseDensityValues units (Y t z) (phaseFourAuxiliary (A.a t) z) x).metric.det ≤ M)
    (l : List Axis) (hl : l.length ≤ 3) (i j : Axis) :
    HasUniformLpRepresentative n (ball 0 r) S 2 (fun t z x =>
      tensorMomentumADMWord (Y t z) (phaseFourAuxiliary (A.a t) z) l x i j) := by
  let a (t : K) (z : StrongPhaseFourParameter) := phaseFourAuxiliary (A.a t) z
  let V (t : K) (z : StrongPhaseFourParameter) := fun x => (baseDensityValues units (Y t z) (a t z) x).coords
  obtain ⟨hV,hTop,hSix⟩ := continuation_phaseFourValue_uniform_of_smooth A hK hy he hb n r
  obtain ⟨hRate,hR⟩ := continuation_phaseFourRate_uniform_of_smooth A hK hy he hb n r
  let _ : Fact (UniqueDiffOn ℝ (ball (0 : StrongPhaseFourParameter) r)) := ⟨isOpen_ball.uniqueDiffOn⟩
  have hCoeff (f : ValueCoordinates → ℝ)
      (hf : ∀ v, 0 < (DensityValues.ofCoords v).metric.det → ∀ k : ℕ, ContDiffAt ℝ k f v) :
      FourUniformValueCoefficient n (ball 0 r) S (fun t z => f ∘ V t z) ∧
        ∀ t z, z ∈ S t → ∀ k : ℕ, ContDiff ℝ k (f ∘ V t z) := by
    obtain ⟨G,hG,hEq⟩ := valueCoefficient_smooth_extension hm hM f hf
    have h := fourUniformValueCoefficient_comp G hG V (fun t z hz => (hV t z hz)) hTop hSix
    have heq (t : K) (z : StrongPhaseFourParameter) (hz : z ∈ S t) : G ∘ V t z = f ∘ V t z :=
      funext fun x => hEq _ (hDet t z hz x).1 (hDet t z hz x).2
    exact ⟨⟨fun l hl => (h.top l hl).congr_on fun t z hz =>
        congrArg (fun q => spatialDerivative q l) (heq t z hz),
      fun l hl => (h.six l hl).congr_on fun t z hz =>
        congrArg (fun q => spatialDerivative q l) (heq t z hz)⟩,
      fun t z hz k => heq t z hz ▸ (hG k).comp ((hV t z hz) k)⟩
  have h := native_momentum_words (y := Y) (a := a) (m := 3) le_rfl units
    (fun f hf => let h := hCoeff f hf
      ⟨⟨h.2,h.1.top⟩,fun G => G.coefficient_mul h.1 h.2⟩)
    (fun b => MomentumRate.of_uniformRate (hRate b) (fun t z hz => (hR t z hz b).1)) i j
  exact ((h.rep l hl).const_smul units.kappa).congr_on fun _ _ _ => rfl

end QG.Scalar.Geometry.Dirichlet
