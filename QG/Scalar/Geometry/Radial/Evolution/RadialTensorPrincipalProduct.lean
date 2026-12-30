import QG.Scalar.Geometry.Radial.Evolution.RadialProjectedStrainProduct

/-! Physical realization of the input-derivative screen commutator
for a scalar coefficient multiplying one Cartesian tensor derivative. -/

noncomputable section
open Filter MeasureTheory
open scoped Convolution ENNReal

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Scalar.Fields QG.Boson.TensorTests

open private cartesianIntegral_bound from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorL2
open private cartesian_mul_integrable_ae screenedEntry_memLp from QG.Scalar.Geometry.Radial.Mesh.RadialTTCommutatorPhysical
open private realInverseAngular realInverseAngular_norm realInverseAngular_toLp_ae
  from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

abbrev RadialTensorIndex := Axis × Axis
def tensorEntry (a : RadialTensorIndex) : Component := tt a.1 a.2

def fromTensorSpectrum (v : RadialTensorIndex → Space3 → ℂ) : Amp :=
  fun k => Sum.elim (fun a => v a k) (fun _ => 0)

private theorem fromTensor_projection (v : RadialTensorIndex → Space3 → ℂ) (k : Space3)
    (b : RadialTensorIndex) :
    radialMeshFibreProjection k (fromTensorSpectrum v k) (tensorEntry b) =
      ∑ a, screenedEntry (tensorEntry a) (tensorEntry b) (v a) k := by
  simp [radialMeshFibreProjection, Fintype.sum_sum_type, fromTensorSpectrum,
    screenedEntry, tensorEntry, tt, mul_comm]

private theorem radialAngularProductSpectrum_memLp {d v : Space3 → ℂ}
    (hd : Measurable d) (hv : Measurable v) (hd₁ : Integrable d) (hv₂ : MemLp v 2 volume) :
    MemLp (radialAngularProductSpectrum d v) 2 volume := by
  have hK : Measurable (fun p : Space3 × Space3 => d p.2 * v (p.1 - p.2)) :=
    (hd.comp measurable_snd).mul (hv.comp (measurable_fst.sub measurable_snd))
  have hD : eLpNorm (fun k => ‖d k‖ₑ) 1 volume < ∞ := by
    rw [eLpNorm_enorm _ hd.aestronglyMeasurable]
    exact (memLp_one_iff_integrable.mpr hd₁).eLpNorm_lt_top
  have hV : eLpNorm (fun k => ‖v k‖ₑ) 2 volume < ∞ := by
    rw [eLpNorm_enorm _ hv.aestronglyMeasurable]
    exact hv₂.eLpNorm_lt_top
  have h := (cartesianIntegral_bound hd.enorm hv.enorm hD hV hK
    (fun k q => (enorm_mul (d q) (v (k-q))).le)).2.1
  apply (h.const_mul (radialAngularFactor : ℂ)).ae_eq
  exact .of_forall fun k => by
    rfl

/-- The frequency kernel for an input derivative represents the actual
physical commutator. The input tensor is already screened. The norms
of its spectra before the one derivative bound each commutator entry. -/
theorem radial_tensor_principal_product_commutator
    (g : RadialTensorIndex → Function3) (u : RadialTensorIndex → Space3 → ℂ)
    (d : Space3 → ℂ) (i : Axis) (c : ℝ) {D G : ℝ}
    (hd : Measurable d) (hd₁ : Integrable d)
    (hu : ∀ a, Measurable (u a))
    (H : ∀ a, SpatialLpJets 2 3 (g a))
    (huSlot : ∀ a, u a =ᵐ[volume] slotFourier (g a) (H a).value)
    (hTT : ∀ᵐ k ∂volume, Screen k (fromTensorSpectrum u k))
    (hPrice : ∀ a b : RadialTensorIndex,
      let E := fun k => (radialAngularFactor : ℂ) *
        ∫ q, radialScreenCommutatorKernel false d (u a) (tensorEntry a) (tensorEntry b) i k q
      MemLp E 2 volume ∧ lpNorm E 2 volume ≤ D * G) :
    let F : Metric3 := fun x => Matrix.of fun a b =>
      (c + inverseReal d x) * partialD (g (a,b)) i x
    ∃ hF : ∀ a b, MemLp (fun x => F x a b) 2 volume,
      ∀ b : RadialTensorIndex, ‖spatialTT.starProjection (spatialTensorL2 F hF) b -
        spatialTensorL2 F hF b‖ ≤ (Fintype.card RadialTensorIndex : ℝ) * (D * G) := by
  intro F'
  let F : Metric3 := fun x => Matrix.of fun a b => inverseReal d x * partialD (g (a,b)) i x
  let v (a : RadialTensorIndex) := derivWeight i (u a)
  let f (a : RadialTensorIndex) := radialAngularProductSpectrum d (v a)
  let E (a b : RadialTensorIndex) : Space3 → ℂ := fun k => (radialAngularFactor : ℂ) *
    ∫ q, radialScreenCommutatorKernel false d (u a) (tensorEntry a) (tensorEntry b) i k q
  have hv (a : RadialTensorIndex) : Measurable (v a) := by
    change Measurable (fun k : Space3 => (k i : ℂ) * Complex.I * u a k)
    exact (((PiLp.continuous_apply 2 _ i).measurable.complex_ofReal).mul measurable_const).mul (hu a)
  have hvSlot (a : RadialTensorIndex) : v a =ᵐ[volume] slotFourier (partialD (g a) i) ((H a).diff i).value := by
    filter_upwards [huSlot a, angularFourierL2_partialD ((H a).lower (by decide : 1 ≤ 3)) i] with k hk he
    exact (by simpa only [v, derivWeight, hk, mul_comm Complex.I] using he.symm)
  have hv₂ (a : RadialTensorIndex) : MemLp (v a) 2 volume :=
    (Lp.memLp _).ae_eq (hvSlot a).symm
  have hv₁ (a : RadialTensorIndex) : Integrable (v a) :=
    (slotFourier_integrable ((H a).diff i)).congr (hvSlot a).symm
  have hf₂ (a : RadialTensorIndex) : MemLp (f a) 2 volume :=
    radialAngularProductSpectrum_memLp hd (hv a) hd₁ (hv₂ a)
  have hf₁ (a : RadialTensorIndex) : Integrable (f a) :=
    (hd₁.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) (hv₁ a)).smul _
  have hRead (a : RadialTensorIndex) :
      (fun x => F x a.1 a.2) = inverseReal (f a) :=
    (radial_inverseReal_product_of_slotSpectrum hd₁ ((H a).diff i) (hvSlot a)).symm
  have hInv (a : RadialTensorIndex) := realInverseAngular_toLp_ae (hf₁ a) (hf₂ a)
  let hF (a b : Axis) : MemLp (fun x => F x a b) 2 volume :=
    (Lp.memLp _).ae_eq ((hInv (a,b)).trans (hRead (a,b)).symm.eventuallyEq)
  let U : TensorL2 := spatialTensorL2 F hF
  have hU (a b : Axis) : U (a,b) = realInverseAngular ((hf₂ (a,b)).toLp (f (a,b))) := by
    apply Lp.ext
    exact (spatialTensorL2_ae hF a b).trans ((hRead (a,b)).eventuallyEq.trans (hInv (a,b)).symm)
  obtain ⟨hP, hProj⟩ := radial_physical_tt_projection_of_inverse U (v := fromTensorSpectrum f)
    (fun a b => hf₂ (a,b)) (.of_forall fun _ => rfl) hU
  have hTTv : ∀ᵐ k ∂volume, Screen k (fromTensorSpectrum v k) := by
    filter_upwards [hTT] with k hk
    constructor
    · intro a b
      change (k i : ℂ) * Complex.I * u (a,b) k = (k i : ℂ) * Complex.I * u (b,a) k
      exact congrArg (((k i : ℂ) * Complex.I) * ·) (hk.1 a b)
    · constructor
      · change (∑ a, (k i : ℂ) * Complex.I * u (a,a) k) = 0
        rw [← Finset.mul_sum, show (∑ a, u (a,a) k) = 0 from hk.2.1, mul_zero]
      · intro b
        change (∑ a, (k a : ℂ) * ((k i : ℂ) * Complex.I * u (a,b) k)) = 0
        simp_rw [show ∀ a : Axis, (k a : ℂ) * ((k i : ℂ) * Complex.I * u (a,b) k) =
          ((k i : ℂ) * Complex.I) * ((k a : ℂ) * u (a,b) k) from fun a => by ring]
        rw [← Finset.mul_sum, show (∑ a, (k a : ℂ) * u (a,b) k) = 0 from hk.2.2 b, mul_zero]
  have hBefore (b : RadialTensorIndex) : (fun k => ∑ a, screenedEntry (tensorEntry a) (tensorEntry b) (v a) k) =ᵐ[volume]
      v b := by
    filter_upwards [hTTv, Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hs hn
    have he := congrFun (radialMeshFibreProjection_eq_of_screen hn hs) (tensorEntry b)
    rw [fromTensor_projection] at he
    exact he
  have hProdBefore (b : RadialTensorIndex) : (fun k => ∑ a,
      radialAngularProductSpectrum d (screenedEntry (tensorEntry a) (tensorEntry b) (v a)) k) =ᵐ[volume]
      f b := by
    have hInt (a : RadialTensorIndex) : ∀ᵐ k ∂volume, Integrable
        (fun q => d q * screenedEntry (tensorEntry a) (tensorEntry b) (v a) (k-q)) :=
      cartesian_mul_integrable_ae hd
        ((measurable_screenCoordinate _ _).mul (hv a)) hd₁ (screenedEntry_memLp _ _ (hv₂ a))
    filter_upwards [eventually_all.mpr hInt] with k hk
    have hShift := ((volume : Measure Space3).measurePreserving_sub_left k).quasiMeasurePreserving.ae (hBefore b)
    change (∑ a, (radialAngularFactor : ℂ) * ∫ q,
      d q * screenedEntry (tensorEntry a) (tensorEntry b) (v a) (k-q)) =
      (radialAngularFactor : ℂ) * ∫ q, d q * v b (k-q)
    rw [← Finset.mul_sum, ← integral_finsetSum _ (fun a _ => hk a)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hShift] with q hq
    rw [← Finset.mul_sum, hq]
  have hSum (b : RadialTensorIndex) :
      (fun k => ∑ a, E a b k) =ᵐ[volume]
        fun k => radialMeshFibreProjection k (fromTensorSpectrum f k) (tensorEntry b) - f b k := by
    filter_upwards [eventually_all.mpr (fun a : RadialTensorIndex =>
      radial_screen_commutator_inputDerivative_ae hd (hu a) hd₁ (hv₂ a)
        (tensorEntry a) (tensorEntry b)), hProdBefore b] with k hk hB
    calc
      _ = ∑ a, (screenedEntry (tensorEntry a) (tensorEntry b) (f a) k -
          radialAngularProductSpectrum d (screenedEntry (tensorEntry a) (tensorEntry b) (v a)) k) :=
        Finset.sum_congr rfl (fun a _ => hk a)
      _ = _ := by rw [Finset.sum_sub_distrib, fromTensor_projection, show (∑ a,
        radialAngularProductSpectrum d (screenedEntry (tensorEntry a) (tensorEntry b) (v a)) k) =
        f b k from hB]
  let Vmat : Metric3 := fun x => Matrix.of fun a b => partialD (g (a,b)) i x
  let hV (a b : Axis) : MemLp (fun x => Vmat x a b) 2 volume := ((H (a,b)).diff i).value
  let V := spatialTensorL2 Vmat hV
  have hVeq (a b : Axis) : V (a,b) = realInverseAngular ((hv₂ (a,b)).toLp (v (a,b))) := by
    apply Lp.ext
    exact (spatialTensorL2_ae hV a b).trans
      ((slotFourier_inverse_ae (((H (a,b)).diff i).lower (by decide))
        (hv₁ (a,b)) (hvSlot (a,b)).symm).trans
        (realInverseAngular_toLp_ae (hv₁ (a,b)) (hv₂ (a,b))).symm)
  obtain ⟨hPV, hPVEq⟩ := radial_physical_tt_projection_of_inverse V (v := fromTensorSpectrum v)
    (fun a b => hv₂ (a,b)) (.of_forall fun _ => rfl) hVeq
  have hFixed : spatialTT.starProjection V = V := by
    ext ⟨a,b⟩ : 1
    rw [hPVEq a b, hVeq a b]
    congr 1
    apply Lp.ext
    filter_upwards [(hPV a b).coeFn_toLp, (hv₂ (a,b)).coeFn_toLp, hBefore (a,b)] with k h₁ h₂ hk
    rw [h₁, h₂, ← show tensorEntry (a,b) = tt a b from rfl, fromTensor_projection]
    exact hk
  let hF' (a b : Axis) : MemLp (fun x => F' x a b) 2 volume :=
    ((hF a b).add ((hV a b).const_mul c)).ae_eq <| .of_forall fun x => by
      change inverseReal d x * partialD (g (a,b)) i x + c * partialD (g (a,b)) i x =
        (c + inverseReal d x) * partialD (g (a,b)) i x
      ring
  have hAlg : spatialTensorL2 F' hF' = U + c • V := by
    ext ⟨a,b⟩ : 1
    change spatialTensorL2 F' hF' (a,b) = U (a,b) + c • V (a,b)
    apply Lp.ext
    filter_upwards [spatialTensorL2_ae hF' a b, spatialTensorL2_ae hF a b, spatialTensorL2_ae hV a b,
      Lp.coeFn_add (U (a,b)) (c • V (a,b)), Lp.coeFn_smul c (V (a,b))] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₄, Pi.add_apply, h₅, Pi.smul_apply, smul_eq_mul, show U (a,b) x = _ from h₂,
      show V (a,b) x = _ from h₃]
    change (c + inverseReal d x) * partialD (g (a,b)) i x =
      inverseReal d x * partialD (g (a,b)) i x + c * partialD (g (a,b)) i x
    ring
  have hDiff : spatialTT.starProjection (spatialTensorL2 F' hF') - spatialTensorL2 F' hF' =
      spatialTT.starProjection U - U := by
    rw [hAlg, map_add, map_smul, hFixed]
    abel
  refine ⟨hF', fun b => ?_⟩
  change ‖(spatialTT.starProjection (spatialTensorL2 F' hF') - spatialTensorL2 F' hF') b‖ ≤ _
  rw [hDiff]
  have hLp := memLp_finsetSum' (μ := (volume : Measure Space3)) Finset.univ
    (fun a _ => (hPrice a b).1)
  have hEq :
      ((hP b.1 b.2).toLp _ - (hf₂ b).toLp (f b)) = hLp.toLp _ := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub ((hP b.1 b.2).toLp _) ((hf₂ b).toLp _),
      (hP b.1 b.2).coeFn_toLp, (hf₂ b).coeFn_toLp, hLp.coeFn_toLp, hSum b]
      with k hh hp hf hL hS
    exact hh.trans ((congrArg₂ (· - ·) hp hf).trans (hS.symm.trans hL.symm))
  change ‖spatialTT.starProjection U b - U b‖ ≤ _
  rw [show spatialTT.starProjection U b = _ from hProj b.1 b.2,
    show U b = _ from hU b.1 b.2, ← map_sub, hEq]
  refine (realInverseAngular_norm _).trans ?_
  rw [Lp.norm_toLp]
  change lpNorm (∑ a, E a b) 2 volume ≤ _
  exact (lpNorm_sum_le (s := Finset.univ) (fun a _ => (hPrice a b).1) (by norm_num)).trans
    (by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun a _ => (hPrice a b).2))

end QG.Scalar.Geometry
