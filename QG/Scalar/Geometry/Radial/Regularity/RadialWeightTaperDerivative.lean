import QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTaperCommutator
import QG.Scalar.Geometry.Radial.Evolution.RadialSpatialWeight
import QG.Scalar.Geometry.Radial.Regularity.RadialWeightTaperSpectra
import QG.Scalar.Fields.Peierls.WaitBoundaryFourier

/-! The literal taper commutator on Cartesian derivatives of physical slots. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Scalar.Fields QG.Canonical

open private realInverseAngular realInverseAngular_toLp_ae from QG.Scalar.Geometry.Dirichlet.Plancherel
open private hermitianPart from QG.Scalar.Geometry.Radial.Regularity.RadialWeightTaperSpectra

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

/-- Bounded real multiplication by a coefficient with a constant end
has a commutator with the physical taper that loses no derivative. -/
theorem radial_weight_taper_derivative_bound {χ : Space3 → ℝ} (hχM : Measurable χ)
    (hχ : ∀ k, χ k ∈ Icc 0 1) (hEven : ∀ k, χ (-k) = χ k)
    {C : ℝ} (hC : 0 ≤ C)
    (hSymbol : ∀ k l : Space3, ‖k‖ * |χ k - χ l| ≤ C * ‖k-l‖ ∧
      ‖l‖ * |χ k - χ l| ≤ C * ‖k-l‖)
    {w : Function3} (hw : AEStronglyMeasurable w volume) {D : ℝ}
    (hD : ∀ᵐ x ∂volume, ‖w x‖ ≤ D)
    {c : ℝ} {d : Space3 → ℂ} (hd : Measurable d) (hd₁ : Integrable d)
    (hdS : ∀ k, conj (d (-k)) = d k)
    (hdP : MemLp (fun k => ‖k‖ * ‖d k‖) 1 volume)
    (hW : ∀ᵐ x ∂volume, w x = c + inverseReal d x)
    {f : Function3} (H : SpatialLpJets 2 3 f) (i : Axis) :
    let Q := radialPhysicalTaper hχM hχ
    let M := radialSpatialWeight hw hD
    let v := ((H.diff i).value).toLp (partialD f i)
    ‖Q (M v) - M (Q v)‖ ≤
      ‖(radialAngularFactor : ℂ)‖ * C * lpNorm (fun k => ‖k‖ * ‖d k‖) 1 volume *
        ‖H.value.toLp f‖ := by
  intro Q M v
  let F := H.value.toLp f
  let Z := angularFourierL2 F
  let u := hermitianPart (⇑Z)
  have hZ : Measurable (⇑Z) := Lp.stronglyMeasurable Z |>.measurable
  have hu : Measurable u := measurable_const.mul
    (hZ.add (Complex.continuous_conj.measurable.comp (hZ.comp measurable_neg)))
  have hZu : (⇑Z) =ᵐ[volume] u := by
    filter_upwards [angularFourierL2_reality (H.lower (by decide : 1 ≤ 3))] with k hk
    change Z k = hermitianPart (⇑Z) k
    rw [hermitianPart,show conj (Z (-k)) = Z k from hk]
    ring
  have huS (k : Space3) : conj (u (-k)) = u k := by
    simp only [u,hermitianPart,map_mul,map_add,map_div₀,map_one,Complex.conj_ofNat,
      Complex.conj_conj,neg_neg]
    ring
  have hu₂ : MemLp u 2 volume := (Lp.memLp Z).ae_eq hZu
  let V := angularFourierL2 v
  have hDu : (⇑V) =ᵐ[volume] derivWeight i u := by
    filter_upwards [angularFourierL2_partialD (H.lower (by decide : 1 ≤ 3)) i,hZu] with k hk hku
    rw [show V k = Complex.I * (k i : ℂ) * Z k from hk,derivWeight,← hku,mul_comm Complex.I]
  have hdu₁ : Integrable (derivWeight i u) :=
    (slotFourier_integrable (H.diff i)).congr hDu
  have hdu₂ : MemLp (derivWeight i u) 2 volume := (Lp.memLp V).ae_eq hDu
  have hdUS (k : Space3) : conj (derivWeight i u (-k)) = derivWeight i u k := by
    simp only [derivWeight,map_mul,PiLp.neg_apply,Complex.ofReal_neg,map_neg,
      Complex.conj_ofReal,Complex.conj_I,huS,neg_mul,mul_neg,neg_neg]
  have hfv := slotFourier_inverse_ae ((H.diff i).lower (by decide : 1 ≤ 2)) hdu₁ hDu
  have hvRep : ⇑v =ᵐ[volume] inverseReal (derivWeight i u) :=
    (H.diff i).value.coeFn_toLp.trans hfv
  have hvTransform : v = realInverseAngular (hdu₂.toLp (derivWeight i u)) :=
    Lp.ext (hvRep.trans (realInverseAngular_toLp_ae hdu₁ hdu₂).symm)
  have hQv : ⇑(Q v) =ᵐ[volume] inverseReal (fun k => (χ k : ℂ) * derivWeight i u k) := by
    rw [hvTransform]
    exact radialPhysicalTaper_inverseReal hχM hχ hdu₁ hdu₂ hdUS
  obtain ⟨p,q,hp,hq,hPrice⟩ := radialPhysicalTaper_derivative_commutator
    hχM hχ hEven hC hSymbol hd hu hd₁ hdS hdP hu₂ huS i hdu₁ hdu₂
  have he₁ : M v = c • v + p := by
    apply Lp.ext
    filter_upwards [radialSpatialWeight_apply hw hD v,Lp.coeFn_add (c • v) p,Lp.coeFn_smul c v,
      hp,hvRep,hW] with x hMv hAdd hSm hP hV hW
    rw [hMv,hAdd,Pi.add_apply,hSm,Pi.smul_apply,hP,hV,hW]
    simp only [smul_eq_mul]
    ring
  have he₂ : M (Q v) = c • Q v + q := by
    apply Lp.ext
    filter_upwards [radialSpatialWeight_apply hw hD (Q v),Lp.coeFn_add (c • Q v) q,
      Lp.coeFn_smul c (Q v),hq,hQv,hW] with x hMv hAdd hSm hP hV hW
    rw [hMv,hAdd,Pi.add_apply,hSm,Pi.smul_apply,hP,hV,hW]
    simp only [smul_eq_mul]
    ring
  have hnorm : lpNorm u 2 volume = ‖F‖ := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hZu.symm]
    rw [← Lp.norm_def]
    have he := angularFourierL2_real_inner F F
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, real_inner_self_eq_norm_sq] at he
    change ‖Z‖ ^ 2 = ‖F‖ ^ 2 at he
    nlinarith [norm_nonneg Z,norm_nonneg F]
  rw [he₁,he₂,map_add,map_smul]
  rw [show c • Q v + Q p - (c • Q v + q) = Q p - q by abel]
  exact hnorm ▸ hPrice

end QG.Scalar.Geometry.Dirichlet
