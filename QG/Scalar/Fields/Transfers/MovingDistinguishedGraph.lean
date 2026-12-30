import QG.Scalar.Fields.Transfers.MovingDistinguishedAdjointForm
import QG.Scalar.Fields.Transfers.MovingDistinguishedTransferEnergy

/-! Conjugation of the bounded distinguished row on the free-energy graphs. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal QG.Spectral
open private movingDistinguishedEndEnergy_nonneg movingDistinguishedEndEnergy_measurable
  movingDistinguishedIncoming_measurable MovingDistinguishedGuard.prepare_commutes
  from QG.Scalar.Fields.Transfers.MovingDistinguishedTransferEnergy
open private movingDistinguishedFlip movingDistinguishedFlip_preserving
  movingDistinguished_transfer_inner_integrable movingDistinguished_transfer_inner_integral
  from QG.Scalar.Fields.Transfers.MovingDistinguishedAdjoint

variable {H : Hilbert} {d e : ℕ}

private def distinguishedGraphInverseSymbol (m : ℕ) (s : ℝ) : ℂ :=
  ((1+|s|)^(-(m : ℝ)) : ℝ)

private theorem distinguishedGraphInverseSymbol_borel (m : ℕ) :
    IsBoundedBorel (distinguishedGraphInverseSymbol m) := by
  refine ⟨by unfold distinguishedGraphInverseSymbol; fun_prop, 1, fun s => ?_⟩
  rw [distinguishedGraphInverseSymbol,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (le_add_of_nonneg_right (abs_nonneg s)) (neg_nonpos.mpr (Nat.cast_nonneg m))

private theorem distinguishedGraphInverseSymbol_apply (m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    distinguishedGraphInverseSymbol m s = (((1+s)^m)⁻¹ : ℝ) := by
  rw [distinguishedGraphInverseSymbol,abs_of_nonneg hs,Real.rpow_neg (by positivity),
    Real.rpow_natCast]

def distinguishedGraphRatio (h : ℝ) (m : ℕ) {n : ℕ}
    (p : (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e) : ℝ :=
  ((1+movingDistinguishedEndEnergy h p.1) /
    (1+movingDistinguishedEndEnergy h (movingDistinguishedIncoming p)))^m

private theorem distinguishedGraphRatio_measurable (h : ℝ) (m n : ℕ) :
    Measurable (distinguishedGraphRatio (d := d) (e := e) (n := n) h m) := by
  exact (((movingDistinguishedEndEnergy_measurable h).comp measurable_fst).const_add 1 |>.div
    (((movingDistinguishedEndEnergy_measurable h).comp movingDistinguishedIncoming_measurable).const_add 1)
    ).pow_const m

private theorem distinguishedGraphRatio_identity {h : ℝ} (hh : 0 ≤ h) (m n : ℕ)
    (p : (MovingDistinguishedActive d × (Space3 × Modes n)) × MovingDistinguishedActive e) :
    conj (distinguishedGraphInverseSymbol m (movingDistinguishedEndEnergy h p.1)) *
      (distinguishedGraphRatio h m p : ℂ) =
      distinguishedGraphInverseSymbol m (movingDistinguishedEndEnergy h (movingDistinguishedIncoming p)) := by
  have hx := movingDistinguishedEndEnergy_nonneg hh p.1
  have hy := movingDistinguishedEndEnergy_nonneg hh (movingDistinguishedIncoming p)
  have hx₁ : 0 < 1+movingDistinguishedEndEnergy h p.1 := by linarith
  rw [distinguishedGraphInverseSymbol_apply m hx,distinguishedGraphInverseSymbol_apply m hy,
    Complex.conj_ofReal,← Complex.ofReal_mul]
  norm_cast
  rw [distinguishedGraphRatio,div_pow,← mul_div_assoc,inv_mul_cancel₀ (pow_ne_zero _ hx₁.ne'),
    one_div]

set_option maxHeartbeats 2000000 in
/-- An actual support bound for the free energy transferred by an original
Fock row gives a bounded conjugation on every free-energy graph. The
bound is uniform over the hard momentum and the unrestricted spectators.
The inverse graph identity holds on the entire completed Fock space. -/
theorem movingDistinguished_graph_realization (S : Sectors H) (G₁ G₂ : MovingDistinguishedGuard)
    {h : ℝ} (hh : 0 < h) (m : ℕ) {c : ℝ} (hc : 0 ≤ c)
    {K : ∀ n, MovingDistinguishedKernel d e n}
    {D : MovingDistinguishedActive d × MovingDistinguishedActive e → ℂ}
    (hD : MemLp D 2 ((movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e)))
    (hK : ∀ n, AEStronglyMeasurable (K n)
      (((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
        (movingDistinguishedActiveMeasure e)))
    (hMajor : ∀ n, ∀ᵐ p ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), ‖K n p‖ ≤ ‖D (p.1.1,p.2)‖)
    (hTransfer : ∀ n, ∀ᵐ p ∂((movingDistinguishedActiveMeasure d).prod (volume.prod (dm n))).prod
      (movingDistinguishedActiveMeasure e), K n p ≠ 0 →
      |movingDistinguishedEndEnergy h p.1 -
        movingDistinguishedEndEnergy h (movingDistinguishedIncoming p)| ≤ c)
    {T : Op H}
    (hT : ∀ u v, ⟪u,T v⟫_ℂ = movingDistinguishedDividedForm S
      (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft
      (movingDistinguishedPhysicalTransfer 1 1) K) :
    let E := (S.fock h).energy
    let C := Real.sqrt (∫ p, ‖D p‖^2
      ∂(movingDistinguishedActiveMeasure d).prod (movingDistinguishedActiveMeasure e))
    ∃ Tm : Op H, ‖Tm‖ ≤ (1+c)^m * C * G₁.price S d * G₂.price S e ∧
      (∀ v, Graph (E.power m) (T (graphInverse E m v)) (Tm v)) ∧
      ∀ u v, ⟪u,Tm v⟫_ℂ = movingDistinguishedDividedForm S
        (G₁.prepare S u) (G₂.prepare S v) G₁.hard G₂.hard G₁.soft G₂.soft
        (movingDistinguishedPhysicalTransfer 1 1)
        (fun n p => (distinguishedGraphRatio h m p : ℂ) * K n p) := by
  intro E C
  let I := graphInverse E m
  let g := distinguishedGraphInverseSymbol m
  have hg := distinguishedGraphInverseSymbol_borel m
  let q := movingDistinguishedPhysicalTransfer (d := d) (e := e) 1 1
  have hq : Measurable q := movingDistinguishedPhysicalTransfer_measurable 1 1
  let b := (1+c)^m
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let μ := movingDistinguishedActiveMeasure d
  let ν := movingDistinguishedActiveMeasure e
  let M (p : MovingDistinguishedActive d × MovingDistinguishedActive e) : ℂ := (b : ℂ) * D p
  let Km (n : ℕ) : MovingDistinguishedKernel d e n :=
    fun p => (distinguishedGraphRatio h m p : ℂ) * K n p
  have hM : MemLp M 2 (μ.prod ν) := hD.const_mul _
  have hKm n : AEStronglyMeasurable (Km n) ((μ.prod (volume.prod (dm n))).prod ν) :=
    (distinguishedGraphRatio_measurable h m n).complex_ofReal.aestronglyMeasurable.mul (hK n)
  have hBound n : ∀ᵐ p ∂(μ.prod (volume.prod (dm n))).prod ν, ‖Km n p‖ ≤ ‖M (p.1.1,p.2)‖ := by
    filter_upwards [hMajor n,hTransfer n] with p hp ht
    by_cases hz : K n p = 0
    · simp [Km,hz]
    have hx := movingDistinguishedEndEnergy_nonneg hh.le p.1
    have hy := movingDistinguishedEndEnergy_nonneg hh.le (movingDistinguishedIncoming p)
    have hr : distinguishedGraphRatio h m p ≤ b := by
      simpa only [distinguishedGraphRatio,b,div_one] using
        (movingDistinguished_end_energy_ratio hx hy zero_lt_one (ht hz) m).1
    have hr₀ : 0 ≤ distinguishedGraphRatio h m p := by
      unfold distinguishedGraphRatio
      positivity
    simp only [Km,M,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,Real.norm_of_nonneg hr₀]
    exact mul_le_mul hr hp (norm_nonneg _) hb
  obtain ⟨Tm,hTm,hFm⟩ := movingDistinguished_capped_operator S G₁ G₂ hq hM hKm hBound
  have hPrice : Real.sqrt (∫ p, ‖M p‖^2 ∂μ.prod ν) = b*C := by
    simp only [M,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,mul_pow,integral_const_mul]
    rw [Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb]
  change ‖Tm‖ ≤ Real.sqrt (∫ p, ‖M p‖^2 ∂μ.prod ν) * G₁.price S d * G₂.price S e at hTm
  rw [hPrice] at hTm
  refine ⟨Tm,hTm,?_,hFm⟩
  have hE : E.nonnegative := (S.energyScale hh).nonnegative
  have hI (v : H.E) : I v = E.bounded g v := rfl
  have hSelf := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (graphInverse_self hE m)
  intro v
  apply (graphInverse_iff hE m _ _).mpr
  apply ext_inner_left ℂ
  intro u
  change ⟪u,T (I v)⟫_ℂ = ⟪u,I (Tm v)⟫_ℂ
  have hPair : ⟪I u,Tm v⟫_ℂ = ⟪u,I (Tm v)⟫_ℂ := hSelf u (Tm v)
  rw [← hPair,hT,hFm]
  unfold movingDistinguishedDividedForm
  apply tsum_congr
  intro n
  let U (v : H.E) := movingDistinguishedDividedWave (d := d) (n := n) G₁.hard G₁.soft
    (S.wave (1+(d+n)) (G₁.prepare S v))
  let V (v : H.E) := movingDistinguishedDividedWave (d := e) (n := n) G₂.hard G₂.soft
    (S.wave (1+(e+n)) (G₂.prepare S v))
  have hU : U (I u) =ᵐ[μ.prod (volume.prod (dm n))] fun p =>
      g (movingDistinguishedEndEnergy h p) * U u p := by
    dsimp only [U]
    rw [hI,MovingDistinguishedGuard.prepare_commutes G₁ S h hg]
    exact movingDistinguished_end_energy_bounded S h hg _ _ _
  have hV : V (I v) =ᵐ[ν.prod (volume.prod (dm n))] fun p =>
      g (movingDistinguishedEndEnergy h p) * V v p := by
    dsimp only [V]
    rw [hI,MovingDistinguishedGuard.prepare_commutes G₂ S h hg]
    exact movingDistinguished_end_energy_bounded S h hg _ _ _
  have hL := movingDistinguished_transfer_inner_integrable μ ν (dm n) hq (hK n) hD
    (G₁.endpoint_memLp S u d n) (G₂.endpoint_memLp S (I v) e n) (hMajor n)
  have hR := movingDistinguished_transfer_inner_integrable μ ν (dm n) hq (hKm n) hM
    (G₁.endpoint_memLp S (I u) d n) (G₂.endpoint_memLp S v e n) (hBound n)
  unfold movingDistinguishedDividedTerm
  rw [movingDistinguished_transfer_inner_integral μ ν (dm n) hL,
    movingDistinguished_transfer_inner_integral μ ν (dm n) hR]
  have hF := (movingDistinguishedFlip_preserving μ ν (dm n) hq).quasiMeasurePreserving
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hU,
    hF.ae (Measure.quasiMeasurePreserving_fst.ae hV)] with p hp hp'
  change conj (U u p.1) * (K n p * V (I v) (movingDistinguishedIncoming p)) =
    conj (U (I u) p.1) * (Km n p * V v (movingDistinguishedIncoming p))
  change V (I v) (movingDistinguishedIncoming p) =
    g (movingDistinguishedEndEnergy h (movingDistinguishedIncoming p)) *
      V v (movingDistinguishedIncoming p) at hp'
  rw [hp,hp',map_mul]
  have he := distinguishedGraphRatio_identity hh.le m n p
  unfold Km
  linear_combination -conj (U u p.1) * K n p * V v (movingDistinguishedIncoming p) * he

end QG.Scalar.Fields
