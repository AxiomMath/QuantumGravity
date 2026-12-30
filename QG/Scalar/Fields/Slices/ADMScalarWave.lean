import QG.Scalar.Fields.Reconstruction.CausalCone
import QG.Scalar.Geometry.Spacetime.GaugeCalculus

/-! First-order reduction of the scalar wave operator in ADM coordinates. -/

noncomputable section

open Matrix
open scoped Matrix

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Gauge

/-- The unnormalized normal derivative, with the shift subtracted. -/
def admNormalD (V : Four → Axis → ℝ) (u : Function4) (p : Four) : ℝ :=
  d4 u 0 p - ∑ k, V p k * d4 u k.succ p

/-- The normal derivative, after dividing by the lapse. -/
def admUnitNormalD (N : Function4) (V : Four → Axis → ℝ) (u : Function4) : Function4 :=
  fun p => admNormalD V u p / N p

/-- Connection contribution to the covariant wave operator. -/
def waveConnectionTerm (g : Metric4) (u : Function4) (p : Four) : ℝ :=
  ∑ i, ∑ j, (g p)⁻¹ i j * ∑ k, connection g p k i j * d4 u k p

private theorem contract_adm_inv (h : Mat3) (N : ℝ) (V : Axis → ℝ) (S : Tensor)
    (hh : h.PosDef) (hN : 0 < N) :
    let b := fun j => (S 0 j - ∑ k : Axis, V k * S k.succ j) / N
    contract (assemble h N V)⁻¹ S =
      (∑ j : Axis, ∑ k : Axis, h⁻¹ j k * S k.succ j.succ) -
        b 0 / N + ∑ j : Axis, V j * b j.succ / N := by
  dsimp only
  let A := (assemble h N V)⁻¹
  let b := fun j => (S 0 j - ∑ k : Axis, V k * S k.succ j) / N
  have hA : A.IsSymm := (assemble_symm h N V (isHermitian_iff_isSymm.mp hh.1)).inv
  have ht : contract A S = ∑ j, (A *ᵥ fun i => S i j) j := by
    unfold contract
    rw [Finset.sum_comm]
    simp only [mulVec,dotProduct]
    exact Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun i _ => by rw [hA.apply j i]
  change contract A S = _ - b 0 / N + _
  rw [ht, Fin.sum_univ_succ]
  have he (j : Index) : A *ᵥ (fun i => S i j) =
      Fin.cases (-b j / N) (fun i => (h⁻¹ *ᵥ fun k => S k.succ j) i + V i * b j / N) :=
    inv_assemble_mulVec h N V hh hN _
  simp_rw [he]
  simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib, mulVec, dotProduct]
  ring

private theorem admNormalD_mul {V : Four → Axis → ℝ} {u v : Function4} {p : Four}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    admNormalD V (fun q => u q * v q) p =
      admNormalD V u p * v p + u p * admNormalD V v p := by
  unfold admNormalD
  simp_rw [d4_mul hu hv]
  simp only [mul_add, Finset.sum_add_distrib]
  have he (k : Axis) : V p k * (u p * d4 v k.succ p) = u p * (V p k * d4 v k.succ p) := by ring
  have hf (k : Axis) : V p k * (d4 u k.succ p * v p) = (V p k * d4 u k.succ p) * v p := by ring
  simp_rw [he,hf, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- The spatial derivative equations in the ADM first-order reduction
hold identically for the gradient of a smooth scalar. -/
theorem adm_wave_gradient_equation {V : Four → Axis → ℝ} {N u : Function4}
    (hV : ∀ i, ContDiff ℝ 1 (fun p => V p i)) (hNc : ContDiff ℝ 1 N)
    (hN : ∀ p, 0 < N p) (hu : ContDiff ℝ 2 u) (p : Four) (i : Axis) :
    admNormalD V (d4 u i.succ) p =
      N p * d4 (admUnitNormalD N V u) i.succ p +
        d4 N i.succ p * admUnitNormalD N V u p +
        ∑ k, d4 (fun q => V q k) i.succ p * d4 u k.succ p := by
  have hs (j : Index) : ContDiff ℝ 1 (d4 u j) := d4_smooth hu j
  have hprod (k : Axis) : ContDiff ℝ 1 (fun q => V q k * d4 u k.succ q) :=
    (hV k).mul (hs k.succ)
  have hD : ContDiff ℝ 1 (admNormalD V u) := (hs 0).sub (ContDiff.sum fun k _ => hprod k)
  have hB : ContDiff ℝ 1 (admUnitNormalD N V u) := hD.div hNc fun q => (hN q).ne'
  have hDB : admNormalD V u = fun q => N q * admUnitNormalD N V u q := by
    funext q
    simp only [admUnitNormalD]
    field_simp [(hN q).ne']
  have h₁ : d4 (admNormalD V u) i.succ p =
      d4 N i.succ p * admUnitNormalD N V u p + N p * d4 (admUnitNormalD N V u) i.succ p := by
    rw [hDB, d4_mul (hNc.differentiable one_ne_zero p) (hB.differentiable one_ne_zero p)]
  have h₂ : d4 (admNormalD V u) i.succ p =
      admNormalD V (d4 u i.succ) p -
        ∑ k, d4 (fun q => V q k) i.succ p * d4 u k.succ p := by
    unfold admNormalD
    have he : d4 (fun p => d4 u 0 p - ∑ k, V p k * d4 u k.succ p) i.succ p =
      d4 (d4 u 0) i.succ p - d4 (fun p => ∑ k, V p k * d4 u k.succ p) i.succ p := by
      change fderiv ℝ (fun p => d4 u 0 p - ∑ k, V p k * d4 u k.succ p) p (unit4 i.succ) = _
      rw [fderiv_fun_sub ((hs 0).differentiable one_ne_zero p)
        ((ContDiff.sum fun k _ => hprod k).differentiable one_ne_zero p)]
      rfl
    rw [he]
    rw [d4_sum _ (fun k _ => (hprod k).differentiable one_ne_zero p)]
    simp_rw [d4_mul ((hV _).differentiable one_ne_zero p)
      ((hs _).differentiable one_ne_zero p)]
    simp only [Finset.sum_add_distrib]
    rw [d4_comm hu 0 i.succ]
    have hc (k : Axis) : d4 (d4 u k.succ) i.succ p = d4 (d4 u i.succ) k.succ p :=
      d4_comm hu k.succ i.succ p
    simp_rw [hc]
    ring
  linarith only [h₁,h₂]

private theorem admNormalD_sub {V : Four → Axis → ℝ} {u v : Function4} {p : Four}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    admNormalD V (fun q => u q - v q) p = admNormalD V u p - admNormalD V v p := by
  have h (i : Index) : d4 (fun q => u q - v q) i p = d4 u i p - d4 v i p := by
    change fderiv ℝ (fun q => u q - v q) p (unit4 i) = _
    rw [fderiv_fun_sub hu hv]
    rfl
  simp only [admNormalD,h,mul_sub,Finset.sum_sub_distrib]
  ring

private theorem admNormalD_sum {ι : Type*} {V : Four → Axis → ℝ}
    (s : Finset ι) {u : ι → Function4} {p : Four} (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) p) :
    admNormalD V (fun q => ∑ i ∈ s, u i q) p = ∑ i ∈ s, admNormalD V (u i) p := by
  unfold admNormalD
  simp_rw [d4_sum s hu, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := s)]

/-- The normal derivative equation for the actual scalar wave operator.
The sign of the forcing is fixed by the timelike inverse metric entry. -/
theorem adm_wave_normal_equation {h : Four → Mat3} {V : Four → Axis → ℝ} {N u : Function4}
    (hh : ∀ p, (h p).PosDef) (hV : ∀ i, ContDiff ℝ 1 (fun p => V p i))
    (hNc : ContDiff ℝ 1 N) (hN : ∀ p, 0 < N p) (hu : ContDiff ℝ 2 u) (p : Four) :
    let g : Metric4 := fun q => assemble (h q) (N q) (V q)
    let b := admUnitNormalD N V u
    admNormalD V b p =
      N p * (∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j * d4 (d4 u i.succ) j.succ p) -
        N p * box g u p - N p * waveConnectionTerm g u p -
        (admNormalD V N p * b p + ∑ k, admNormalD V (fun q => V q k) p * d4 u k.succ p) / N p := by
  dsimp only
  let g := fun q => assemble (h q) (N q) (V q)
  let b := admUnitNormalD N V u
  let W (k : Axis) := d4 u k.succ
  let D (f : Function4) := admNormalD V f p
  let S : Tensor := Matrix.of fun i j => d4 (d4 u j) i p
  let Q : ℝ := ∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j * d4 (d4 u i.succ) j.succ p
  let L : ℝ := ∑ k, D (fun q => V q k) * W k p
  let M : ℝ := ∑ k, V p k * D (W k)
  have hs (j : Index) : ContDiff ℝ 1 (d4 u j) := d4_smooth hu j
  have hprod (k : Axis) : ContDiff ℝ 1 (fun q => V q k * W k q) :=
    (hV k).mul (hs k.succ)
  have hD : ContDiff ℝ 1 (admNormalD V u) := (hs 0).sub (ContDiff.sum fun k _ => hprod k)
  have hB : ContDiff ℝ 1 b := hD.div hNc fun q => (hN q).ne'
  have hDB : admNormalD V u = fun q => N q * b q := by
    funext q
    simp only [b,admUnitNormalD]
    field_simp [(hN q).ne']
  have hDn : D (admNormalD V u) = D N * b p + N p * D b := by
    unfold D
    rw [hDB, admNormalD_mul (hNc.differentiable one_ne_zero p) (hB.differentiable one_ne_zero p)]
  have hDsecond : D (admNormalD V u) = D (d4 u 0) - L - M := by
    change admNormalD V (fun q => d4 u 0 q - ∑ k, V q k * W k q) p = _
    rw [admNormalD_sub ((hs 0).differentiable one_ne_zero p)
      ((ContDiff.sum fun k _ => hprod k).differentiable one_ne_zero p),
      admNormalD_sum _ (fun k _ => (hprod k).differentiable one_ne_zero p)]
    have hp (k : Axis) : admNormalD V (fun q => V q k * W k q) p =
        D (fun q => V q k) * W k p + V p k * D (W k) :=
      admNormalD_mul ((hV k).differentiable one_ne_zero p) ((hs k.succ).differentiable one_ne_zero p)
    simp_rw [hp]
    simp only [Finset.sum_add_distrib]
    change D (d4 u 0) - (L + M) = _
    ring
  have hbox : box g u p + waveConnectionTerm g u p = contract (g p)⁻¹ S := by
    unfold box waveConnectionTerm contract S
    simp only [Matrix.of_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  have hmain : box g u p + waveConnectionTerm g u p =
      Q - (D (d4 u 0) - M) / N p ^ 2 := by
    rw [hbox]
    have hc := contract_adm_inv (h p) (N p) (V p) S (hh p) (hN p)
    change contract (g p)⁻¹ S =
      Q - (D (d4 u 0) / N p) / N p + ∑ k, V p k * (D (W k) / N p) / N p at hc
    rw [hc]
    have he (k : Axis) : V p k * (D (W k) / N p) / N p =
        (V p k * D (W k)) / (N p ^ 2) := by
      field_simp [(hN p).ne']
    simp_rw [he, ← Finset.sum_div]
    change Q - (D (d4 u 0) / N p) / N p + M / N p ^ 2 = _
    rw [sub_div]
    field_simp [(hN p).ne']
    ring
  change D b = N p * Q - N p * box g u p - N p * waveConnectionTerm g u p -
      (D N * b p + L) / N p
  have h₁ : N p * D b = D (d4 u 0) - M - (D N * b p + L) := by
    linarith only [hDn,hDsecond]
  have h₃ : N p ^ 2 * (box g u p + waveConnectionTerm g u p) =
      N p ^ 2 * Q - (D (d4 u 0) - M) := by
    rw [hmain, mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ (hN p).ne')]
  apply (mul_left_cancel₀ (hN p).ne')
  rw [h₁]
  field_simp [(hN p).ne']
  nlinarith only [h₃]

/-- The gradient, normal derivative and original scalar in the order of
the ADM wave energy. -/
def admScalarWaveState (N : Function4) (V : Four → Axis → ℝ)
    (u : Function4) (p : Four) : ADMFirstOrderState :=
  (admUnitNormalD N V u p, fun k => d4 u k.succ p, u p)

def admWaveStateD (U : Four → ADMFirstOrderState) (i : Index) (p : Four) : ADMFirstOrderState :=
  (d4 (fun q => (U q).1) i p, fun k => d4 (fun q => (U q).2.1 k) i p,
    d4 (fun q => (U q).2.2) i p)

/-- The physical wave block satisfies the first-order equation with exactly
the signed ADM flux matrices. The right side displays the lower terms
and the covariant scalar wave operator with their signs. -/
theorem admScalarWaveState_equation {h : Four → Mat3} {V : Four → Axis → ℝ} {N u : Function4}
    (hh : ∀ p, (h p).PosDef) (hV : ∀ i, ContDiff ℝ 1 (fun p => V p i))
    (hNc : ContDiff ℝ 1 N) (hN : ∀ p, 0 < N p) (hu : ContDiff ℝ 2 u) (p : Four) :
    let g : Metric4 := fun q => assemble (h q) (N q) (V q)
    let b := admUnitNormalD N V u
    let U := admScalarWaveState N V u
    admWaveStateD U 0 p +
        ∑ k : Axis, admWaveSymbol (h p) (N p) (V p) (fun i => axis k i)
          (admWaveStateD U k.succ p) =
      (-N p * box g u p - N p * waveConnectionTerm g u p -
        (admNormalD V N p * b p + ∑ k, admNormalD V (fun q => V q k) p * d4 u k.succ p) / N p,
        fun i => d4 N i.succ p * b p + ∑ k, d4 (fun q => V q k) i.succ p * d4 u k.succ p,
        N p * b p) := by
  dsimp only
  let b := admUnitNormalD N V u
  let W (k : Axis) := d4 u k.succ
  let g : Metric4 := fun q => assemble (h q) (N q) (V q)
  have he (k : Axis) (v : Axis → ℝ) : (fun j => axis k j) ⬝ᵥ v = v k := by
    simp [dotProduct,axis]
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum,admScalarWaveState,admWaveStateD,admWaveSymbol,
      admSpatialPair,he,neg_mul,Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum]
    have hprincipal :
        (∑ k : Axis, ((h p)⁻¹ *ᵥ fun j : Axis => d4 (W j) k.succ p) k) =
          ∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j * d4 (W i) j.succ p := by
      simp only [mulVec,dotProduct]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
        rw [d4_comm hu j.succ k.succ p]
    rw [hprincipal]
    have hb := adm_wave_normal_equation hh hV hNc hN hu p
    change admNormalD V b p = _ at hb
    change d4 b 0 p + (-(∑ k, V p k * d4 b k.succ p) -
      N p * (∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j * d4 (W i) j.succ p)) = _
    rw [show admNormalD V b p = d4 b 0 p - ∑ k, V p k * d4 b k.succ p from rfl] at hb
    change d4 b 0 p + (-(∑ k, V p k * d4 b k.succ p) -
      N p * (∑ i : Axis, ∑ j : Axis, (h p)⁻¹ i j * d4 (W i) j.succ p)) =
      -(N p * box g u p) - N p * waveConnectionTerm g u p -
      (admNormalD V N p * b p + ∑ k, admNormalD V (fun q => V q k) p * W k p) / N p
    linarith only [hb]
  · apply Prod.ext
    · funext i
      simp only [Prod.snd_add,Prod.snd_sum,Prod.fst_add,Prod.fst_sum,Finset.sum_apply,
        Pi.add_apply,admScalarWaveState,admWaveStateD,admWaveSymbol,he,
        Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib]
      have haxis : (∑ k : Axis, (N p * d4 b k.succ p) * axis k i) = N p * d4 b i.succ p := by
        simp [axis,mul_ite]
      rw [haxis]
      have hw := adm_wave_gradient_equation hV hNc hN hu p i
      unfold admNormalD at hw
      change d4 (W i) 0 p + (-(∑ k, V p k * d4 (W i) k.succ p) -
        N p * d4 b i.succ p) = _
      linarith only [hw]
    · simp only [Prod.snd_add,Prod.snd_sum,admScalarWaveState,admWaveStateD,
        admWaveSymbol,he,neg_mul,Finset.sum_neg_distrib]
      change d4 u 0 p + -(∑ k, V p k * d4 u k.succ p) = N p * b p
      change _ = N p * (admNormalD V u p / N p)
      rw [← mul_div_assoc, mul_comm (N p), mul_div_cancel_right₀ _ (hN p).ne']
      rfl

end QG.Scalar.Fields
