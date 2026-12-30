import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactEnvelope

/-! Cartesian form of the compact odd tensor on the annulus and its
rescaled differential expression. The grade records the power of the
carrier used to divide the output, including lower-order terms. -/

noncomputable section
open Filter Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

def grazingRadius (χ : ContDiffBump (0 : Space3)) (x : Space3) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + χ x)

private theorem grazingRadius_pos (χ : ContDiffBump (0 : Space3)) (x : Space3) :
    0 < grazingRadius χ x := by
  apply Real.sqrt_pos.mpr
  by_cases hx : x = 0
  · subst x
    have h : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le)
    simp [h]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) χ.nonneg

private theorem grazingRadius_smooth (χ : ContDiffBump (0 : Space3)) :
    ContDiff ℝ ∞ (grazingRadius χ) := by
  apply ((contDiff_norm_sq ℝ).add χ.contDiff).sqrt
  intro x hx
  have h := grazingRadius_pos χ x
  simp only [grazingRadius, hx, Real.sqrt_zero, lt_self_iff_false] at h

theorem grazingRadius_eq_norm (χ : ContDiffBump (0 : Space3)) {x : Space3}
    (hx : χ.rOut ≤ ‖x‖) : grazingRadius χ x = ‖x‖ := by
  rw [grazingRadius, χ.zero_of_le_dist (by simpa using hx), add_zero, Real.sqrt_sq (norm_nonneg _)]

theorem grazingRadius_eventuallyEq_norm (χ : ContDiffBump (0 : Space3)) {x : Space3}
    (hx : χ.rOut < ‖x‖) : grazingRadius χ =ᶠ[𝓝 x] fun y => ‖y‖ := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  exact grazingRadius_eq_norm χ (le_of_lt hy)

private def unitRadial (χ : ContDiffBump (0 : Space3)) (x : Space3) (i : Axis) : ℝ :=
  x i / grazingRadius χ x

private theorem unitRadial_smooth (χ : ContDiffBump (0 : Space3)) (i : Axis) :
    ContDiff ℝ ∞ (fun x => unitRadial χ x i) :=
  (EuclideanSpace.proj i).contDiff.div (grazingRadius_smooth χ) (fun x => (grazingRadius_pos χ x).ne')

private def angularProjection (χ : ContDiffBump (0 : Space3)) (i j : Axis) (x : Space3) : ℝ :=
  (if i = j then 1 else 0) - unitRadial χ x i * unitRadial χ x j

private theorem angularProjection_smooth (χ : ContDiffBump (0 : Space3)) (i j : Axis) :
    ContDiff ℝ ∞ (angularProjection χ i j) :=
  contDiff_const.sub ((unitRadial_smooth χ i).mul (unitRadial_smooth χ j))

private theorem coordinate_smooth (i : Axis) : ContDiff ℝ ∞ (fun x : Space3 => x i) := by
  change ContDiff ℝ ∞ ⇑(EuclideanSpace.proj (𝕜 := ℝ) i)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private theorem crossMatrix_smooth (i j : Axis) :
    ContDiff ℝ ∞ (fun x : Space3 => Null.crossMatrix x i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Null.crossMatrix] <;>
    first | exact contDiff_const | exact coordinate_smooth _ | exact (coordinate_smooth _).neg

private inductive TensorExpression : ℕ → Type
  | input : TensorExpression 0
  | add {n : ℕ} : TensorExpression n → TensorExpression n → TensorExpression n
  | coefficient {n : ℕ} (a : Space3 → ℝ) (ha : ContDiff ℝ ∞ a) :
      TensorExpression n → TensorExpression n
  | differentiate {n : ℕ} (i : Axis) : TensorExpression n → TensorExpression (n + 1)
  | lift {n : ℕ} : TensorExpression n → TensorExpression (n + 1)

private def TensorExpression.eval {X : Type}
    (position : X → Space3) (lower : X → ℝ)
    (differentiate : Axis → (X → ℂ) → X → ℂ) (u : X → ℂ) :
    {n : ℕ} → TensorExpression n → X → ℂ
  | _, .input => u
  | _, .add f g => fun x => f.eval position lower differentiate u x + g.eval position lower differentiate u x
  | _, .coefficient a _ f => fun x => (a (position x) : ℂ) * f.eval position lower differentiate u x
  | _, .differentiate i f => differentiate i (f.eval position lower differentiate u)
  | _, .lift f => fun x => (lower x : ℂ) * f.eval position lower differentiate u x

private def axisSum {n : ℕ} (F : Axis → TensorExpression n) : TensorExpression n :=
  .add (.add (F 0) (F 1)) (F 2)

private def angularCurl {n : ℕ} (i : Axis) (u : TensorExpression n) : TensorExpression (n + 1) :=
  axisSum (fun j => .coefficient (fun x => Null.crossMatrix x i j)
    (crossMatrix_smooth i j) (.differentiate j u))

private def shiftedAngularLaplacian (u : TensorExpression 0) : TensorExpression 2 :=
  .add (.coefficient (fun _ => -1) contDiff_const
    (axisSum fun i => angularCurl i (angularCurl i u)))
    (.coefficient (fun _ => -2) contDiff_const (.lift (.lift u)))

private def radialFlux (χ : ContDiffBump (0 : Space3)) (u : TensorExpression 0) :
    TensorExpression 1 :=
  .add (.coefficient (fun x => 2 * grazingRadius χ x) (contDiff_const.mul (grazingRadius_smooth χ))
    (.lift u))
    (axisSum fun j => .coefficient (fun x => grazingRadius χ x * x j)
      ((grazingRadius_smooth χ).mul (coordinate_smooth j)) (.differentiate j u))

private def compactTensorExpression (χ : ContDiffBump (0 : Space3)) (i j : Axis) :
    TensorExpression 3 :=
  .coefficient (fun x => (grazingRadius χ x)⁻¹)
    ((grazingRadius_smooth χ).inv (fun x => (grazingRadius_pos χ x).ne'))
    (.add
      (.add
        (.coefficient (fun x => unitRadial χ x i) (unitRadial_smooth χ i)
          (angularCurl j (shiftedAngularLaplacian .input)))
        (.coefficient (fun x => unitRadial χ x j) (unitRadial_smooth χ j)
          (angularCurl i (shiftedAngularLaplacian .input))))
      (axisSum fun a => axisSum fun b =>
        .coefficient (fun x => angularProjection χ i a x * angularProjection χ j b x)
          ((angularProjection_smooth χ i a).mul (angularProjection_smooth χ j b))
          (.add
            (.differentiate a (angularCurl b (radialFlux χ .input)))
            (.differentiate b (angularCurl a (radialFlux χ .input))))))

private def TensorExpression.physical {n : ℕ} (e : TensorExpression n) (u : Space3 → ℂ) :
    Space3 → ℂ :=
  e.eval id (fun _ => 1) (fun a F x => fderiv ℝ F x (axis a)) u

/-- Cartesian mixed and tangential components from Volume III `sp:III:compact-tt`. The
radius agrees with the Euclidean radius on the annulus. The curl convention is given by
`crossMatrix`. -/
def grazingCartesianTensor (χ : ContDiffBump (0 : Space3))
    (i j : Axis) (u : Space3 → ℂ) : Space3 → ℂ :=
  (compactTensorExpression χ i j).physical u

private theorem TensorExpression.eval_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {position : X → Space3} (hp : ContDiff ℝ ∞ position) {lower : X → ℝ} (hl : ContDiff ℝ ∞ lower)
    {D : Axis → (X → ℂ) → X → ℂ} (hD : ∀ a {f}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (D a f))
    {u : X → ℂ} (hu : ContDiff ℝ ∞ u) {n : ℕ} (e : TensorExpression n) :
    ContDiff ℝ ∞ (e.eval position lower D u) := by
  induction e with
  | input => exact hu
  | add _ _ hf hg => exact hf.add hg
  | coefficient a ha e he => exact (Complex.ofRealCLM.contDiff.comp (ha.comp hp)).mul he
  | differentiate a e he => exact hD a he
  | lift e he => exact (Complex.ofRealCLM.contDiff.comp hl).mul he

private theorem TensorExpression.eval_zero_off {X : Type} {position : X → Space3}
    {lower : X → ℝ} {D : Axis → (X → ℂ) → X → ℂ} {H : Set X}
    (hD : ∀ a {f : X → ℂ}, (∀ x ∉ H, f x = 0) → ∀ x ∉ H, D a f x = 0)
    {u : X → ℂ} (hu : ∀ x ∉ H, u x = 0) {n : ℕ} (e : TensorExpression n) :
    ∀ x ∉ H, e.eval position lower D u x = 0 := by
  induction e with
  | input => exact hu
  | add f g hf hg =>
    intro x hx
    simp only [eval, hf x hx, hg x hx, add_zero]
  | coefficient a ha e he =>
    intro x hx
    simp only [eval, he x hx, mul_zero]
  | differentiate a e he => exact hD a he
  | lift e he =>
    intro x hx
    simp only [eval, he x hx, mul_zero]

private theorem TensorExpression.physical_smooth {n : ℕ} (e : TensorExpression n)
    {u : Space3 → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (e.physical u) :=
  e.eval_smooth contDiff_id contDiff_const
    (fun a {_} h => (h.fderiv_right (by simp)).clm_apply contDiff_const) hu

theorem grazingCartesianTensor_smooth (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    {u : Space3 → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (grazingCartesianTensor χ i j u) :=
  (compactTensorExpression χ i j).physical_smooth hu

theorem grazingCartesianTensor_zero_off (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    {u : Space3 → ℂ} {H : Set Space3} (hH : IsClosed H)
    (hu : ∀ x ∉ H, u x = 0) : ∀ x ∉ H, grazingCartesianTensor χ i j u x = 0 := by
  apply (compactTensorExpression χ i j).eval_zero_off _ hu
  intro a f hf x hx
  have he : f =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
    Filter.mem_of_superset (hH.isOpen_compl.mem_nhds hx) fun y hy => hf y hy
  change fderiv ℝ f x (axis a) = 0
  simp [he.fderiv_eq]

abbrev GrazingEnvelopeParameters := Space3 × ℝ × Space3 × ℝ × ℝ

private abbrev EnvelopeDomain := GrazingEnvelopeParameters × Space3

private def physicalCoordinate (p : EnvelopeDomain) : Space3 := p.1.1 + p.1.2.1 • p.2

private theorem physicalCoordinate_smooth : ContDiff ℝ ∞ physicalCoordinate := by
  unfold physicalCoordinate
  fun_prop

private def phaseDerivative (i : Axis) (F : EnvelopeDomain → ℂ) (p : EnvelopeDomain) : ℂ :=
  (p.1.2.2.2.1 : ℂ) * fderiv ℝ F p (0, axis i) +
    (Complex.I * (p.1.2.2.1 i : ℂ)) * F p

private theorem phaseDerivative_smooth (i : Axis) {F : EnvelopeDomain → ℂ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (phaseDerivative i F) := by
  unfold phaseDerivative
  have hτ : ContDiff ℝ ∞ (fun p : EnvelopeDomain => p.1.2.2.2.1) := by fun_prop
  have hv : ContDiff ℝ ∞ (fun p : EnvelopeDomain => p.1.2.2.1) := by fun_prop
  have hV : ContDiff ℝ ∞ (fun p : EnvelopeDomain => p.1.2.2.1 i) :=
    (coordinate_smooth i).comp hv
  exact ((Complex.ofRealCLM.contDiff.comp hτ).mul
      ((hF.fderiv_right (by simp)).clm_apply contDiff_const)).add
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hV)).mul hF)

/-- Demodulated third-order component after division by the carrier
cubed. The input is a fixed spatial bump, measured in cube units. -/
def grazingTensorEnvelopeValue (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : 𝓢(Space3, ℂ)) : EnvelopeDomain → ℂ :=
  (compactTensorExpression χ i j).eval physicalCoordinate (fun p => p.1.2.2.2.2)
    phaseDerivative (fun p => b p.2)

theorem grazingTensorEnvelopeValue_smooth (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : 𝓢(Space3, ℂ)) : ContDiff ℝ ∞ (grazingTensorEnvelopeValue χ i j b) := by
  exact (compactTensorExpression χ i j).eval_smooth physicalCoordinate_smooth (by fun_prop)
    (fun a {_} h => phaseDerivative_smooth a h) ((b.smooth ⊤).comp contDiff_snd)

theorem grazingTensorEnvelopeValue_zero_off (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : 𝓢(Space3, ℂ)) {H : Set Space3} (hH : IsClosed H)
    (hb : ∀ x ∉ H, b x = 0) (p : GrazingEnvelopeParameters) (x : Space3) (hx : x ∉ H) :
    grazingTensorEnvelopeValue χ i j b (p, x) = 0 := by
  let C : Set EnvelopeDomain := Prod.snd ⁻¹' H
  have hC : IsClosed C := hH.preimage continuous_snd
  have hD (a : Axis) {F : EnvelopeDomain → ℂ} (hF : ∀ q ∉ C, F q = 0) :
      ∀ q ∉ C, phaseDerivative a F q = 0 := by
    intro q hq
    have he : F =ᶠ[𝓝 q] (fun _ => (0 : ℂ)) :=
      Filter.mem_of_superset (hC.isOpen_compl.mem_nhds hq) fun r hr => hF r hr
    simp [phaseDerivative, hF q hq, he.fderiv_eq]
  exact (compactTensorExpression χ i j).eval_zero_off hD (fun q hq => hb q.2 hq) (p, x) hx

def grazingEnvelopeParameters (z ξ : Space3) (d K : ℝ) : GrazingEnvelopeParameters :=
  (z, d, K⁻¹ • ξ, (K * d)⁻¹, K⁻¹)

private theorem chart_partial {F : Space3 → ℂ} (hF : Differentiable ℝ F)
    (z x : Space3) (d : ℝ) (i : Axis) :
    fderiv ℝ (fun y => F (z + d • y)) x (axis i) =
      (d : ℂ) * fderiv ℝ F (z + d • x) (axis i) := by
  let L : Space3 →L[ℝ] Space3 := d • ContinuousLinearMap.id ℝ Space3
  have hd := (hF (z + d • x)).hasFDerivAt.comp x (L.hasFDerivAt.const_add z)
  change HasFDerivAt (fun y => F (z + d • y)) ((fderiv ℝ F (z + d • x)).comp L) x at hd
  rw [hd.fderiv]
  change fderiv ℝ F (z + d • x) (d • axis i) = _
  rw [map_smul, Complex.real_smul]

private theorem spatial_partial {F : EnvelopeDomain → ℂ} (hF : Differentiable ℝ F)
    (p : GrazingEnvelopeParameters) (x : Space3) (i : Axis) :
    fderiv ℝ (fun y => F (p, y)) x (axis i) = fderiv ℝ F (p, x) (0, axis i) := by
  let L := ContinuousLinearMap.inr ℝ GrazingEnvelopeParameters Space3
  have hMap : HasFDerivAt (fun y => (p, y)) L x := by
    simpa [L] using (L.hasFDerivAt (x := x)).const_add (p, 0)
  have hd := (hF (p, x)).hasFDerivAt.comp x hMap
  change HasFDerivAt (fun y => F (p, y)) ((fderiv ℝ F (p, x)).comp L) x at hd
  rw [hd.fderiv]
  rfl

private theorem carrierPhase_smooth (z ξ : Space3) (d : ℝ) :
    ContDiff ℝ ∞ (fun y : Space3 => grazingCarrierPhase ξ (z + d • y)) := by
  change ContDiff ℝ ∞ (fun y : Space3 => Complex.exp (Complex.I * (⟪ξ, z + d • y⟫_ℝ : ℂ)))
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((innerSL ℝ ξ).contDiff.comp (contDiff_const.add (contDiff_id.const_smul d))))).cexp

private theorem carrierPhase_partial (z ξ x : Space3) (d : ℝ) (i : Axis) :
    fderiv ℝ (fun y => grazingCarrierPhase ξ (z + d • y)) x (axis i) =
      grazingCarrierPhase ξ (z + d • x) * (Complex.I * (d : ℂ) * (ξ i : ℂ)) := by
  let L : Space3 →L[ℝ] Space3 := d • ContinuousLinearMap.id ℝ Space3
  have hInner := (innerSL ℝ ξ).hasFDerivAt.comp x (L.hasFDerivAt.const_add z)
  have hPhase := ((Complex.ofRealCLM.hasFDerivAt.comp x hInner).const_mul Complex.I).cexp
  change HasFDerivAt (fun y => grazingCarrierPhase ξ (z + d • y)) _ x at hPhase
  rw [hPhase.fderiv]
  simp [grazingCarrierPhase, L, axis, EuclideanSpace.inner_single_right,
    smul_eq_mul, mul_assoc, mul_comm]

private theorem TensorExpression.eval_chart {n : ℕ} (e : TensorExpression n)
    (b : 𝓢(Space3, ℂ)) {u : Space3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (z ξ : Space3) {d K : ℝ} (hd : 0 < d) (hK : 0 < K)
    (profile : ∀ x, u (z + d • x) = grazingCarrierPhase ξ (z + d • x) * b x) :
    ∀ x, e.eval id (fun _ => 1) (fun a F y => fderiv ℝ F y (axis a)) u (z + d • x) =
      (K : ℂ) ^ n * (grazingCarrierPhase ξ (z + d • x) *
        e.eval physicalCoordinate (fun p => p.1.2.2.2.2) phaseDerivative
          (fun p => b p.2) (grazingEnvelopeParameters z ξ d K, x)) := by
  let p := grazingEnvelopeParameters z ξ d K
  induction e with
  | input => simpa [eval] using profile
  | add f g hf hg =>
    intro x
    simp only [eval, hf x, hg x]
    ring
  | coefficient a ha f hf =>
    intro x
    simp only [eval, id, hf x]
    change _ =
      (K : ℂ) ^ _ * (grazingCarrierPhase ξ (z + d • x) * ((a (z + d • x) : ℂ) * _))
    ring
  | lift f hf =>
    intro x
    simp only [eval, Complex.ofReal_one, one_mul, hf x, grazingEnvelopeParameters, pow_succ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hK.ne']
  | @differentiate n a f hf =>
    intro x
    let F := f.eval id (fun _ => 1) (fun i G y => fderiv ℝ G y (axis i)) u
    let G := f.eval physicalCoordinate (fun p => p.1.2.2.2.2) phaseDerivative (fun q => b q.2)
    have hF : ContDiff ℝ ∞ F :=
      f.eval_smooth contDiff_id contDiff_const
        (fun a {_} h => (h.fderiv_right (by simp)).clm_apply contDiff_const) hu
    have hG : ContDiff ℝ ∞ G :=
      f.eval_smooth physicalCoordinate_smooth (by fun_prop)
        (fun a {_} h => phaseDerivative_smooth a h) ((b.smooth ⊤).comp contDiff_snd)
    have hGslice : ContDiff ℝ ∞ (fun y => G (p, y)) :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    have hphase := carrierPhase_smooth z ξ d
    have h := chart_partial (hF.differentiable (by simp)) z x d a
    have he : (fun y => F (z + d • y)) =
        (K : ℂ) ^ n • (fun y => grazingCarrierPhase ξ (z + d • y) * G (p, y)) := funext hf
    rw [he, fderiv_const_smul ((hphase.mul hGslice).differentiable (by simp) x)] at h
    change fderiv ℝ F (z + d • x) (axis a) =
      (K : ℂ) ^ (n + 1) * (grazingCarrierPhase ξ (z + d • x) * phaseDerivative a G (p, x))
    have hprod := fderiv_mul (hphase.differentiable (by simp) x) (hGslice.differentiable (by simp) x)
    change fderiv ℝ (fun y => grazingCarrierPhase ξ (z + d • y) * G (p, y)) x = _ at hprod
    change ((K : ℂ) ^ n) * fderiv ℝ
        (fun y => grazingCarrierPhase ξ (z + d • y) * G (p, y)) x (axis a) =
      (d : ℂ) * fderiv ℝ F (z + d • x) (axis a) at h
    rw [hprod] at h
    simp only [add_apply, smul_apply, smul_eq_mul] at h
    rw [carrierPhase_partial, spatial_partial (hG.differentiable (by simp))] at h
    apply (mul_right_inj' (Complex.ofReal_ne_zero.mpr hd.ne')).mp
    rw [← h, phaseDerivative, pow_succ]
    change _ =
      (d : ℂ) * ((K : ℂ) ^ n * (K : ℂ) * (grazingCarrierPhase ξ (z + d • x) *
        (((K * d)⁻¹ : ℝ) * fderiv ℝ G (p, x) (0, axis a) +
          (Complex.I * ((K⁻¹ • ξ) a : ℂ)) * G (p, x))))
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hK.ne', Complex.ofReal_ne_zero.mpr hd.ne']

/-- The Cartesian compact tensor acting on a positive-frequency
modulation, with the coefficient derivatives taken before the
rescaling. The negative-frequency copy uses `-ξ` in the same identity. -/
theorem grazingCartesianTensor_modulated (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    (b : 𝓢(Space3, ℂ)) {u : Space3 → ℂ} (hu : ContDiff ℝ ∞ u)
    (z ξ : Space3) {d K : ℝ} (hd : 0 < d) (hK : 0 < K)
    (profile : ∀ x, u (z + d • x) = grazingCarrierPhase ξ (z + d • x) * b x) (x : Space3) :
    grazingCartesianTensor χ i j u (z + d • x) =
      (K : ℂ) ^ 3 * (grazingCarrierPhase ξ (z + d • x) *
        grazingTensorEnvelopeValue χ i j b (grazingEnvelopeParameters z ξ d K, x)) :=
  (compactTensorExpression χ i j).eval_chart b hu z ξ hd hK profile x

private theorem TensorExpression.physical_linear {n : ℕ} (e : TensorExpression n)
    {u v : Space3 → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (c d : ℂ) :
    e.physical (fun y => c * u y + d * v y) = fun y => c * e.physical u y + d * e.physical v y := by
  induction e with
  | input => rfl
  | add f g hf hg =>
    funext y
    change f.physical _ y + g.physical _ y = _
    rw [hf, hg]
    change _ = c * (f.physical u y + g.physical u y) + d * (f.physical v y + g.physical v y)
    ring
  | coefficient a ha f hf =>
    funext y
    change (a y : ℂ) * f.physical _ y = c * ((a y : ℂ) * f.physical u y) +
      d * ((a y : ℂ) * f.physical v y)
    rw [hf]
    ring
  | lift f hf =>
    funext y
    simpa only [physical, eval, Complex.ofReal_one, one_mul] using congrFun hf y
  | differentiate i f hf =>
    funext y
    change fderiv ℝ (f.physical (fun y => c * u y + d * v y)) y (axis i) =
      c * fderiv ℝ (f.physical u) y (axis i) + d * fderiv ℝ (f.physical v) y (axis i)
    rw [hf]
    change fderiv ℝ (c • f.physical u + d • f.physical v) y (axis i) = _
    have hdu := (f.physical_smooth hu).differentiable (by simp) y
    have hdv := (f.physical_smooth hv).differentiable (by simp) y
    rw [fderiv_add (hdu.const_smul c) (hdv.const_smul d),
      fderiv_const_smul hdu, fderiv_const_smul hdv]
    rfl

theorem grazingCartesianTensor_linear (χ : ContDiffBump (0 : Space3)) (i j : Axis)
    {u v : Space3 → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (c d : ℂ) :
    grazingCartesianTensor χ i j (fun y => c * u y + d * v y) =
      fun y => c * grazingCartesianTensor χ i j u y + d * grazingCartesianTensor χ i j v y :=
  (compactTensorExpression χ i j).physical_linear hu hv c d


end QG.Scalar.Laboratory.NativePilotAdmission
