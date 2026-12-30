import QG.Scalar.Measurements.NullFaces.Flux.FaceLocalizedWardGreen
import QG.Scalar.Fields.Peierls.WaitPeierlsLateSlice
import QG.Scalar.Fields.Peierls.WaitIntegralSmooth

/-! The stationary polar Green current and the signed Legendre endpoint. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped Topology ContDiff Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null QG.Scalar.Fields
open QG.Boson
open QG.Geometry.Hamiltonian (Direction pairing)
open private waitIntegral_derivative from QG.Scalar.Fields.Peierls.WaitIntegralSmooth

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

section Polar

variable {ι : Type*} [Fintype ι]

private abbrev Column (ι : Type*) := ι → ℝ
private abbrev Coefficient (ι : Type*) := Matrix ι ι ℝ

private def skewDot (q dq s ds : Column ι) : ℝ := q ⬝ᵥ ds - dq ⬝ᵥ s

/-- The canonical momentum in the conformal stationary polar equation. -/
def facePolarMomentum (A : Coefficient ι) (Y Yt : Column ι) : Column ι :=
  Yt - A *ᵥ Y

/-- The time and radial entries of the conserved polar current. The
argument order is the one in the equatorial canonical skew pairing. -/
def facePolarCurrent (A : Coefficient ι) (T Tt Tx Y Yt Yx : Column ι) : ℝ × ℝ :=
  (skewDot T Tt Y Yt - 2 * (T ⬝ᵥ (A *ᵥ Y)),
    -skewDot T Tx Y Yx + 2 * (T ⬝ᵥ (A *ᵥ Y)))

private theorem dot_mulVec_skew (A : Coefficient ι) (hA : Aᵀ = -A)
    (T Y : Column ι) : (A *ᵥ T) ⬝ᵥ Y = -(T ⬝ᵥ (A *ᵥ Y)) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hA, neg_mulVec,
    neg_dotProduct, dotProduct_comm]

/-- The time entry is the skew pairing of the literal polar momenta. -/
theorem facePolarCurrent_time (A : Coefficient ι) (hA : Aᵀ = -A)
    (T Tt Tx Y Yt Yx : Column ι) :
    (facePolarCurrent A T Tt Tx Y Yt Yx).1 =
      T ⬝ᵥ facePolarMomentum A Y Yt - facePolarMomentum A T Tt ⬝ᵥ Y := by
  simp only [facePolarCurrent, skewDot, facePolarMomentum, dotProduct_sub, sub_dotProduct,
    dot_mulVec_skew A hA]
  ring

/-- The connection cancels on the future shrinking cap. The cap radial
derivative is the spatial partial minus the time partial. -/
theorem facePolarCurrent_futureCap (A : Coefficient ι)
    (T Tt Tx Y Yt Yx : Column ι) :
    (facePolarCurrent A T Tt Tx Y Yt Yx).1 +
      (facePolarCurrent A T Tt Tx Y Yt Yx).2 = -skewDot T (Tx - Tt) Y (Yx - Yt) := by
  simp only [facePolarCurrent, skewDot, dotProduct_sub, sub_dotProduct]
  ring

/-- The literal conformal polar wave operator of Volume IV. -/
def facePolarWaveAt (A V : Coefficient ι)
    (T Tt Tx Ttt Txx : Column ι) : Column ι :=
  Ttt - Txx + (2 : ℝ) • (A *ᵥ (Tx - Tt)) + V *ᵥ T

private theorem facePolarPotential_skew (V Ax At : Coefficient ι)
    (hV : V - Vᵀ = (2 : ℝ) • (Ax - At)) (T Y : Column ι) :
    T ⬝ᵥ (V *ᵥ Y) - (V *ᵥ T) ⬝ᵥ Y = 2 * (T ⬝ᵥ ((Ax - At) *ᵥ Y)) := by
  have hTrans : (V *ᵥ T) ⬝ᵥ Y = T ⬝ᵥ (Vᵀ *ᵥ Y) :=
    (dotProduct_comm _ _).trans (dotProduct_transpose_mulVec V T Y).symm
  rw [hTrans, ← dotProduct_sub, ← sub_mulVec, hV, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Algebra of the divergence. The skew part of the literal potential
is fixed by the same connection that appears in the time momentum. -/
theorem facePolarCurrent_divergence_algebra (A V At Ax : Coefficient ι)
    (hA : Aᵀ = -A) (hV : V - Vᵀ = (2 : ℝ) • (Ax - At))
    (T Tt Tx Ttt Txx Y Yt Yx Ytt Yxx : Column ι) :
    skewDot T Ttt Y Ytt - skewDot T Txx Y Yxx +
      2 * ((Tx - Tt) ⬝ᵥ (A *ᵥ Y) + T ⬝ᵥ ((Ax - At) *ᵥ Y) +
        T ⬝ᵥ (A *ᵥ (Yx - Yt))) =
      T ⬝ᵥ facePolarWaveAt A V Y Yt Yx Ytt Yxx -
        facePolarWaveAt A V T Tt Tx Ttt Txx ⬝ᵥ Y := by
  have h := facePolarPotential_skew V Ax At hV T Y
  simp only [facePolarWaveAt, skewDot, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct,
    dotProduct_smul, smul_dotProduct, dot_mulVec_skew A hA, smul_eq_mul]
  linarith only [h]

private theorem hasDerivAt_dot {U V : ℝ → Column ι} {U' V' : Column ι} {s : ℝ}
    (hU : ∀ i, HasDerivAt (fun t => U t i) (U' i) s)
    (hV : ∀ i, HasDerivAt (fun t => V t i) (V' i) s) :
    HasDerivAt (fun t => U t ⬝ᵥ V t) (U' ⬝ᵥ V s + U s ⬝ᵥ V') s := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hU i).fun_mul (hV i)

omit [Fintype ι] in
private theorem hasDerivAt_mulVec {η : Type*} [Fintype η]
    {A : ℝ → Matrix ι η ℝ} {A' : Matrix ι η ℝ}
    {Y : ℝ → Column η} {Y' : Column η} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) s)
    (hY : ∀ i, HasDerivAt (fun t => Y t i) (Y' i) s) (i : ι) :
    HasDerivAt (fun t => (A t *ᵥ Y t) i) ((A' *ᵥ Y s + A s *ᵥ Y') i) s :=
  hasDerivAt_dot (hA i) hY

/-- The time derivative of the time current, for a fixed radial point. -/
theorem facePolarCurrent_hasDerivAt_time
    {A : ℝ → Coefficient ι} {At : Coefficient ι}
    {T Tt Tx Y Yt Yx : ℝ → Column ι} {Ttt Ytt : Column ι} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (At i j) s)
    (hT : ∀ i, HasDerivAt (fun t => T t i) (Tt s i) s)
    (hTt : ∀ i, HasDerivAt (fun t => Tt t i) (Ttt i) s)
    (hY : ∀ i, HasDerivAt (fun t => Y t i) (Yt s i) s)
    (hYt : ∀ i, HasDerivAt (fun t => Yt t i) (Ytt i) s) :
    HasDerivAt (fun t => (facePolarCurrent (A t) (T t) (Tt t) (Tx t) (Y t) (Yt t) (Yx t)).1)
      (skewDot (T s) Ttt (Y s) Ytt -
        2 * (Tt s ⬝ᵥ (A s *ᵥ Y s) + T s ⬝ᵥ (At *ᵥ Y s) +
          T s ⬝ᵥ (A s *ᵥ Yt s))) s := by
  have h := ((hasDerivAt_dot hT hYt).sub (hasDerivAt_dot hTt hY)).sub
    ((hasDerivAt_dot hT (hasDerivAt_mulVec hA hY)).const_mul 2)
  convert h using 1
  · rfl
  · simp only [skewDot, dotProduct_add]
    ring

/-- The radial derivative of the radial current, for a fixed time. -/
theorem facePolarCurrent_hasDerivAt_radius
    {A : ℝ → Coefficient ι} {Ax : Coefficient ι}
    {T Tt Tx Y Yt Yx : ℝ → Column ι} {Txx Yxx : Column ι} {s : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (Ax i j) s)
    (hT : ∀ i, HasDerivAt (fun t => T t i) (Tx s i) s)
    (hTx : ∀ i, HasDerivAt (fun t => Tx t i) (Txx i) s)
    (hY : ∀ i, HasDerivAt (fun t => Y t i) (Yx s i) s)
    (hYx : ∀ i, HasDerivAt (fun t => Yx t i) (Yxx i) s) :
    HasDerivAt (fun t => (facePolarCurrent (A t) (T t) (Tt t) (Tx t) (Y t) (Yt t) (Yx t)).2)
      (-skewDot (T s) Txx (Y s) Yxx +
        2 * (Tx s ⬝ᵥ (A s *ᵥ Y s) + T s ⬝ᵥ (Ax *ᵥ Y s) +
          T s ⬝ᵥ (A s *ᵥ Yx s))) s := by
  have h := ((hasDerivAt_dot hT hYx).sub (hasDerivAt_dot hTx hY)).neg.add
    ((hasDerivAt_dot hT (hasDerivAt_mulVec hA hY)).const_mul 2)
  convert h using 1
  · rfl
  · simp only [skewDot, dotProduct_add]
    ring

/-- A pointwise conservation law for the same two homogeneous fields.
The derivative premises are the conclusions of the two current product rules. -/
theorem facePolarCurrent_conserved_at
    {Jt Jx : ℝ × ℝ → ℝ} {a : ℝ × ℝ}
    (A V At Ax : Coefficient ι) (T Tt Tx Ttt Txx Y Yt Yx Ytt Yxx : Column ι)
    (hA : Aᵀ = -A) (hV : V - Vᵀ = (2 : ℝ) • (Ax - At))
    (hT : facePolarWaveAt A V T Tt Tx Ttt Txx = 0)
    (hY : facePolarWaveAt A V Y Yt Yx Ytt Yxx = 0)
    (ht : DifferentiableAt ℝ Jt a) (hx : DifferentiableAt ℝ Jx a)
    (hDt : HasDerivAt (fun s => Jt (s,a.2))
      (skewDot T Ttt Y Ytt - 2 * (Tt ⬝ᵥ (A *ᵥ Y) + T ⬝ᵥ (At *ᵥ Y) + T ⬝ᵥ (A *ᵥ Yt))) a.1)
    (hDx : HasDerivAt (fun s => Jx (a.1,s))
      (-skewDot T Txx Y Yxx + 2 * (Tx ⬝ᵥ (A *ᵥ Y) + T ⬝ᵥ (Ax *ᵥ Y) + T ⬝ᵥ (A *ᵥ Yx))) a.2) :
    fderiv ℝ Jt a (1,0) + fderiv ℝ Jx a (0,1) = 0 := by
  have htime := (ht.hasFDerivAt.comp_hasDerivAt a.1
    ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))).unique hDt
  have hradial := (hx.hasFDerivAt.comp_hasDerivAt a.2
    ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))).unique hDx
  rw [htime, hradial]
  have h := facePolarCurrent_divergence_algebra A V At Ax hA hV T Tt Tx Ttt Txx Y Yt Yx Ytt Yxx
  rw [hT, hY] at h
  simp only [dotProduct_zero, zero_dotProduct, sub_zero, sub_mulVec, mulVec_sub, sub_dotProduct,
    dotProduct_sub] at h
  linarith only [h]

end Polar


section Conformal

variable {ι : Type*} [Fintype ι]

/-- Chain rule for the actual null coordinate slopes of the stationary
chart. Here `Q` sends `(s₋,s₊)` to the original `(u,r)`. -/
theorem facePolar_nullDerivatives {Q : ℝ × ℝ → ℝ × ℝ} {Y : ℝ × ℝ → Column ι}
    {a : ℝ × ℝ} {dQ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ}
    {dY : (ℝ × ℝ) →L[ℝ] Column ι} {ρ D E k : ℝ}
    (hQ : HasFDerivAt Q dQ a) (hY : HasFDerivAt Y dY (Q a))
    (hMinus : dQ (1,0) = (ρ, -ρ * D / 2))
    (hPlus : dQ (0,1) = (0, E / (2 * k * ρ))) :
    HasDerivAt (fun s => Y (Q (s,a.2)))
      (ρ • (dY (1,0) - (D / 2) • dY (0,1))) a.1 ∧
    HasDerivAt (fun s => Y (Q (a.1,s)))
      ((E / (2 * k * ρ)) • dY (0,1)) a.2 := by
  have hminus := (hY.comp a hQ).comp_hasDerivAt a.1
    ((hasDerivAt_id' a.1).prodMk (hasDerivAt_const a.1 a.2))
  have hplus := (hY.comp a hQ).comp_hasDerivAt a.2
    ((hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id' a.2))
  constructor
  · convert hminus using 1
    · rfl
    · rw [ContinuousLinearMap.comp_apply, hMinus]
      have he : ((ρ, -ρ * D / 2) : ℝ × ℝ) = ρ • ((1,0) - (D / 2 : ℝ) • (0,1)) := by
        ext <;> (simp <;> ring)
      rw [he, map_smul, map_sub, map_smul]
  · convert hplus using 1
    · rfl
    · rw [ContinuousLinearMap.comp_apply, hPlus]
      have he : ((0, E / (2 * k * ρ)) : ℝ × ℝ) = (E / (2 * k * ρ)) • (0,1) := by simp
      rw [he, map_smul]

/-- On the fixed future cap the actual null arguments are `(0,2x)`.
The derivative from conformal radius to areal radius is `e^{2s}/(kρ)`. -/
theorem facePolar_capRadialJacobian {Q : ℝ × ℝ → ℝ × ℝ} {x ρ E k : ℝ}
    {dQ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} (hQ : HasFDerivAt Q dQ (0,2*x))
    (hPlus : dQ (0,1) = (0, E / (2 * k * ρ))) :
    HasDerivAt (fun s => (Q (0,2*s)).2) (E / (k * ρ)) x := by
  have hCurve := (hasDerivAt_const x (0 : ℝ)).prodMk ((hasDerivAt_id' x).const_mul 2)
  have hSnd := (hasFDerivAt_snd (𝕜 := ℝ) (p := Q (0,2*x))).comp (0,2*x) hQ
  have h := hSnd.comp_hasDerivAt x hCurve
  convert h using 1
  · rfl
  · have hBasis : ((0, (2:ℝ) * 1) : ℝ × ℝ) = (2:ℝ) • (0,1) := by simp
    rw [ContinuousLinearMap.comp_apply, hBasis, map_smul, hPlus]
    change E / (k * ρ) = 2 * (E / (2 * k * ρ))
    calc
      E / (k * ρ) = 2 * ((E / (k * ρ)) / 2) := (mul_div_cancel₀ _ (by norm_num)).symm
      _ = 2 * (E / (2 * k * ρ)) := by rw [div_div, show k * ρ * 2 = 2 * k * ρ by ring]

/-- At fixed `s₋`, the factor `ρ=du/ds₋` is constant. Commuting
`∂r` with `∂u` gives the displayed divergence form in the original
radial equation. This is the conformal residual with the original
connection and the original potential coefficients. -/
theorem facePolar_conformalResidual
    (A Z : Coefficient ι) (Y Yr Yru Yrr : Column ι)
    {ρ D Dr E k : ℝ} (hρ : ρ ≠ 0) (hk : k ≠ 0)
    {Yt Yx Ytt Yxx : Column ι}
    (first : Yx - Yt = (2 : ℝ) • ((E / (2 * k * ρ)) • Yr))
    (second : Ytt - Yxx =
      (4 : ℝ) • (ρ • ((E / (2 * k * ρ)) •
        (Yru - (Dr / 2) • Yr - (D / 2) • Yrr)))) :
    facePolarWaveAt (ρ • A) (-(E / k) • Z) Y Yt Yx Ytt Yxx =
      (E / k) • ((2 : ℝ) • Yru - Dr • Yr - D • Yrr + (2 : ℝ) • (A *ᵥ Yr) - Z *ᵥ Y) := by
  rw [facePolarWaveAt, first, second]
  ext i
  simp only [mulVec_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.add_apply]
  field_simp [hk, hρ]
  ring

omit [Fintype ι] in
/-- With `V = -(e^{2s}/k) Z`, the exact skew part of the original
potential becomes `V - Vᵀ = 2(∂x - ∂t) A_*`. -/
theorem facePolar_conformalSymmetry
    (Z Ar : Coefficient ι) {E k : ℝ}
    (hZ : Z - Zᵀ = (-2 : ℝ) • Ar) :
    let V := (-(E / k)) • Z
    V - Vᵀ = (2 : ℝ) • ((E / k) • Ar) := by
  dsimp only
  rw [transpose_smul, ← smul_sub, hZ, smul_smul, smul_smul]
  congr 1
  ring

end Conformal


section Legendre

open QG.Scalar.Geometry.ADM
private theorem direction_ext {A B : Direction} (hh : A.metric = B.metric)
    (hP : A.momentum = B.momentum) (hφ : A.phi = B.phi) (hπ : A.pi = B.pi) : A = B := by
  cases A
  cases B
  simp_all

private def negDirection (X : Direction) : Direction :=
  ⟨-X.metric, -X.momentum, -X.phi, -X.pi⟩

private theorem boundaryLegendreDirection_neg (c : Constants) (g : Metric4) (φ : Function4)
    (W : Source) (p : Four) :
    boundaryLegendreDirection c g φ (-W) p =
      negDirection (boundaryLegendreDirection c g φ W p) := by
  have hm (s : ℝ) : affineMetric g (-W).1 s = affineMetric g W.1 (-s) := by
    ext q i j
    simp [affineMetric, smul_neg, neg_smul]
  have hφ (s : ℝ) : affineScalar φ (-W).2 s = affineScalar φ W.2 (-s) := by
    funext q
    simp [affineScalar, mul_neg, neg_mul]
  apply direction_ext
  · ext i j
    rfl
  · ext i j
    simp only [boundaryLegendreDirection, negDirection, Matrix.of_apply, Matrix.neg_apply, hm]
    exact (deriv_comp_neg (f := fun s => boundaryGeometricMomentum c (affineMetric g W.1 s) p i j) _).trans
      (by rw [neg_zero])
  · rfl
  · simp only [boundaryLegendreDirection, negDirection, hm, hφ]
    exact (deriv_comp_neg (f := fun s => scalarPi (affineMetric g W.1 s, affineScalar φ W.2 s) p) _).trans
      (by rw [neg_zero])

private theorem pairing_neg_right (X Y : Direction) : pairing X (negDirection Y) = -pairing X Y := by
  simp only [pairing, negDirection, dot3, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- The same causal representatives may be restricted to a smaller
convex time window containing the complete original source. -/
theorem faceGreen_restrict {c : Constants} {g : Metric4} {φ : Function4} {I I' : Set ℝ}
    {J W : Source} {forward : Bool}
    (hW : Green c g φ I J W forward) (hI : I' ⊆ I) (hC : OrdConnected I')
    (hJ : Prod.fst '' locus J ⊆ I') : Green c g φ I' J W forward := by
  refine ⟨fun n => ⟨(hW.1 n).1.mono (preimage_mono hI), (hW.1 n).2.mono (preimage_mono hI)⟩, ?_⟩
  have widen {K K' : Set ℝ} {a b : Four} (H : K ⊆ K') (h : Reaches g K a b) :
      Reaches g K' a b := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hpq ih =>
      obtain ⟨f, h₀, h₁, hf, hc⟩ := hpq
      exact ih.tail ⟨f, h₀, h₁, hf, fun t ht => ⟨H (hc t ht).1, (hc t ht).2⟩⟩
  have restrict {a b : Four} (ha : a.1 ∈ I') (hb : b.1 ∈ I') (h : Reaches g I a b) :
      Reaches g I' a b := by
    have hab := reaches_time_le h
    have hc := reaches_Icc_of_endpoints h ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    have H : Icc a.1 b.1 ⊆ I' := hC.out ha hb
    exact widen H hc
  intro p hp
  obtain ⟨hSym, hEq, hSupp⟩ := hW.2 p (hI hp)
  refine ⟨hSym, hEq, fun hne => ?_⟩
  obtain ⟨q, hq, hReach⟩ := hSupp hne
  have hq' := hJ (mem_image_of_mem Prod.fst hq)
  cases forward
  · exact ⟨q, hq, restrict hp hq' hReach⟩
  · exact ⟨q, hq, restrict hq' hp hReach⟩

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} (D : Diamond e b z)

/-- Changing the endpoint of a stored singleton wait does not change
its development as a function of local time. -/
theorem faceSingleton_background (τ : ℝ) :
    QG.Canonical.waitMetric e [(z,τ)] 0 = D.g ∧
    QG.Canonical.waitScalar e [(z,τ)] 0 = D.field := ⟨rfl, rfl⟩

/-- Transfer the late-slice theorem to the original diamond whenever a single admissible
signed singleton window contains the source. On that same slice the full form has advanced
minus retarded as its second argument, without moving the background or the
representatives. -/
theorem faceWard_legendre_lateSlice {τ : ℝ} {J R A : Source}
    (hReg : QG.Canonical.Regular e [(z,τ)])
    (hI : (interior [(z,τ)] 0).Nonempty) (hSub : interior [(z,τ)] 0 ⊆ D.slab)
    (hDates : Prod.fst '' locus J ⊆ interior [(z,τ)] 0)
    (hJ : completeIn D J) (hR : Green c D.g D.field D.slab J R true)
    (hA : Green c D.g D.field D.slab J A false)
    (hRC : WaitSpatialCarrier [(z,τ)] 0 R) (hAC : WaitSpatialCarrier [(z,τ)] 0 A) :
    ∃ t ∈ interior [(z,τ)] 0, (∀ p ∈ locus J, p.1 < t) ∧
      ∀ W : Source,
        (∀ n : ℕ, ContDiffOn ℝ n W.1 (Prod.fst ⁻¹' interior [(z,τ)] 0) ∧
          ContDiffOn ℝ n W.2 (Prod.fst ⁻¹' interior [(z,τ)] 0)) →
        (∀ p : Four, p.1 ∈ interior [(z,τ)] 0 → (W.1 p).IsSymm ∧
          HasDerivAt (fun s : ℝ => fieldEq c (D.g + s • W.1) (D.field + s • W.2) p) 0 0) →
        sourcePair D.g J W = fullCanonicalForm
          (fun y => boundaryLegendreDirection c D.g D.field W (t,y))
          (fun y => boundaryLegendreDirection c D.g D.field (A - R) (t,y)) := by
  have hJ' : CompleteSource D.g D.field (interior [(z,τ)] 0) J :=
    ⟨hJ.1.1, hJ.1.2.1, hJ.1.2.2.1, hDates, fun p hp => hJ.1.2.2.2.2 p (hSub hp)⟩
  have hC : OrdConnected (interior [(z,τ)] 0) := ordConnected_Ioo
  have hR' := faceGreen_restrict hR hSub hC hDates
  have hA' := faceGreen_restrict hA hSub hC hDates
  have hg := faceSingleton_background D τ
  obtain ⟨t, ht, hAfter, _, H⟩ := wait_causalDifferenceLegendre_lateSlice e hReg
    (show 0 < [(z,τ)].length by simp) hI
    (by rwa [hg.1, hg.2]) (by rwa [hg.1, hg.2]) (by rwa [hg.1, hg.2]) hRC hAC
  refine ⟨t, ht, hAfter, fun W hW hEq => ?_⟩
  have h := H W hW (by simpa only [hg.1, hg.2] using hEq)
  rw [hg.1, hg.2] at h
  rw [h, fullCanonicalForm, ← integral_neg]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change -pairing _ _ = pairing _ _
  rw [show A - R = -(R - A) by abel, boundaryLegendreDirection_neg, pairing_neg_right]

end Legendre


section Cone

private def capFlux (G : ℝ × ℝ → ℝ) (tip : ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..(tip - t), G (t,x)

/-- Integrated divergence on the future shrinking conformal cap. The
axis current is kept explicitly, so regularity at zero is a separate
input to its disappearance. -/
theorem facePolar_coneFlux {Jt Jx : ℝ × ℝ → ℝ} (ht : ContDiff ℝ ∞ Jt) (hx : ContDiff ℝ 1 Jx)
    {t₀ tip : ℝ} (hDates : t₀ ≤ tip)
    (hDiv : ∀ t ∈ Icc t₀ tip, ∀ x ∈ Icc 0 (tip - t),
      fderiv ℝ Jt (t,x) (1,0) + fderiv ℝ Jx (t,x) (0,1) = 0) :
    (∫ x in 0..(tip - t₀), Jt (t₀,x)) =
      (∫ t in t₀..tip, (Jt (t,tip-t) + Jx (t,tip-t)) - Jx (t,0)) := by
  let G (p : ℝ × ℝ) := (tip - p.1) * Jt (p.1, (tip - p.1) * p.2)
  have hG : ContDiff ℝ ∞ G := by
    dsimp only [G]
    fun_prop
  have hEq (t : ℝ) : capFlux Jt tip t = ∫ x in 0..1, G (t,x) := by
    change (∫ x in 0..(tip - t), Jt (t,x)) = ∫ x in (0:ℝ)..1, (tip - t) * Jt (t,(tip - t) * x)
    rw [intervalIntegral.integral_const_mul]
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (f := fun x => Jt (t,x)) (tip - t)).symm
  have hd (t : ℝ) (ht₀ : t ∈ Icc t₀ tip) :
      HasDerivAt (capFlux Jt tip) (Jx (t,0) - (Jt (t,tip-t) + Jx (t,tip-t))) t := by
    have hDiff := waitIntegral_derivative (U := univ) (V := univ) isOpen_univ isOpen_univ
      (a := (0 : ℝ)) (b := 1) zero_le_one (subset_univ _) (by simpa using hG.contDiffOn) (mem_univ t)
    have htG : HasDerivAt (capFlux Jt tip)
        (∫ x in 0..1, fderiv ℝ G (t,x) (1,0)) t :=
      hDiff.congr_of_eventuallyEq (.of_forall fun s => hEq s)
    have hpoint (y : ℝ) (hy : y ∈ Icc 0 1) :
        fderiv ℝ G (t,y) (1,0) =
        -(fderiv ℝ Jx (t,(tip-t)*y) (0,1) * (tip-t) +
          (Jt (t,(tip-t)*y) + y * (fderiv ℝ Jt (t,(tip-t)*y) (0,1) * (tip-t)))) := by
      have hm : (tip - t) * y ∈ Icc 0 (tip - t) :=
        ⟨mul_nonneg (sub_nonneg.mpr ht₀.2) hy.1, mul_le_of_le_one_right (sub_nonneg.mpr ht₀.2) hy.2⟩
      have hD := hDiv t ht₀ _ hm
      have hstep := ((hasDerivAt_id' t).prodMk
        (((hasDerivAt_const t tip).sub (hasDerivAt_id' t)).mul_const y))
      have hcomp := ((ht.differentiable (by simp) (t,(tip-t)*y)).hasFDerivAt.comp_hasDerivAt t
        hstep)
      have hwhole := ((hasDerivAt_const t tip).sub (hasDerivAt_id' t)).mul hcomp
      have hparam := (hG.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))
      have hval := hparam.unique hwhole
      change fderiv ℝ G (t,y) (1,0) = _ at hval
      rw [hval]
      have hsplit : ((1, (0 - 1) * y) : ℝ × ℝ) = (1,0) + (-y) • (0,1) := by
        ext <;> simp
      simp only [Function.comp_apply, Pi.sub_apply, hsplit, map_add, map_smul, smul_eq_mul]
      nlinarith only [congrArg (fun z : ℝ => (tip-t) * z) hD]
    let K (y : ℝ) := -(Jx (t,(tip-t)*y) + y * Jt (t,(tip-t)*y))
    have hK (y : ℝ) : HasDerivAt K
        (-(fderiv ℝ Jx (t,(tip-t)*y) (0,1) * (tip-t) +
          (Jt (t,(tip-t)*y) + y * (fderiv ℝ Jt (t,(tip-t)*y) (0,1) * (tip-t))))) y := by
      have hstep := (hasDerivAt_const y t).prodMk ((hasDerivAt_id' y).const_mul (tip - t))
      have ha := ((hx.differentiable one_ne_zero (t,(tip-t)*y)).hasFDerivAt.comp_hasDerivAt y hstep)
      have hb := ((ht.differentiable (by simp) (t,(tip-t)*y)).hasFDerivAt.comp_hasDerivAt y hstep)
      have hs : ((0, (tip - t) * 1) : ℝ × ℝ) = (tip - t) • (0,1) := by simp
      convert (ha.add ((hasDerivAt_id' y).mul hb)).neg using 1
      · rfl
      · simp only [Function.comp_apply, hs, map_smul, smul_eq_mul, one_mul]
        ring
    have hi : IntervalIntegrable (fun x => fderiv ℝ G (t,x) (1,0)) volume 0 1 :=
      (((hG.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := K) (fun y hy => (hpoint y (by simpa only [uIcc_of_le zero_le_one] using hy)) ▸ hK y) hi
    rw [hfund] at htG
    convert htG using 1
    simp only [K, mul_one, one_mul, mul_zero, zero_mul, add_zero]
    ring
  have hi : IntervalIntegrable (fun t => Jx (t,0) - (Jt (t,tip-t) + Jx (t,tip-t))) volume t₀ tip := by
    exact ((hx.continuous.comp (continuous_id.prodMk continuous_const)).sub
      ((ht.continuous.comp (continuous_id.prodMk (continuous_const.sub continuous_id))).add
        (hx.continuous.comp (continuous_id.prodMk (continuous_const.sub continuous_id))))).intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le hDates] using ht)) hi
  have hz : capFlux Jt tip tip = 0 := by simp [capFlux]
  rw [hz, zero_sub] at h
  calc
    capFlux Jt tip t₀ = -(∫ t in t₀..tip, Jx (t,0) - (Jt (t,tip-t) + Jx (t,tip-t))) := by
      linarith only [h]
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      ring

/-- Change the incoming face flux from increasing time to increasing
radius. This substitution accounts for the sign of the outgoing radial
derivative on the fixed future face. -/
theorem facePolar_coneFlux_radius (j : ℝ × ℝ → ℝ) (t₀ tip : ℝ) :
    (∫ t in t₀..tip, j (t,tip-t)) = ∫ x in 0..(tip-t₀), j (tip-x,x) := by
  simpa only [sub_self, sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left (f := fun x => j (tip-x,x)) (a := t₀) (b := tip) tip)

end Cone

section MasterComparison

variable {ι : Type*} [Fintype ι]

/-- Conservation equates the equatorial canonical momentum pairing to the
negative skew trace on the incoming face, in its conformal radial coordinate. -/
theorem facePolar_equatorial_current
    (A : ℝ × ℝ → Coefficient ι)
    (T Tt Tx Y Yt Yx : ℝ × ℝ → Column ι) {t₀ tip : ℝ} (hDates : t₀ ≤ tip)
    (hA : ∀ x, (A (t₀,x))ᵀ = -A (t₀,x))
    (ht : ContDiff ℝ ∞ (fun p => (facePolarCurrent (A p) (T p) (Tt p) (Tx p)
      (Y p) (Yt p) (Yx p)).1))
    (hx : ContDiff ℝ 1 (fun p => (facePolarCurrent (A p) (T p) (Tt p) (Tx p)
      (Y p) (Yt p) (Yx p)).2))
    (hDiv : ∀ t ∈ Icc t₀ tip, ∀ x ∈ Icc 0 (tip-t),
      fderiv ℝ (fun p => (facePolarCurrent (A p) (T p) (Tt p) (Tx p)
        (Y p) (Yt p) (Yx p)).1) (t,x) (1,0) +
      fderiv ℝ (fun p => (facePolarCurrent (A p) (T p) (Tt p) (Tx p)
        (Y p) (Yt p) (Yx p)).2) (t,x) (0,1) = 0)
    (hAxis : ∀ t ∈ Icc t₀ tip, T (t,0) = 0 ∧ Y (t,0) = 0) :
    (∫ x in 0..(tip-t₀), T (t₀,x) ⬝ᵥ facePolarMomentum (A (t₀,x)) (Y (t₀,x)) (Yt (t₀,x)) -
      facePolarMomentum (A (t₀,x)) (T (t₀,x)) (Tt (t₀,x)) ⬝ᵥ Y (t₀,x)) =
      -(∫ x in 0..(tip-t₀), skewDot (T (tip-x,x)) (Tx (tip-x,x) - Tt (tip-x,x))
        (Y (tip-x,x)) (Yx (tip-x,x) - Yt (tip-x,x))) := by
  calc
    _ = ∫ x in 0..(tip-t₀), (facePolarCurrent (A (t₀,x)) (T (t₀,x)) (Tt (t₀,x))
          (Tx (t₀,x)) (Y (t₀,x)) (Yt (t₀,x)) (Yx (t₀,x))).1 := by
      apply intervalIntegral.integral_congr
      intro x _
      exact (facePolarCurrent_time _ (hA x) _ _ _ _ _ _).symm
    _ = _ := by
      let j (p : ℝ × ℝ) := -skewDot (T p) (Tx p - Tt p) (Y p) (Yx p - Yt p)
      rw [facePolar_coneFlux ht hx hDates hDiv, ← intervalIntegral.integral_neg]
      have hsub := facePolar_coneFlux_radius j t₀ tip
      rw [← hsub]
      apply intervalIntegral.integral_congr
      intro t ht'
      obtain ⟨hT, hY⟩ := hAxis t (by simpa only [uIcc_of_le hDates] using ht')
      dsimp only [j]
      rw [facePolarCurrent_futureCap]
      simp [facePolarCurrent, skewDot, hT, hY]

/-- The incoming-face derivative contains the actual areal-radius
Jacobian. This change of variables keeps the orientation and both slots. -/
theorem facePolar_face_arealRadius {r r' : ℝ → ℝ} {B rC : ℝ}
    (h₀ : r 0 = 0) (hB : r B = rC) (hr : ∀ s ∈ uIcc 0 B, HasDerivAt r (r' s) s)
    (hr' : ContinuousOn r' (uIcc 0 B)) (T Tr Y Yr : ℝ → Column ι)
    (hT : Continuous T) (hTr : Continuous Tr) (hY : Continuous Y) (hYr : Continuous Yr) :
    (∫ x in 0..B, skewDot (T (r x)) (r' x • Tr (r x)) (Y (r x)) (r' x • Yr (r x))) =
      ∫ u in 0..rC, skewDot (T u) (Tr u) (Y u) (Yr u) := by
  have hc : Continuous (fun u => skewDot (T u) (Tr u) (Y u) (Yr u)) := by
    simp only [skewDot, dotProduct]
    fun_prop
  have hsub := intervalIntegral.integral_comp_mul_deriv hr hr' hc
  rw [h₀, hB] at hsub
  rw [← hsub]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [skewDot, dotProduct_smul, smul_dotProduct, smul_eq_mul, Function.comp_apply]
  ring

end MasterComparison

section Transgression

variable {ι η : Type*} [Fintype ι] [Fintype η]

private theorem dot_move_matrix (B : Matrix ι η ℝ) (T : Column ι) (v : Column η) :
    (B *ᵥ v) ⬝ᵥ T = v ⬝ᵥ (Bᵀ *ᵥ T) :=
  (dotProduct_comm _ _).trans (dotProduct_transpose_mulVec B v T).symm

/-- Volume IV's interval correction integrates to its value at the outer
cut less its value at the inner cut. The signs here use incoming flux. -/
theorem facePolar_nullFlux_transgression {raw master corner : ℝ → ℝ} {rC : ℝ}
    (hR : 0 ≤ rC) (hCont : ContinuousOn corner (Icc 0 rC))
    (hDer : ∀ r ∈ Ioo 0 rC, HasDerivAt corner (raw r - master r) r)
    (hRaw : IntervalIntegrable raw volume 0 rC) (hMaster : IntervalIntegrable master volume 0 rC) :
    -(∫ r in 0..rC, raw r) = -(∫ r in 0..rC, master r) - (corner rC - corner 0) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hCont hDer (hRaw.sub hMaster)
  rw [intervalIntegral.integral_sub hRaw hMaster] at h
  linarith only [h]

/-- Pointwise algebra of the gauge transgression from `H=T+Bζ` to `T`.
The two equations with `Mᵀ` are the radial trace equations multiplied by
`Mᵀ`, using `Mᵀ P = -2 Bᵀ`. -/
theorem facePolar_transgression_algebra
    (B Bd : Matrix ι η ℝ) (M J K Kd : Coefficient η)
    (T Td Y Yd : Column ι) (v vd w wd : Column η)
    (hPlus : Bᵀ * B + K = M) (hMinus : Bᵀ * B - K = Mᵀ)
    (hK : Bᵀ * Bd - Bdᵀ * B - Kd = Jᵀ * M - Mᵀ * J)
    (hv : Mᵀ *ᵥ vd = Mᵀ *ᵥ (J *ᵥ v) - (2 : ℝ) • (Bᵀ *ᵥ Td))
    (hw : Mᵀ *ᵥ wd = Mᵀ *ᵥ (J *ᵥ w) - (2 : ℝ) • (Bᵀ *ᵥ Yd)) :
    skewDot (T + B *ᵥ v) (Td + (Bd *ᵥ v + B *ᵥ vd))
        (Y + B *ᵥ w) (Yd + (Bd *ᵥ w + B *ᵥ wd)) - skewDot T Td Y Yd =
      (Td ⬝ᵥ (B *ᵥ w) + T ⬝ᵥ (Bd *ᵥ w + B *ᵥ wd)) -
      (vd ⬝ᵥ (Bᵀ *ᵥ Y) + v ⬝ᵥ (Bdᵀ *ᵥ Y + Bᵀ *ᵥ Yd)) +
      (vd ⬝ᵥ (K *ᵥ w) + v ⬝ᵥ (Kd *ᵥ w + K *ᵥ wd)) := by
  have hPlus' := congrArg (fun L : Coefficient η => vd ⬝ᵥ (L *ᵥ w)) hPlus
  have hMinus' := congrArg (fun L : Coefficient η => v ⬝ᵥ (L *ᵥ wd)) hMinus
  have hK' := congrArg (fun L : Coefficient η => v ⬝ᵥ (L *ᵥ w)) hK
  have hv' := congrArg (fun z : Column η => w ⬝ᵥ z) hv
  have hw' := congrArg (fun z : Column η => v ⬝ᵥ z) hw
  simp only [skewDot, dotProduct_add, add_dotProduct, dot_move_matrix] at *
  simp only [add_mulVec, sub_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hPlus' hMinus' hK' hv' hw'
  rw [dotProduct_transpose_mulVec] at hv'
  have hMove : w ⬝ᵥ (Mᵀ *ᵥ (J *ᵥ v)) = (J *ᵥ v) ⬝ᵥ (M *ᵥ w) := by
    simpa only [transpose_transpose] using (dotProduct_transpose_mulVec Mᵀ (J *ᵥ v) w).symm
  rw [hMove, dotProduct_transpose_mulVec B w Td] at hv'
  rw [dotProduct_transpose_mulVec J v (M *ᵥ w), dotProduct_comm (M *ᵥ w) (J *ᵥ v)] at hK'
  linarith only [hPlus', hMinus', hK', hv', hw']

/-- The three skew coefficients of the transgression follow from Volume IV's
two matrix identities with `B₁ = B' + BJ`. -/
theorem facePolar_transgression_coefficients (B Bd : Matrix ι η ℝ) (M Md J : Coefficient η)
    (hM : M + Mᵀ = (2 : ℝ) • (Bᵀ * B))
    (hMd : Md + Jᵀ * M + M * J = (2 : ℝ) • (Bᵀ * (Bd + B * J))) :
    let K := (1 / 2 : ℝ) • (M - Mᵀ)
    let Kd := (1 / 2 : ℝ) • (Md - Mdᵀ)
    Bᵀ * B + K = M ∧ Bᵀ * B - K = Mᵀ ∧
      Bᵀ * Bd - Bdᵀ * B - Kd = Jᵀ * M - Mᵀ * J := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, smul_add, ← Matrix.smul_mul, ← hM,
    Matrix.add_mul] at hMd
  rw [Matrix.smul_mul] at hMd
  have hAux : Md + Jᵀ * M - Mᵀ * J = (2 : ℝ) • (Bᵀ * Bd) := by
    ext i j
    have h := congrFun (congrFun hMd i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith only [h]
  have hTrans := congrArg Matrix.transpose hAux
  simp only [transpose_sub, transpose_add, transpose_mul, transpose_smul,
    transpose_transpose] at hTrans
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hM i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    linarith only [h]
  · ext i j
    have h := congrFun (congrFun hM i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    linarith only [h]
  · ext i j
    have h := congrFun (congrFun hAux i) j
    have h' := congrFun (congrFun hTrans i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h h' ⊢
    linarith only [h, h']

/-- Differentiate the exact corner expression for the gauge subtraction.
Here `v,w` are the two columns `ζ=M⁻¹n` for the two physical fields. -/
theorem facePolar_transgression_derivative
    {B : ℝ → Matrix ι η ℝ} {Bd : Matrix ι η ℝ} {M : ℝ → Coefficient η}
    {Md J : Coefficient η} {T Y : ℝ → Column ι} {Td Yd : Column ι}
    {v w : ℝ → Column η} {vd wd : Column η} {s : ℝ}
    (hB : ∀ i j, HasDerivAt (fun r => B r i j) (Bd i j) s)
    (hM : ∀ i j, HasDerivAt (fun r => M r i j) (Md i j) s)
    (hT : ∀ i, HasDerivAt (fun r => T r i) (Td i) s)
    (hY : ∀ i, HasDerivAt (fun r => Y r i) (Yd i) s)
    (hv : ∀ i, HasDerivAt (fun r => v r i) (vd i) s)
    (hw : ∀ i, HasDerivAt (fun r => w r i) (wd i) s)
    (hSym : M s + (M s)ᵀ = (2 : ℝ) • ((B s)ᵀ * B s))
    (hMat : Md + Jᵀ * M s + M s * J = (2 : ℝ) • ((B s)ᵀ * (Bd + B s * J)))
    (hvEq : (M s)ᵀ *ᵥ vd = (M s)ᵀ *ᵥ (J *ᵥ v s) - (2 : ℝ) • ((B s)ᵀ *ᵥ Td))
    (hwEq : (M s)ᵀ *ᵥ wd = (M s)ᵀ *ᵥ (J *ᵥ w s) - (2 : ℝ) • ((B s)ᵀ *ᵥ Yd)) :
    HasDerivAt (fun r => T r ⬝ᵥ (B r *ᵥ w r) - v r ⬝ᵥ ((B r)ᵀ *ᵥ Y r) +
      v r ⬝ᵥ (((1 / 2 : ℝ) • (M r - (M r)ᵀ)) *ᵥ w r))
      (skewDot (T s + B s *ᵥ v s) (Td + (Bd *ᵥ v s + B s *ᵥ vd))
        (Y s + B s *ᵥ w s) (Yd + (Bd *ᵥ w s + B s *ᵥ wd)) - skewDot (T s) Td (Y s) Yd) s := by
  let K (r : ℝ) := (1 / 2 : ℝ) • (M r - (M r)ᵀ)
  let Kd := (1 / 2 : ℝ) • (Md - Mdᵀ)
  have hK (i j : η) : HasDerivAt (fun r => K r i j) (Kd i j) s :=
    ((hM i j).sub (hM j i)).const_mul (1 / 2 : ℝ)
  have hBt (i : η) (j : ι) : HasDerivAt (fun r => (B r)ᵀ i j) (Bdᵀ i j) s := hB j i
  obtain ⟨hPlus, hMinus, hSkew⟩ := facePolar_transgression_coefficients (B s) Bd (M s) Md J hSym hMat
  rw [facePolar_transgression_algebra (B s) Bd (M s) J (K s) Kd (T s) Td (Y s) Yd
    (v s) vd (w s) wd hPlus hMinus hSkew hvEq hwEq]
  exact ((hasDerivAt_dot hT (hasDerivAt_mulVec hB hw)).sub
    (hasDerivAt_dot hv (hasDerivAt_mulVec hBt hY))).add
    (hasDerivAt_dot hv (hasDerivAt_mulVec hK hw))

end Transgression

section ModeSum

/-- Read the two action-unit equatorial slots from the same finite equation
blocks and the original real mode indexing. Radius is conformal here. -/
def facePolarActionCauchy {κ : Type*} {I : κ → Type*} [∀ k, Fintype (I k)]
    (m : (Σ k, I k) ≃ ModeIndex) (t : ℝ)
    (A : (k : κ) → ℝ × ℝ → Coefficient (I k))
    (Y Yt : (k : κ) → ℝ × ℝ → Column (I k)) : FaceMasterCauchy :=
  (fun j x => let i := m.symm j; Y i.1 (t,x) i.2,
    fun j x => let i := m.symm j; facePolarMomentum (A i.1 (t,x)) (Y i.1 (t,x)) (Yt i.1 (t,x)) i.2)

/-- The mode slots give the same time current for each coupled block. -/
theorem facePolarActionCauchy_time {κ : Type*} {I : κ → Type*} [∀ k, Fintype (I k)]
    (m : (Σ k, I k) ≃ ModeIndex) (t x : ℝ) (k : κ)
    (A : (k : κ) → ℝ × ℝ → Coefficient (I k))
    (T Tt Tx Y Yt Yx : (k : κ) → ℝ × ℝ → Column (I k))
    (hA : (A k (t,x))ᵀ = -(A k (t,x))) :
    let q := facePolarActionCauchy m t A T Tt
    let p := facePolarActionCauchy m t A Y Yt
    skewDot (fun i => q.1 (m ⟨k,i⟩) x) (fun i => q.2 (m ⟨k,i⟩) x)
      (fun i => p.1 (m ⟨k,i⟩) x) (fun i => p.2 (m ⟨k,i⟩) x) =
    (facePolarCurrent (A k (t,x)) (T k (t,x)) (Tt k (t,x)) (Tx k (t,x))
      (Y k (t,x)) (Yt k (t,x)) (Yx k (t,x))).1 := by
  let read (U : (a : κ) → Column (I a)) (i : I k) :=
    let j := m.symm (m ⟨k,i⟩)
    U j.1 j.2
  have hRead (U : (a : κ) → Column (I a)) : read U = U k := by
    funext i
    exact congrArg (fun j : Σ a, I a => U j.1 j.2) (m.symm_apply_apply ⟨k,i⟩)
  let momentum (W Wt : (a : κ) → ℝ × ℝ → Column (I a)) (a : κ) :=
    facePolarMomentum (A a (t,x)) (W a (t,x)) (Wt a (t,x))
  change read (fun a => T a (t,x)) ⬝ᵥ read (momentum Y Yt) -
    read (momentum T Tt) ⬝ᵥ read (fun a => Y a (t,x)) = _
  simp only [hRead, momentum]
  exact (facePolarCurrent_time _ hA (T k (t,x)) (Tt k (t,x)) (Tx k (t,x))
    (Y k (t,x)) (Yt k (t,x)) (Yx k (t,x))).symm

/-- Convert the two master entries in action units to the dimensionless
convention. Both entries carry the same factor. -/
def faceMasterDimensionless (ℏ : ℝ) (q : FaceMasterCauchy) : FaceMasterCauchy :=
  (fun j r => q.1 j r / Real.sqrt ℏ, fun j r => q.2 j r / Real.sqrt ℏ)

/-- The two factors `1/√ℏ` in the time pairing give exactly `ℏ⁻¹`. -/
theorem faceMasterCauchySigma_action {ℏ : ℝ} (hℏ : 0 < ℏ) (B : ℝ) (q p : FaceMasterCauchy) :
    faceMasterCauchySigma B q p =
      ℏ * faceMasterCauchySigma B (faceMasterDimensionless ℏ q) (faceMasterDimensionless ℏ p) := by
  simp only [faceMasterCauchySigma, ← tsum_mul_left, ← integral_const_mul, faceMasterDimensionless]
  apply tsum_congr
  intro j
  apply integral_congr_ae
  exact ae_of_all _ fun r => by
    dsimp only
    have hs := Real.mul_self_sqrt hℏ.le
    rw [div_mul_div_comm, div_mul_div_comm, hs, ← sub_div, mul_div_cancel₀ _ hℏ.ne']

/-- Regroup the original real modes into finite equation blocks. The
summability hypothesis is on the actual signed equatorial mode integrals. -/
theorem faceMasterCauchySigma_blocks {κ : Type*} {I : κ → Type*} [∀ k, Fintype (I k)]
    (m : (Σ k, I k) ≃ ModeIndex) {B : ℝ} (hB : 0 ≤ B) (q p : FaceMasterCauchy)
    (hInt : ∀ j, IntervalIntegrable (fun x => q.1 j x * p.2 j x - q.2 j x * p.1 j x) volume 0 B)
    (hSum : Summable (fun j => ∫ x in Ioo 0 B, q.1 j x * p.2 j x - q.2 j x * p.1 j x)) :
    faceMasterCauchySigma B q p = ∑' k, ∫ x in 0..B,
      skewDot (fun i => q.1 (m ⟨k,i⟩) x) (fun i => q.2 (m ⟨k,i⟩) x)
        (fun i => p.1 (m ⟨k,i⟩) x) (fun i => p.2 (m ⟨k,i⟩) x) := by
  let a (j : ModeIndex) := ∫ x in Ioo 0 B, q.1 j x * p.2 j x - q.2 j x * p.1 j x
  have hSum' : Summable (fun j => a (m j)) := m.summable_iff.2 hSum
  change ∑' j, a j = _
  rw [← m.tsum_eq a, hSum'.tsum_sigma' (fun _ => (hasSum_fintype _).summable)]
  apply tsum_congr
  intro k
  simp only [tsum_fintype, a, skewDot, dotProduct, ← Finset.sum_sub_distrib]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hInt (m ⟨k,i⟩))]
  simp only [intervalIntegral.integral_of_le hB, integral_Ioc_eq_integral_Ioo]

end ModeSum

section WardAssembly

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} (D : Diamond e b z)

/-- Compose the signed endpoint, the raw face comparison on the same pair, the gauge
correction on the areal cap, and the conformal equatorial current. `q,p` are the equatorial
configuration and canonical momentum in action units for the literal Ward lift and the
advanced-minus-retarded field. -/
theorem faceWard_equatorialGreen {κ : Type*} {I : κ → Type*} [∀ k, Fintype (I k)]
    (m : (Σ k, I k) ≃ ModeIndex) {B rC t : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ rC)
    (J R A : Source) (v : Label) (q p : FaceMasterCauchy)
    (raw master corner : κ → ℝ → ℝ)
    (hLate : sourcePair D.g J (faceWardVariation D v) = fullCanonicalForm
      (fun y => boundaryLegendreDirection c D.g D.field (faceWardVariation D v) (t,y))
      (fun y => boundaryLegendreDirection c D.g D.field (A - R) (t,y)))
    (hADM : fullCanonicalForm
      (fun y => boundaryLegendreDirection c D.g D.field (faceWardVariation D v) (t,y))
      (fun y => boundaryLegendreDirection c D.g D.field (A - R) (t,y)) =
      ∑' k, -(∫ r in 0..rC, raw k r))
    (hRaw : ∀ k, IntervalIntegrable (raw k) volume 0 rC)
    (hMaster : ∀ k, IntervalIntegrable (master k) volume 0 rC)
    (hCont : ∀ k, ContinuousOn (corner k) (Icc 0 rC))
    (hDer : ∀ k, ∀ r ∈ Ioo 0 rC, HasDerivAt (corner k) (raw k r - master k r) r)
    (hCut : ∀ k, corner k rC = corner k 0)
    (hFace : ∀ k, -(∫ r in 0..rC, master k r) = ∫ x in 0..B,
      skewDot (fun i => q.1 (m ⟨k,i⟩) x) (fun i => q.2 (m ⟨k,i⟩) x)
        (fun i => p.1 (m ⟨k,i⟩) x) (fun i => p.2 (m ⟨k,i⟩) x))
    (hInt : ∀ j, IntervalIntegrable (fun x => q.1 j x * p.2 j x - q.2 j x * p.1 j x) volume 0 B)
    (hSum : Summable (fun j => ∫ x in Ioo 0 B, q.1 j x * p.2 j x - q.2 j x * p.1 j x)) :
    sourcePair D.g J (faceWardVariation D v) = c.hbar * faceMasterCauchySigma B
      (faceMasterDimensionless c.hbar q) (faceMasterDimensionless c.hbar p) := by
  rw [hLate, hADM, ← faceMasterCauchySigma_action c.quantum, faceMasterCauchySigma_blocks m hB q p hInt hSum]
  apply tsum_congr
  intro k
  rw [facePolar_nullFlux_transgression hR (hCont k) (hDer k) (hRaw k) (hMaster k),
    hCut k, sub_self, sub_zero, hFace k]

end WardAssembly

end QG.Scalar.Laboratory
