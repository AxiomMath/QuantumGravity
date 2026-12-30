import QG.Scalar.Scattering.Collision.Occupation.MarkedRestNarrow
import QG.Scalar.Scattering.Collision.Occupation.MarkedRestHilbertSchmidt

/-! The product Hilbert–Schmidt norm and the squared norm of the physical
vector-valued column agree, including for differences of two totals. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private theorem L2_norm_sq_integral {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure Z} (k : Lp E 2 μ) :
    ‖k‖^2 = ∫ z, ‖k z‖^2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) k k)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    change RCLike.re ⟪k z, k z⟫_ℂ = ‖k z‖^2
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖k z‖ : ℝ) : ℂ)^2).re = ‖k z‖^2
    rw [← Complex.ofReal_pow, Complex.ofReal_re])

theorem markedPhysicalRestColumn_ae_eq (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1)
    (u : AngularIndex) :
    ⇑(markedPhysicalRestColumn A c hA hP hz u) =ᵐ[markedRestPhase]
      fun v => invariantMass P • markedRestKernel A c P u v := by
  exact (Lp.coeFn_smul (invariantMass P) (markedRestColumn A c hA hP hz u)).trans
    ((markedRestColumn_ae_eq A c hA hP hz u).mono fun v hv => by
      change invariantMass P • markedRestColumn A c hA hP hz u v = _
      rw [hv])

private theorem memLp_markedPhysicalRestColumn (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    MemLp (markedPhysicalRestColumn A c hA hP hz) 2 angularPhase :=
  (memLp_markedRestColumn A c hA hP hz).const_smul (invariantMass P)

/-- The physical crossing column as a vector-valued L² function of the
incoming angular and spin variables. -/
def markedPhysicalRestColumnLp (A : CollisionData) (c : Constants) (P : Four) :
    Lp (Lp ℂ 2 markedRestPhase) 2 angularPhase :=
  if h : A.Rs ≤ 1/2 ∧ P ∈ futureCone ∧ c.vertex * invariantMass P < 1 then
    (memLp_markedPhysicalRestColumn A c h.1 h.2.1 h.2.2).toLp
      (markedPhysicalRestColumn A c h.1 h.2.1 h.2.2)
  else 0

theorem coe_markedPhysicalRestColumnLp (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    ⇑(markedPhysicalRestColumnLp A c P) =ᵐ[angularPhase]
      markedPhysicalRestColumn A c hA hP hz := by
  rw [markedPhysicalRestColumnLp, dite_eq_left ⟨hA, hP, hz⟩]
  exact MemLp.coeFn_toLp _

/-- Fubini identifies the distance of the vector columns with the
Hilbert–Schmidt distance of the kernels on the exact product measure. -/
theorem norm_sub_markedPhysicalRestColumnLp_eq (A : CollisionData) (c : Constants) {P Q : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hPz : c.vertex * invariantMass P < 1)
    (hQ : Q ∈ futureCone) (hQz : c.vertex * invariantMass Q < 1) :
    ‖markedPhysicalRestColumnLp A c P - markedPhysicalRestColumnLp A c Q‖ =
      ‖markedPhysicalKernelLp A c P - markedPhysicalKernelLp A c Q‖ := by
  let g (R : Four) := markedPhysicalRestColumnLp A c R
  let k (R : Four) := markedPhysicalKernelLp A c R
  let μ := angularPhase.prod markedRestPhase
  let F (uv : AngularIndex × MarkedRestIndex) :=
    ‖invariantMass P • markedRestKernel A c P uv.1 uv.2 -
      invariantMass Q • markedRestKernel A c Q uv.1 uv.2‖^2
  have hF : (fun uv => ‖(k P - k Q) uv‖^2) =ᵐ[μ] F := by
    filter_upwards [Lp.coeFn_sub (k P) (k Q), coe_markedPhysicalKernelLp A c hA hP hPz,
      coe_markedPhysicalKernelLp A c hA hQ hQz] with uv huv h₁ h₂
    dsimp only [F]
    rw [huv, Pi.sub_apply, h₁, h₂]
  have hFi : Integrable F μ :=
    ((Lp.memLp (k P - k Q)).integrable_norm_pow (by decide : 2 ≠ 0)).congr hF
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖g P - g Q‖^2 = ‖k P - k Q‖^2
  rw [L2_norm_sq_integral, L2_norm_sq_integral, integral_congr_ae hF, integral_prod F hFi]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (g P) (g Q), coe_markedPhysicalRestColumnLp A c hA hP hPz,
    coe_markedPhysicalRestColumnLp A c hA hQ hQz] with u hu h₁ h₂
  rw [hu, Pi.sub_apply, h₁, h₂, L2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (markedPhysicalRestColumn A c hA hP hPz u)
    (markedPhysicalRestColumn A c hA hQ hQz u), markedPhysicalRestColumn_ae_eq A c hA hP hPz u,
    markedPhysicalRestColumn_ae_eq A c hA hQ hQz u] with v huv hv₁ hv₂
  dsimp only [F]
  rw [huv, Pi.sub_apply, hv₁, hv₂]

/-- Physical marked columns converge in the norm used by a crossing kernel
when the common total approaches any permitted future timelike total. -/
theorem continuousAt_markedPhysicalRestColumnLp (A : CollisionData) (c : Constants) {P : Four}
    (hA : A.Rs ≤ 1/2) (hP : P ∈ futureCone) (hz : c.vertex * invariantMass P < 1) :
    ContinuousAt (markedPhysicalRestColumnLp A c) P := by
  have hc : Continuous (fun Q => c.vertex * invariantMass Q) := by
    unfold invariantMass minkowski
    fun_prop
  have hlocal : ∀ᶠ Q in 𝓝 P, Q ∈ futureCone ∧ c.vertex * invariantMass Q < 1 :=
    (show ∀ᶠ Q in 𝓝 P, Q ∈ futureCone from isOpen_futureCone.mem_nhds hP).and
      (hc.continuousAt.eventually (Iio_mem_nhds hz))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact (tendsto_iff_norm_sub_tendsto_zero.mp
    (continuousAt_markedPhysicalKernelLp A c hA hP hz)).congr'
    (hlocal.mono fun Q hQ => (norm_sub_markedPhysicalRestColumnLp_eq A c
      hA hQ.1 hQ.2 hP hz).symm)

end QG.Scalar.Scattering
