import QG.Scalar.Laboratory.Dials.LabCircleTrajectory
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! The translated physical pulse can be differentiated in each finite
clock coefficient with the actual diagonal frequency and control. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace QG.Scalar.Laboratory
open ScalarModel Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step Frequency ω)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {t : List (ℝ × ℝ)}

def labCirclePhase (C : Circle D S ε y g t) (ω a θ : ℝ) :=
  cis (-ω * (a/S+θ)) * C.ψ (-1+θ)

private theorem labCirclePhase_deriv (C : Circle D S ε y g t) (ω a θ : ℝ) :
    HasDerivAt (fun s => labCirclePhase C ω s θ)
      (((-Complex.I / (S : ℂ)) * (ω : ℂ)) * labCirclePhase C ω a θ) a := by
  have ha := (((hasDerivAt_id' a).div_const S).add_const θ).const_mul (-ω)
  have h := (((ha.ofReal_comp).const_mul Complex.I).cexp).mul_const (C.ψ (-1+θ))
  convert h using 1
  · rfl
  · change ((-Complex.I / (S : ℂ)) * (ω : ℂ)) *
        (Complex.exp (Complex.I * ↑(-ω * (a/S+θ))) * C.ψ (-1+θ)) =
        Complex.exp (Complex.I * ↑(-ω * (a/S+θ))) * (Complex.I * ↑(-ω * (1/S))) * C.ψ (-1+θ)
    rw [one_div]
    push_cast
    ring

/-- Strongly continuous unitary fibres act continuously on the
offset-dependent columns reached after a laboratory operation. -/
theorem labCircle_fibreColumn_continuous {C : Circle D S ε y g t} (P : Trajectory C)
    {v : ℝ → x.H.E} (hv : Continuous v) :
    Continuous (fun z : ℝ × ℝ => P.U z.2 z.1 (v z.2)) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  have h₁ := Metric.tendsto_nhds.mp
    ((hv.comp continuous_snd).continuousAt (x := z)) (δ/2) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp
    (((P.continuous (v z.2)).comp continuous_swap).continuousAt (x := z)) (δ/2) (by positivity)
  filter_upwards [h₁, h₂] with q hq hq'
  calc
    dist (P.U q.2 q.1 (v q.2)) (P.U z.2 z.1 (v z.2)) ≤
        dist (P.U q.2 q.1 (v q.2)) (P.U q.2 q.1 (v z.2)) +
          dist (P.U q.2 q.1 (v z.2)) (P.U z.2 z.1 (v z.2)) := dist_triangle _ _ _
    _ < δ := by
      rw [LinearIsometryEquiv.dist_map]
      exact (add_lt_add hq hq').trans_eq (add_halves δ)

/-- The unnormalized Fourier lift has the clock diagonal plus the Fourier
coefficient of the actual instantaneous control, at every interior date. -/
theorem labCircle_fourierColumn_deriv {C : Circle D S ε y g t} (P : Trajectory C)
    {a : ℝ} (ha : a ∈ Ioo (-S) (4*S)) (ω : ℝ) {v : ℝ → x.H.E} (hv : Continuous v) :
    HasDerivAt (fun s =>
      ∫ θ in (-C.Δ)..C.Δ, labCirclePhase C ω s θ • P.U θ s (v θ))
    ((-Complex.I / (S : ℂ)) • (ω •
      (∫ θ in (-C.Δ)..C.Δ, labCirclePhase C ω a θ • P.U θ a (v θ)) +
      ∫ θ in (-C.Δ)..C.Δ, labCirclePhase C ω a θ • C.B (a/S+θ) (P.U θ a (v θ)))) a := by
  let F (s θ : ℝ) := labCirclePhase C ω s θ • P.U θ s (v θ)
  let G (s θ : ℝ) := labCirclePhase C ω s θ • C.B (s/S+θ) (P.U θ s (v θ))
  let R (s θ : ℝ) := (-Complex.I / (S : ℂ)) • (ω • F s θ + G s θ)
  have harg : Continuous (fun z : ℝ × ℝ => z.1/S+z.2) := by fun_prop
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hPhase : Continuous (Function.uncurry (labCirclePhase C ω)) :=
    (hcis.comp (continuous_const.mul harg)).mul
      ((C.pulse.1 0).continuous.comp (continuous_const.add continuous_snd))
  have hU : Continuous (fun z : ℝ × ℝ => P.U z.2 z.1 (v z.2)) :=
    labCircle_fibreColumn_continuous P hv
  have hF : Continuous F.uncurry := hPhase.smul hU
  have hG : Continuous G.uncurry :=
    hPhase.smul (((C.regular.1 0).continuous.comp harg).clm_apply hU)
  have hR : Continuous R.uncurry := continuous_const.smul ((continuous_const.smul hF).add hG)
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := -S) (b := 4*S)).prod
    (isCompact_Icc (a := -C.Δ) (b := C.Δ))).exists_bound_of_continuousOn hR.continuousOn
  have hθ (θ : ℝ) (hθ : θ ∈ Ioc (-C.Δ) C.Δ) : |θ| ≤ C.Δ :=
    abs_le.mpr ⟨hθ.1.le, hθ.2⟩
  have hder (s θ : ℝ) (hs : s ∈ Ioo (-S) (4*S)) (hθ' : θ ∈ Ioc (-C.Δ) C.Δ) :
      HasDerivAt (fun u => F u θ) (R s θ) s := by
    have h := (labCirclePhase_deriv C ω s θ).smul (P.derivative θ (hθ θ hθ') s
      (Ioo_subset_Icc_self hs) (v θ))
    convert h using 1
    simp only [R, F, G, smul_add, ← Complex.coe_smul, smul_smul]
    rw [mul_assoc, mul_comm (labCirclePhase C ω s θ)]
    exact add_comm _ _
  let μ := volume.restrict (Ioc (-C.Δ) C.Δ)
  have hint (V : ℝ → ℝ → x.H.E) (h : Continuous V.uncurry) (s : ℝ) :
      Integrable (V s) μ :=
    ((h.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Ioo (-S) (4*S)) (F := F) (F' := R) (bound := fun _ => M)
    (Ioo_mem_nhds ha.1 ha.2)
    (Eventually.of_forall fun s => (hint F hF s).aestronglyMeasurable)
    (hint F hF a) (hint R hR a).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ s hs =>
      hM (s, θ) ⟨Ioo_subset_Icc_self hs, Ioc_subset_Icc_self hθ⟩)
    (integrable_const _)
    ((ae_restrict_mem measurableSet_Ioc).mono fun θ hθ s hs => hder s θ hs hθ)).2
  have hle : -C.Δ ≤ C.Δ := by linarith [C.narrow.1]
  simp only [intervalIntegral.integral_of_le hle]
  change HasDerivAt (fun s => ∫ θ, F s θ ∂μ)
    ((-Complex.I / (S : ℂ)) • (ω • (∫ θ, F a θ ∂μ) + ∫ θ, G a θ ∂μ)) a
  have hRint : (∫ θ, R a θ ∂μ) =
      (-Complex.I / (S : ℂ)) • (ω • (∫ θ, F a θ ∂μ) + ∫ θ, G a θ ∂μ) := by
    have hAdd := integral_add (f := fun θ => ω • F a θ) (g := G a)
      (Integrable.smul ω (hint F hF a)) (hint G hG a)
    simp only [R]
    rw [integral_smul, hAdd, integral_smul]
  rwa [hRint] at hres

/-- The normalized frequency coefficient in the canonical pulse lift. -/
def labCircleLiftColumn (C : Circle D S ε y g t) {r : ℕ} (k : Frequency r)
    (a : ℝ) (u : ℝ → x.H.E) : x.H.E :=
  ((4 * C.weight r : ℝ)⁻¹) •
    ∫ θ in (-C.Δ)..C.Δ, labCirclePhase C (ω k) a θ • u θ

/-- The derivative of the actual physical lift in its original dial rows. -/
theorem labCircle_liftPacket_deriv {C : Circle D S ε y g t} (P : Trajectory C)
    {a : ℝ} (ha : a ∈ Ioo (-S) (4*S)) {r : ℕ} (B : DialBank x r) (s : Preset)
    {v : ℝ → x.H.E} (hv : Continuous v) :
    HasDerivAt (fun b => liftPacket B C s b (fun θ => P.U θ b (v θ)))
      ((-Complex.I / (S : ℂ)) • ∑ k, B.V s k
        (ω k • labCircleLiftColumn C k a (fun θ => P.U θ a (v θ)) +
          labCircleLiftColumn C k a (fun θ => C.B (a/S+θ) (P.U θ a (v θ))))) a := by
  let U (a θ : ℝ) := P.U θ a (v θ)
  let F (k : Frequency r) (a : ℝ) := labCircleLiftColumn C k a (U a)
  let G (k : Frequency r) :=
    ω k • F k a + labCircleLiftColumn C k a (fun θ => C.B (a/S+θ) (U a θ))
  have hrow (k : Frequency r) :
      HasDerivAt (fun b => B.V s k (F k b))
        ((-Complex.I / (S : ℂ)) • B.V s k (G k)) a := by
    have hd := (labCircle_fourierColumn_deriv P ha (ω k) hv).const_smul ((4 * C.weight r : ℝ)⁻¹)
    have h := ((B.V s k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hd
    change HasDerivAt (fun b => B.V s k (F k b))
      (B.V s k (((4 * C.weight r : ℝ)⁻¹) • ((-Complex.I / (S : ℂ)) •
        (ω k • (∫ θ in (-C.Δ)..C.Δ, labCirclePhase C (ω k) a θ • U a θ) +
          ∫ θ in (-C.Δ)..C.Δ, labCirclePhase C (ω k) a θ • C.B (a/S+θ) (U a θ))))) a at h
    rw [smul_comm ((4 * C.weight r : ℝ)⁻¹), map_smul, smul_add, smul_comm _ (ω k)] at h
    exact h
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hrow k)
  rw [← Finset.smul_sum] at h
  exact h

end QG.Scalar.Laboratory
