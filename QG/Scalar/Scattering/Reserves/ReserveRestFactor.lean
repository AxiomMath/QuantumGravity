import QG.Scalar.Scattering.Reserves.ReserveClosed
import QG.Scalar.Scattering.Radial.OccupationRadialAdjoint

/-! Exact reserve vectors have a common radial factor in the physical rest chart.
The rest coefficient is the orthogonal projection onto the finite spin screen. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay
open private restWave_at_logCoordinate transport_const_mul from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private reserve_ae_chart from QG.Scalar.Scattering.Reserves.ReserveClosed

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private abbrev ReserveSpin (n : ℕ) := EuclideanSpace ℂ (Spins n)

private def reserveRestScreen (q : Shell n) : Submodule ℂ (ReserveSpin n) where
  carrier := {a | SpinScreened q (WithLp.ofLp a)}
  zero_mem' := fun l _ => Boson.screen_zero (q l)
  add_mem' := fun ha hb l i => Boson.screen_add (ha l i) (hb l i)
  smul_mem' := fun a _ ha l i => Boson.screen_smul a (ha l i)

private def reserveScreenedColumn (q : Shell n) (b : Spins n → ℂ) : Spins n → ℂ :=
  WithLp.ofLp ((reserveRestScreen q).starProjection (WithLp.toLp 2 b))

private theorem reserve_restColumn_project {k : Shell n} (hk : massShell k)
    (u : Sector n) (hu : SpinScreened k (u k)) (a : Spins n → ℂ)
    (ha : u k = radialReconstruct k a) :
    restWave ϑ (total k).2 (restShape k) u (logCoordinate ϑ (total k)) =
      reserveScreenedColumn (restShape k) a := by
  let r := restWave ϑ (total k).2 (restShape k) u (logCoordinate ϑ (total k))
  let Q := reserveRestScreen (restShape k)
  have hr : SpinScreened (restShape k) r := by
    change SpinScreened (restShape k) (restWave ϑ (total k).2 (restShape k) u (logCoordinate ϑ (total k)))
    apply restWave_screen ϑ _ (restShape_leg_ne_zero hk) u
    rw [shellAt_logCoordinate_restShape ϑ k (future_total_of_massShell hk)]
    exact hu
  have he : radialReconstruct k r = radialReconstruct k a :=
    (radialReconstruct_restWave_at_total ϑ hk u hu).trans ha
  have hT : transport (boostTo (total k)) (restShape k) r =
      transport (boostTo (total k)) (restShape k) a := by
    funext i
    exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (halfDensity_total_pos hk).ne')).mp (congrFun he i)
  have hQ : Q.starProjection (WithLp.toLp 2 a) = WithLp.toLp 2 r := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (show WithLp.toLp 2 r ∈ Q from hr)
    intro w hw
    let b := WithLp.ofLp w
    have hb : SpinScreened (restShape k) b := hw
    let B := pairBoost (total k) (future_total_of_massShell hk)
    have hp (i : Fin n) := restShape_leg_ne_zero hk i
    have h₁ := transport_lorentz_pair B hp a hb
    have h₂ := transport_lorentz_pair B hp r hb
    change transport B.L (restShape k) r = transport B.L (restShape k) a at hT
    rw [hT] at h₂
    simp only [inner_sub_left, PiLp.inner_apply, RCLike.inner_apply']
    change (∑ i, conj (a i) * b i) - (∑ i, conj (r i) * b i) = 0
    rw [← h₁, ← h₂, sub_self]
  exact congrArg WithLp.ofLp hQ.symm

private theorem reserveScreenedColumn_smul (q : Shell n) (b : Spins n → ℂ) (d : ℂ) :
    reserveScreenedColumn q (d • b) = d • reserveScreenedColumn q b := by
  unfold reserveScreenedColumn
  change WithLp.ofLp ((reserveRestScreen q).starProjection (d • WithLp.toLp 2 b)) = _
  rw [map_smul]
  rfl

/-- A vector in the exact range has the common radial waveform in the canonical
rest coordinates. The coefficient is independent of log mass. -/
theorem reserveRestFactor (x : Realized c) (p : Profile c M ϑ j)
    {shapes : Space3 → Set (Shell (2+n))} {v : x.H.E} (hv : tensorRange x p shapes v) :
    ∃ b : Space3 × Shell (2+n) → Spins (2+n) → ℂ,
      ∀ᵐ z ∂occupationLogMassProduct n, ∀ i, occupationFockRestLp c ϑ x.F n i v z =
        (p.value z.1.1 z.2 : ℂ) * b z.1 i := by
  obtain ⟨_, s, _, hs⟩ := hv
  refine ⟨fun z => reserveScreenedColumn z.2 (s z.1 z.2), ?_⟩
  let g := invariant c (x.F.wave (2+n) v)
  let k := occupationLogMassShell ϑ (n := n)
  have hm : ∀ᵐ z ∂occupationLogMassProduct n, massShell (k z) := by
    apply (quasiMeasurePreserving_occupationLogMassShell ϑ n).ae
    exact (ae_shell_massShell c (n := 2+n) (by omega)).filter_mono
      (withDensity_absolutelyContinuous (volume : Measure (Shell (2+n)))
        (fun p => ENNReal.ofReal (onShell p))).ae_le
  have hr := ae_all_iff.2 (fun i : Spins (2+n) => occupationFockRestLp_ae c ϑ x.F n i v)
  filter_upwards [hr, hm, reserve_ae_chart c ϑ n hs,
    reserve_ae_chart c ϑ n (x.F.valid (2+n) v).2.2, ae_occupationLogMassProduct_restTotal n]
      with z hz hk hw hsc hq i
  have hc : occupationLogMassCoordinates ϑ (k z) = z := occupationLogMassCoordinates_shell ϑ z hq
  have hscreen : SpinScreened (k z) (g (k z)) := by
    apply spinScreened_const_mul
    exact (spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp (fun l b => hsc b l)
  let d : ℂ := p.value (total (k z)).2 (logCoordinate ϑ (total (k z)))
  have hg : g (k z) = radialReconstruct (k z)
      (d • s (total (k z)).2 (restShape (k z))) := by
    have hj : 0 < jac c (k z) := by
      unfold jac
      refine Finset.prod_pos fun l _ => Real.sqrt_pos.2 ?_
      exact div_pos (mul_pos (by positivity) (norm_pos_iff.mpr (hk.1 l))) (pow_pos c.quantum _)
    funext l
    have h := congrFun hw l
    change x.F.wave (2+n) v (c.hbar⁻¹ • k z) l =
      cartesian c (transportedProfile p s) (c.hbar⁻¹ • k z) l at h
    simp only [cartesian, smul_inv_smul₀ c.quantum.ne'] at h
    change (jac c (k z) : ℂ) * x.F.wave (2+n) v (c.hbar⁻¹ • k z) l = _
    rw [h, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')]
    simp only [transportedProfile, ite_eq_left hk, radialReconstruct]
    exact congrArg (fun b : ℂ => b / (halfDensity (2+n) (invariantMass (total (k z))) (total (k z)).1 : ℂ))
      (transport_const_mul (boostTo (total (k z))) (restShape (k z)) d
        (s (total (k z)).2 (restShape (k z))) l).symm
  have hrest := reserve_restColumn_project (ϑ := ϑ) hk g hscreen _ hg
  rw [reserveScreenedColumn_smul] at hrest
  have h := congrFun hrest i
  change restWave ϑ (occupationLogMassCoordinates ϑ (k z)).1.1
      (occupationLogMassCoordinates ϑ (k z)).1.2 g (occupationLogMassCoordinates ϑ (k z)).2 i =
    (p.value (occupationLogMassCoordinates ϑ (k z)).1.1 (occupationLogMassCoordinates ϑ (k z)).2 : ℂ) *
      reserveScreenedColumn (occupationLogMassCoordinates ϑ (k z)).1.2
        (s (occupationLogMassCoordinates ϑ (k z)).1.1 (occupationLogMassCoordinates ϑ (k z)).1.2) i at h
  rw [hc] at h
  exact (hz i).trans h

end QG.Scalar.Scattering
