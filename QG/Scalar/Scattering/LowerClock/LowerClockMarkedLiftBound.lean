import QG.Scalar.Scattering.LowerClock.LowerClockActiveAdjoint

/-! Uniform lifted estimates for both marked orientations on the lower gate. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private cartesian_spectator_eq from QG.Scalar.Scattering.LowerClock.LowerClockMarkedSections
open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing

private theorem lowerClock_markedJoint_bound (p : Packets x) {n : ℕ}
    (K : KernelRS 2 3) {D R U V : ℝ} (hR : 0 ≤ R)
    (hU : 0 ≤ U)
    (hK : ∀ i j, MarkedCartesianBound c (fun z => K z.1 z.2 i j) D R)
    (F : Shell n → Sector 2) (G : Shell n → Sector 3)
    (hF : ∀ i, MemLp (fun z : Shell n × Shell 2 => cartesian c (F z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hG : ∀ j, MemLp (fun z : Shell n × Shell 3 => cartesian c (G z.1) z.2 j) 2
      ((volume : Measure (Shell n)).prod volume))
    (hFU : ∀ i, Real.sqrt (∫ z : Shell n × Shell 2, ‖cartesian c (F z.1) z.2 i‖^2
      ∂(volume : Measure (Shell n)).prod volume) ≤ U)
    (hGV : ∀ j, Real.sqrt (∫ z : Shell n × Shell 3, ‖cartesian c (G z.1) z.2 j‖^2
      ∂(volume : Measure (Shell n)).prod volume) ≤ V)
    (hcut : ∀ i j, ∀ᵐ z : Shell n × (Shell 2 × Shell 3)
      ∂(volume : Measure (Shell n)).prod (conservingMeasure 2 3),
        D < (total z.2.1).1 → cartesian c (F z.1) (c.hbar⁻¹ • z.2.1) i = 0 ∨
          cartesian c (G z.1) (c.hbar⁻¹ • z.2.2) j = 0) :
    let ρ := (volume : Measure (Shell n)).prod (p.measure 2 3)
    let J (z : Shell n × (Shell 2 × Shell 3)) := contraction K (F z.1) (G z.1) z.2
    Integrable J ρ ∧ (∫ z, ‖J z‖ ∂ρ) ≤
      (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3) * (R * (U * V)) := by
  intro ρ J
  let ν := (volume : Measure (Shell n))
  have hp : p.measure 2 3 = conservingMeasure 2 3 :=
    conservation_unique (p.coarea 2 3 (by decide) (by decide)) (conservingMeasure_spec 2 3)
  let : SigmaFinite (p.measure 2 3) := conservation_sigmaFinite (p.coarea 2 3 (by decide) (by decide))
  have hμ := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := p.measure 2 3)).ae
    (p.coarea 2 3 (by decide) (by decide)).1
  apply lowerClock_joint_contraction_le p K F G (R * (U * V))
  intro i j
  have hi := hK i j n (fun z => cartesian c (F z.1) z.2 i)
    (fun z => cartesian c (G z.1) z.2 j) (hF i) (hG j) (hcut i j)
  simp only [← hp] at hi
  dsimp only at hi ⊢
  have hEq : (fun z : Shell n × (Shell 2 × Shell 3) =>
      conj (invariant c (cartesian c (G z.1)) z.2.2 j) * K z.2.1 z.2.2 i j *
        invariant c (cartesian c (F z.1)) z.2.1 i) =ᵐ[ρ]
      fun z => conj (G z.1 z.2.2 j) * K z.2.1 z.2.2 i j * F z.1 z.2.1 i := by
    filter_upwards [hμ] with z hz
    rw [invariant_cartesian_of_massShell (G z.1) hz.2.1, invariant_cartesian_of_massShell (F z.1) hz.1]
  refine ⟨hi.1.congr hEq, ?_⟩
  rw [← integral_congr_ae (hEq.mono fun _ hz => congrArg norm hz)]
  exact hi.2.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hFU i) (hGV j) (Real.sqrt_nonneg _) hU) hR)

theorem lowerClock_markedLift_gated_bound
    (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2)
    (ϑ : Cutoff) {B : ℝ} (hB : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹)) :
    ∃ C ≥ (0 : ℝ), ∀ (o : Bool) (k n N : ℕ) (u v : x.H.E)
      (w : Option ℝ), WidthValid w →
      let D := gateActiveCap c B n
      let t := if o then D / c.mass else c.vertex * D
      let K := weightedMark A c o (d.angular k)
      let L : KernelRS 3 2 := fun q p j i => conj (K p q i j)
      let U := LowerClock.cut x B N u
      let V := LowerClock.cut x B N v
      let Q := C * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
        (Real.sqrt (t^5) / ((k : ℝ)+1)^2) * ‖U‖ * ‖V‖
      ‖RadialForms.lifted x (RadialForms.active p ϑ w K) n U V‖ ≤ Q ∧
      ‖RadialForms.lifted x (RadialForms.active p ϑ w L) n U V‖ ≤ Q := by
  obtain ⟨C, hC, hmark⟩ := lowerClock_weightedMark_cartesian_contraction p d A hA hS
  let F := (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3) * (3 * C) *
    occupationRadialBound ϑ / 2
  refine ⟨F, by dsimp only [F]; positivity [occupationRadialBound_nonneg ϑ], ?_⟩
  intro o k n N u v w hw D t K L U V Q
  have hD : D ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹) :=
    ⟨gateActiveCap_pos hB.1 n, lt_of_le_of_lt (gateActiveCap_le n) hB.2⟩
  let R := 3 * C * Real.sqrt (t^5) / ((k : ℝ)+1)^2
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hbound (i : Spins 2) (j : Spins 3) :
      MarkedCartesianBound c (fun z => K z.1 z.2 i j) D R := hmark D hD o k i j
  have hmain (u₀ v₀ : x.H.E) :
      let U₀ := LowerClock.cut x B N u₀
      let V₀ := LowerClock.cut x B N v₀
      ‖RadialForms.lifted x (RadialForms.active p ϑ w K) n U₀ V₀‖ ≤
        F * RadialForms.coefficient 2 3 n * (Fintype.card (Spins n) : ℝ) *
          (Real.sqrt (t^5) / ((k : ℝ)+1)^2) * ‖U₀‖ * ‖V₀‖ := by
    intro U₀ V₀
    let ν := (volume : Measure (Shell n))
    let μ := conservingMeasure 2 3
    let : SigmaFinite μ := conservation_sigmaFinite (conservingMeasure_spec 2 3)
    have hc := conservingMeasure_spec 2 3
    obtain ⟨hl, hr⟩ := ae_shell_projections hc (local_marginals hc)
    let hnu := (MeasurePreserving.id ν).quasiMeasurePreserving
    let hL := QuasiMeasurePreserving.prodMap hnu hl
    let hR' := QuasiMeasurePreserving.prodMap hnu hr
    let hLc := QuasiMeasurePreserving.prodMap hnu ((Measure.quasiMeasurePreserving_smul
      (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hl)
    let hRc := QuasiMeasurePreserving.prodMap hnu ((Measure.quasiMeasurePreserving_smul
      (volume : Measure (Shell 3)) (inv_ne_zero c.quantum.ne')).comp hr)
    have hraw {r : ℕ} (u : x.H.E) (b : Spins n) (i : Spins r) : MemLp
        (fun z : Shell n × Shell r => cartesian c (spectator x u z.1 b) z.2 i) 2 (ν.prod volume) :=
      (wave_append_cartesian_memLp u (Fin.append i b)).ae_eq
        ((cartesian_spectator_eq u b).mono fun z hz => (congrFun hz i).symm)
    let L₁ := occupationRadialBound ϑ * ‖U₀‖
    let L₂ := occupationRadialBound ϑ * ‖V₀‖
    have hL₁ : 0 ≤ L₁ := mul_nonneg (occupationRadialBound_nonneg ϑ) (norm_nonneg _)
    let E := (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3) * (R * (‖U₀‖ * L₂))
    have h := lowerClock_norm_lifted_of_joint_bounds p (r := 2) (s := 3) (n := n)
      (by decide) (by decide) ϑ w K U₀ V₀ E (fun b => by
        constructor
        · refine lowerClock_markedJoint_bound p K hR (norm_nonneg _) hbound
            (fun k => spectator x U₀ k b) (fun k => transform ϑ w (spectator x V₀ k b))
            (hraw U₀ b) (memLp_spectator_radial_cartesian ϑ hw 1 n V₀ b)
            (lowerClock_rawSpectator_sqrtIntegral_le U₀ b)
            (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw 1 n V₀ b) ?_
          intro i j
          filter_upwards [hLc.ae (cartesian_spectator_eq (r := 2) U₀ b),
            hL.ae (cut_append_activeEnergy_support (by decide : 2 ≤ 2) B N u₀ (Fin.append i b))] with z he hz hD
          exact Or.inl ((congrFun he i).trans (hz hD))
        · have he : E = (Fintype.card (Spins 2) : ℝ) * Fintype.card (Spins 3) *
              (R * (L₁ * ‖V₀‖)) := by dsimp only [E, L₁, L₂]; ring
          rw [he]
          refine lowerClock_markedJoint_bound p K hR hL₁ hbound
            (fun k => transform ϑ w (spectator x U₀ k b)) (fun k => spectator x V₀ k b)
            (memLp_spectator_radial_cartesian ϑ hw 0 n U₀ b) (hraw V₀ b)
            (lowerClock_radialSpectator_sqrtIntegral_le ϑ hw 0 n U₀ b)
            (lowerClock_rawSpectator_sqrtIntegral_le V₀ b) ?_
          intro i j
          filter_upwards [hRc.ae (cartesian_spectator_eq (r := 3) V₀ b),
            hR'.ae (cut_append_activeEnergy_support (by decide : 2 ≤ 3) B N v₀ (Fin.append j b)),
            (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hc.1] with z he hz ht hD
          have hD' : D < (total z.2.2).1 := hD.trans_le (congrArg Prod.fst ht.2.2).le
          exact Or.inr ((congrFun he j).trans (hz hD')))
    refine h.trans_eq ?_
    dsimp only [E, L₂, R, F]
    ring
  refine ⟨hmain u v, ?_⟩
  rw [lowerClock_activeLift_swapped p (by decide) (by decide) ϑ w K L
    (Eventually.of_forall fun _ _ _ => rfl) n V U, norm_neg, Complex.norm_conj]
  exact (hmain v u).trans_eq (by dsimp only [Q, U, V]; ring)

end QG.Scalar.Scattering
