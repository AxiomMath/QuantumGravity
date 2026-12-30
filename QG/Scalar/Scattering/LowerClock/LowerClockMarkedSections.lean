import QG.Scalar.Scattering.LowerClock.LowerClockMarkedBlock
import QG.Scalar.Scattering.Collision.Generators.LiftSymmetry

/-! Active radial sections for both orientations of the two marked band laws. -/

noncomputable section

set_option maxHeartbeats 500000

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical ActiveBands LogMass

variable {c : Constants} {x : Realized c}

open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private invariant_cartesian_of_massShell from QG.Scalar.Scattering.Delay.ActiveRadialPairing
open private measurable_lowerClock_weightedMark from QG.Scalar.Scattering.LowerClock.LowerClockBandMeasurable

private theorem markedJointIntegrable (p : Packets x) {n : ℕ}
    (K : KernelRS 2 3) {D R : ℝ}
    (hK : ∀ i j, MarkedCartesianBound c (fun z => K z.1 z.2 i j) D R)
    (U : Shell n → Sector 2) (V : Shell n → Sector 3)
    (hU : ∀ i, MemLp (fun z : Shell n × Shell 2 => cartesian c (U z.1) z.2 i) 2
      ((volume : Measure (Shell n)).prod volume))
    (hV : ∀ j, MemLp (fun z : Shell n × Shell 3 => cartesian c (V z.1) z.2 j) 2
      ((volume : Measure (Shell n)).prod volume))
    (hcut : ∀ i j, ∀ᵐ z : Shell n × (Shell 2 × Shell 3)
      ∂(volume : Measure (Shell n)).prod (conservingMeasure 2 3),
        D < (total z.2.1).1 → cartesian c (U z.1) (c.hbar⁻¹ • z.2.1) i = 0 ∨
          cartesian c (V z.1) (c.hbar⁻¹ • z.2.2) j = 0) :
    Integrable (fun z : Shell n × (Shell 2 × Shell 3) => contraction K (U z.1) (V z.1) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 2 3)) := by
  have hp : p.measure 2 3 = conservingMeasure 2 3 :=
    conservation_unique (p.coarea 2 3 (by decide) (by decide)) (conservingMeasure_spec 2 3)
  let : SigmaFinite (conservingMeasure 2 3) := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  let ν := (volume : Measure (Shell n))
  have hs := (Measure.quasiMeasurePreserving_snd
    (μ := ν) (ν := conservingMeasure 2 3)).ae (conservingMeasure_spec 2 3).1
  rw [hp]
  unfold contraction
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  have hi := (hK i j n (fun z => cartesian c (U z.1) z.2 i)
    (fun z => cartesian c (V z.1) z.2 j) (hU i) (hV j) (hcut i j)).1
  apply hi.congr
  filter_upwards [hs] with z hz
  have hu := congrFun (invariant_cartesian_of_massShell (c := c) (U z.1) hz.1) i
  have hv := congrFun (invariant_cartesian_of_massShell (c := c) (V z.1) hz.2.1) j
  simp only [invariant] at hu hv
  change conj ((jac c z.2.2 : ℂ) * cartesian c (V z.1) (c.hbar⁻¹ • z.2.2) j) *
    K z.2.1 z.2.2 i j * ((jac c z.2.1 : ℂ) * cartesian c (U z.1) (c.hbar⁻¹ • z.2.1) i) = _
  rw [hu, hv]

private theorem cartesian_spectator_eq {r n : ℕ} (u : x.H.E) (b : Spins n) :
    ∀ᵐ z : Shell n × Shell r ∂(volume : Measure (Shell n)).prod volume,
      cartesian c (spectator x u z.1 b) z.2 =
        fun i => x.F.wave (r+n) u (Fin.append z.2 z.1) (Fin.append i b) := by
  have hs := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure (Shell n))) (ν := (volume : Measure (Shell r)))).ae
      (ae_shell_leg_ne_zero r)
  filter_upwards [hs] with z hz
  have hj : 0 < jac c (c.hbar • z.2) := jac_pos_of_legs c
    (fun j => smul_ne_zero c.quantum.ne' (hz j))
  funext i
  simp only [cartesian, spectator, invariant, inv_smul_smul₀ c.quantum.ne']
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hj.ne')

private theorem markedActiveIntegrals (p : Packets x) (ϑ : Cutoff) {w : Option ℝ}
    (hw : WidthValid w) {n : ℕ} (K : KernelRS 2 3) {D R : ℝ}
    (hK : ∀ i j, MarkedCartesianBound c (fun z => K z.1 z.2 i j) D R)
    (u v : x.H.E) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) (b : Spins n) :
    let ρ := (volume : Measure (Shell n)).prod (p.measure 2 3)
    Integrable (fun z : Shell n × (Shell 2 × Shell 3) => contraction K
      (spectator x u z.1 b) (transform ϑ w (spectator x v z.1 b)) z.2) ρ ∧
    Integrable (fun z : Shell n × (Shell 2 × Shell 3) => contraction K
      (transform ϑ w (spectator x u z.1 b)) (spectator x v z.1 b) z.2) ρ := by
  intro ρ
  let ν := (volume : Measure (Shell n))
  let μ := conservingMeasure 2 3
  let : SigmaFinite μ := conservation_sigmaFinite (conservingMeasure_spec 2 3)
  have hc := conservingMeasure_spec 2 3
  obtain ⟨hl, hr⟩ := ae_shell_projections hc (local_marginals hc)
  let hnu := (MeasurePreserving.id ν).quasiMeasurePreserving
  let hL := QuasiMeasurePreserving.prodMap hnu hl
  let hR := QuasiMeasurePreserving.prodMap hnu hr
  let hLc := QuasiMeasurePreserving.prodMap hnu ((Measure.quasiMeasurePreserving_smul
    (volume : Measure (Shell 2)) (inv_ne_zero c.quantum.ne')).comp hl)
  let hRc := QuasiMeasurePreserving.prodMap hnu ((Measure.quasiMeasurePreserving_smul
    (volume : Measure (Shell 3)) (inv_ne_zero c.quantum.ne')).comp hr)
  have huLp (i : Spins 2) : MemLp
      (fun z : Shell n × Shell 2 => cartesian c (spectator x u z.1 b) z.2 i) 2 (ν.prod volume) :=
    (wave_append_cartesian_memLp u (Fin.append i b)).ae_eq
      ((cartesian_spectator_eq u b).mono fun z hz => (congrFun hz i).symm)
  have hvLp (j : Spins 3) : MemLp
      (fun z : Shell n × Shell 3 => cartesian c (spectator x v z.1 b) z.2 j) 2 (ν.prod volume) :=
    (wave_append_cartesian_memLp v (Fin.append j b)).ae_eq
      ((cartesian_spectator_eq v b).mono fun z hz => (congrFun hz j).symm)
  constructor
  · refine markedJointIntegrable (n := n) p K hK (fun k => spectator x u k b)
      (fun k => transform ϑ w (spectator x v k b)) huLp
      (memLp_spectator_radial_cartesian (x := x) ϑ hw 1 n v b) ?_
    intro i j
    filter_upwards [hLc.ae (cartesian_spectator_eq (r := 2) u b),
      hL.ae (wave_append_activeEnergy_support (r := 2) (n := n) u (Fin.append i b) hu)] with z he hz hD
    exact Or.inl ((congrFun he i).trans (hz hD))
  · refine markedJointIntegrable (n := n) p K hK (fun k => transform ϑ w (spectator x u k b))
      (fun k => spectator x v k b) (memLp_spectator_radial_cartesian (x := x) ϑ hw 0 n u b) hvLp ?_
    intro i j
    filter_upwards [hRc.ae (cartesian_spectator_eq (r := 3) v b),
      hR.ae (wave_append_activeEnergy_support (r := 3) (n := n) v (Fin.append j b) hv),
      (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ)).ae hc.1] with z he hz ht hD
    have hD' : D < (total z.2.2).1 := hD.trans_le (congrArg Prod.fst ht.2.2).le
    exact Or.inr ((congrFun he j).trans (hz hD'))

private theorem integrable_markedSwap (p : Packets x) {n : ℕ}
    (K : KernelRS 2 3) (u : Shell n → Sector 3) (v : Shell n → Sector 2)
    (hf : Integrable (fun z : Shell n × (Shell 2 × Shell 3) => contraction K (v z.1) (u z.1) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 2 3))) :
    Integrable (fun z : Shell n × (Shell 3 × Shell 2) =>
      contraction (fun q p j i => conj (K p q i j)) (u z.1) (v z.1) z.2)
      ((volume : Measure (Shell n)).prod (p.measure 3 2)) := by
  let ν := (volume : Measure (Shell n))
  have : SigmaFinite (p.measure 3 2) := conservation_sigmaFinite (p.coarea 3 2 (by decide) (by decide))
  have : SigmaFinite (p.measure 2 3) := conservation_sigmaFinite (p.coarea 2 3 (by decide) (by decide))
  have he : MeasurePreserving (Prod.map id Prod.swap : Shell n × (Shell 3 × Shell 2) → _)
      (ν.prod (p.measure 3 2)) (ν.prod (p.measure 2 3)) :=
    (MeasurePreserving.id ν).prod (conservation_swap_preserving
      (p.coarea 2 3 (by decide) (by decide)) (p.coarea 3 2 (by decide) (by decide)))
  have hg : Integrable (fun z : Shell n × (Shell 2 × Shell 3) =>
      conj (contraction K (v z.1) (u z.1) z.2)) (ν.prod (p.measure 2 3)) := by
    refine ⟨hf.aestronglyMeasurable.star, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
    simpa only [Complex.norm_conj] using (hasFiniteIntegral_iff_norm _).mp hf.hasFiniteIntegral
  refine (he.integrable_comp_of_integrable hg).congr (Eventually.of_forall fun z => ?_)
  exact (contraction_adjoint (M := K) (N := fun q p j i => conj (K p q i j))
    (fun _ _ _ _ => rfl) (v z.1) (u z.1) z.2.swap).symm

/-- The actual marked angular blocks have their two active radial section
domains on energy-cut columns, including their conjugate-transpose blocks. -/
theorem lowerClock_markedSections (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (ϑ : Cutoff) {w : Option ℝ} (hw : WidthValid w)
    {D : ℝ} (hD : D ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹))
    (o : Bool) (k n : ℕ) (u v : x.H.E) (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) :
    let K := weightedMark A c o (d.angular k)
    let Kstar : KernelRS 3 2 := fun q p j i => conj (K p q i j)
    RadialForms.Sections x (RadialForms.active p ϑ w K) (RadialForms.activeDomain p ϑ w K) n u v ∧
    RadialForms.Sections x (RadialForms.active p ϑ w Kstar)
      (RadialForms.activeDomain p ϑ w Kstar) n u v := by
  intro K Kstar
  obtain ⟨C, -, h⟩ := lowerClock_weightedMark_cartesian_contraction p d A hA hS
  let t := if o then D / c.mass else c.vertex * D
  let R := 3 * C * Real.sqrt (t ^ 5) / ((k : ℝ) + 1)^2
  have hbound (i : Spins 2) (j : Spins 3) :
      MarkedCartesianBound c (fun z => K z.1 z.2 i j) D R := h D hD o k i j
  have hmeas (i j) : Measurable (fun z : Shell 2 × Shell 3 => K z.1 z.2 i j) :=
    measurable_lowerClock_weightedMark d A c o k i j
  constructor
  · exact activeRadialSections_of_finiteIntegral p ϑ hw 0 1 n K hmeas u v
      (fun b => (markedActiveIntegrals p ϑ hw K hbound u v hu hv b).1.hasFiniteIntegral)
      (fun b => (markedActiveIntegrals p ϑ hw K hbound u v hu hv b).2.hasFiniteIntegral)
  · have hstar (j : Spins 3) (i : Spins 2) :
        Measurable (fun z : Shell 3 × Shell 2 => Kstar z.1 z.2 j i) := by
      let flip : Shell 3 × Shell 2 → Shell 2 × Shell 3 := Prod.swap
      let f : Shell 2 × Shell 3 → ℂ := fun z => K z.1 z.2 i j
      change Measurable (conj ∘ (f ∘ flip))
      have hf : Measurable f := hmeas i j
      have hflip : Measurable flip := measurable_swap
      exact Complex.continuous_conj.measurable.comp (hf.comp hflip)
    exact activeRadialSections_of_finiteIntegral p ϑ hw 1 0 n Kstar hstar u v
      (fun b => (integrable_markedSwap (n := n) p K (fun k => spectator x u k b)
        (fun k => transform ϑ w (spectator x v k b))
        (markedActiveIntegrals p ϑ hw K hbound v u hv hu b).2).hasFiniteIntegral)
      (fun b => (integrable_markedSwap (n := n) p K (fun k => transform ϑ w (spectator x u k b))
        (fun k => spectator x v k b)
        (markedActiveIntegrals p ϑ hw K hbound v u hv hu b).1).hasFiniteIntegral)

/-- The section domains specialize to the canonical band index and width
after the lower energy and occupation cut at both ends. -/
theorem lowerClock_cut_markedBand_sections (p : Packets x) (d : Data) (A : CollisionData)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (ϑ : Cutoff) {B : ℝ}
    (hB : B ∈ Ioo (0 : ℝ) (min (c.mass / 2) c.vertex⁻¹))
    (o : Bool) (k n N : ℕ) (u v : x.H.E) :
    let j := if o then 2*k+1 else (2*k+1)+1
    let w := some (width d j)
    let M := block d A c j
    let U := LowerClock.cut x B N u
    let V := LowerClock.cut x B N v
    RadialForms.Sections x (RadialForms.active p ϑ w (M 2 3))
      (RadialForms.activeDomain p ϑ w (M 2 3)) n U V ∧
    RadialForms.Sections x (RadialForms.active p ϑ w (M 3 2))
      (RadialForms.activeDomain p ϑ w (M 3 2)) n U V := by
  intro j w M U V
  have hw : WidthValid w := width_bounds d j
  have h := lowerClock_markedSections p d A hA hS ϑ hw hB o k n U V
    (LowerClock.cut_boundedEnergy x B N u) (LowerClock.cut_boundedEnergy x B N v)
  cases o
  · change RadialForms.Sections x (RadialForms.active p ϑ w (block d A c ((2*k+1)+1) 2 3))
        (RadialForms.activeDomain p ϑ w (block d A c ((2*k+1)+1) 2 3)) n U V ∧
      RadialForms.Sections x (RadialForms.active p ϑ w (block d A c ((2*k+1)+1) 3 2))
        (RadialForms.activeDomain p ϑ w (block d A c ((2*k+1)+1) 3 2)) n U V
    rw [block_other]
    exact h
  · change RadialForms.Sections x (RadialForms.active p ϑ w (block d A c (2*k+1) 2 3))
        (RadialForms.activeDomain p ϑ w (block d A c (2*k+1) 2 3)) n U V ∧
      RadialForms.Sections x (RadialForms.active p ϑ w (block d A c (2*k+1) 3 2))
        (RadialForms.activeDomain p ϑ w (block d A c (2*k+1) 3 2)) n U V
    rw [block_original]
    exact h

end QG.Scalar.Scattering
