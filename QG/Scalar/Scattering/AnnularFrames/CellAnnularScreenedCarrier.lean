import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocitySpin
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin

/-! The onto spin-screened Bose identification over the weighted velocity carrier. -/

noncomputable section
open Filter MeasureTheory Function
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson Canonical.LogMass

open private transport_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private occupationTransport_add occupationTransport_smul
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin

variable {n : ℕ}

def velocityPacketPerm (σ : Equiv.Perm (Fin (2+n))) (z : OccupationVelocitySpace n) :
    OccupationVelocitySpace n := (z.1, (z.2.1, z.2.2 ∘ σ))

theorem velocityPacketPerm_measurePreserving (ϑ : Cutoff) (σ : Equiv.Perm (Fin (2+n))) :
    MeasurePreserving (velocityPacketPerm σ) (occupationVelocityProduct ϑ n)
      (occupationVelocityProduct ϑ n) := by
  exact (MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod
    (occupationFibreMeasure_perm_preserving n unitOccupationTotal_future σ))

private theorem occupationVelocityShell_perm (ϑ : Cutoff)
    (σ : Equiv.Perm (Fin (2+n))) (z : OccupationVelocitySpace n) :
    occupationVelocityShell ϑ (velocityPacketPerm σ z) = occupationVelocityShell ϑ z ∘ σ := by
  rw [occupationVelocityShell_formula, occupationVelocityShell_formula]
  rfl

abbrev VelocitySpinAmbient (ϑ : Cutoff) (n : ℕ) :=
  Lp (FixedTotalSpin n) 2 (occupationVelocityProduct ϑ n)

def VelocitySpinValid (ϑ : Cutoff) (p : OccupationVelocitySpace n → Shell (2+n))
    (f : VelocitySpinAmbient ϑ n) : Prop :=
  (∀ᵐ z ∂occupationVelocityProduct ϑ n, SpinScreened (p z) (f z).ofLp) ∧
  ∀ σ : Equiv.Perm (Fin (2+n)), ∀ᵐ z ∂occupationVelocityProduct ϑ n,
    ∀ i : Spins (2+n), (f (velocityPacketPerm σ z)).ofLp (i ∘ σ) = (f z).ofLp i

def velocitySpinSpace (ϑ : Cutoff) (p : OccupationVelocitySpace n → Shell (2+n)) :
    Submodule ℂ (VelocitySpinAmbient ϑ n) where
  carrier := {f | VelocitySpinValid ϑ p f}
  zero_mem' := by
    let hz := Lp.coeFn_zero (FixedTotalSpin n) 2 (occupationVelocityProduct ϑ n)
    constructor
    · filter_upwards [hz] with z hz
      rw [hz]
      intro l i
      exact screen_zero _
    · intro σ
      filter_upwards [hz, (velocityPacketPerm_measurePreserving ϑ σ).quasiMeasurePreserving.ae hz]
        with z ha hb
      rw [ha, hb]
      intro i
      rfl
  add_mem' {f g} hf hg := by
    let ha := Lp.coeFn_add f g
    constructor
    · filter_upwards [hf.1, hg.1, ha] with z h₁ h₂ h
      rw [h]
      intro l i
      exact screen_add (h₁ l i) (h₂ l i)
    · intro σ
      filter_upwards [hf.2 σ, hg.2 σ, ha,
        (velocityPacketPerm_measurePreserving ϑ σ).quasiMeasurePreserving.ae ha]
        with z h₁ h₂ h hσ
      rw [h, hσ]
      intro i
      change (f (velocityPacketPerm σ z)).ofLp (i ∘ σ) + (g (velocityPacketPerm σ z)).ofLp (i ∘ σ) =
        (f z).ofLp i + (g z).ofLp i
      rw [h₁ i, h₂ i]
  smul_mem' c f hf := by
    let ha := Lp.coeFn_smul c f
    constructor
    · filter_upwards [hf.1, ha] with z h₁ h
      rw [h]
      intro l i
      exact screen_smul c (h₁ l i)
    · intro σ
      filter_upwards [hf.2 σ, ha,
        (velocityPacketPerm_measurePreserving ϑ σ).quasiMeasurePreserving.ae ha]
        with z h₁ h hσ
      rw [h, hσ]
      intro i
      change c * (f (velocityPacketPerm σ z)).ofLp (i ∘ σ) = c * (f z).ofLp i
      rw [h₁ i]

abbrev VelocityLabSpin (ϑ : Cutoff) (n : ℕ) :=
  velocitySpinSpace ϑ (occupationVelocityShell ϑ (n := n))

abbrev VelocityRestSpin (ϑ : Cutoff) (n : ℕ) :=
  velocitySpinSpace ϑ (fun z : OccupationVelocitySpace n => z.2.2)

private theorem ae_velocityRestLeg_ne_zero (ϑ : Cutoff) (n : ℕ) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n, ∀ i, z.2.2 i ≠ 0 := by
  have h := (ae_occupationRestMeasure_massShell n).mono fun p hp => hp.1
  have h' : ∀ᵐ r ∂Canonical.CellFrame.velocityMeasure.prod (occupationRestMeasure n),
      ∀ i, r.2 i ≠ 0 := Measure.quasiMeasurePreserving_snd.ae h
  exact Measure.quasiMeasurePreserving_snd.ae h'

private theorem ae_velocityLabLeg_ne_zero (ϑ : Cutoff) (n : ℕ) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n, ∀ i, occupationVelocityShell ϑ z i ≠ 0 := by
  filter_upwards [ae_velocityRestLeg_ne_zero ϑ n] with z hz i
  rw [occupationVelocityShell_eq_momentumMap]
  exact momentum_ne_zero _ (smul_ne_zero (massAt_pos ϑ z.1).ne' (hz i))

private theorem transport_memLp {ϑ : Cutoff} {f : VelocitySpinAmbient ϑ n}
    {g : OccupationVelocitySpace n → FixedTotalSpin n} (hg : Measurable g)
    (hnorm : ∀ᵐ z ∂occupationVelocityProduct ϑ n, ‖g z‖ = ‖f z‖) :
    MemLp g 2 (occupationVelocityProduct ϑ n) := by
  rw [memLp_iff, eLpNorm_congr_norm_ae hg.aestronglyMeasurable (Lp.aestronglyMeasurable f) hnorm]
  exact (Lp.memLp f).eLpNorm_lt_top

private theorem transport_norm {ϑ : Cutoff} {f : VelocitySpinAmbient ϑ n}
    {g : OccupationVelocitySpace n → FixedTotalSpin n} (hg : MemLp g 2 (occupationVelocityProduct ϑ n))
    (hnorm : ∀ᵐ z ∂occupationVelocityProduct ϑ n, ‖g z‖ = ‖f z‖) :
    ‖hg.toLp g‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [MemLp.coeFn_toLp hg, hnorm] with z hz h
  exact (congrArg norm hz).trans h

private theorem norm_velocitySpinToRest_ae (ϑ : Cutoff) (f : VelocityLabSpin ϑ n) :
    ∀ᵐ z ∂occupationVelocityProduct ϑ n, ‖velocitySpinToRest ϑ z (f.val z)‖ = ‖f.val z‖ := by
  filter_upwards [ae_velocityLabLeg_ne_zero ϑ n, f.prop.1] with z hz hs
  exact norm_velocitySpinToRest ϑ z hz hs

private theorem memLp_velocitySpinToRest (ϑ : Cutoff) (f : VelocityLabSpin ϑ n) :
    MemLp (fun z => velocitySpinToRest ϑ z (f.val z)) 2 (occupationVelocityProduct ϑ n) :=
  transport_memLp (measurable_velocitySpinToRest ϑ (Lp.stronglyMeasurable f.val).measurable)
    (norm_velocitySpinToRest_ae ϑ f)

private def velocitySpinRestClass (ϑ : Cutoff) (f : VelocityLabSpin ϑ n) :
    VelocityRestSpin ϑ n := by
  let g z := velocitySpinToRest ϑ z (f.val z)
  let hg := memLp_velocitySpinToRest ϑ f
  let G := hg.toLp g
  have he : ⇑G =ᵐ[occupationVelocityProduct ϑ n] g := MemLp.coeFn_toLp hg
  refine ⟨G, ?_⟩
  constructor
  · filter_upwards [he, ae_velocityLabLeg_ne_zero ϑ n, f.prop.1] with z hz hp hf
    rw [hz]
    exact velocitySpinToRest_screen ϑ z hp hf
  · intro σ
    filter_upwards [he, (velocityPacketPerm_measurePreserving ϑ σ).quasiMeasurePreserving.ae he,
      f.prop.2 σ] with z hz hσ hf i
    rw [hz, hσ]
    let B := rotationlessBoost z.2.1
    change transport B.L.symm (occupationVelocityShell ϑ (velocityPacketPerm σ z))
        (f.val (velocityPacketPerm σ z)).ofLp (i ∘ σ) =
      transport B.L.symm (occupationVelocityShell ϑ z) (f.val z).ofLp i
    rw [occupationVelocityShell_perm, transport_perm, funext hf]

private theorem memLp_velocitySpinToLab (ϑ : Cutoff) (f : VelocityRestSpin ϑ n) :
    MemLp (fun z => velocitySpinToLab z (f.val z)) 2 (occupationVelocityProduct ϑ n) := by
  refine transport_memLp
    (measurable_velocitySpinToLab (Lp.stronglyMeasurable f.val).measurable) (f := f.val) ?_
  filter_upwards [ae_velocityRestLeg_ne_zero ϑ n, f.prop.1] with z hz hs
  exact norm_velocitySpinToLab z hz hs

private def velocitySpinLabClass (ϑ : Cutoff) (f : VelocityRestSpin ϑ n) :
    VelocityLabSpin ϑ n := by
  let g z := velocitySpinToLab z (f.val z)
  let hg := memLp_velocitySpinToLab ϑ f
  let G := hg.toLp g
  have he : ⇑G =ᵐ[occupationVelocityProduct ϑ n] g := MemLp.coeFn_toLp hg
  refine ⟨G, ?_⟩
  constructor
  · filter_upwards [he, ae_velocityRestLeg_ne_zero ϑ n, f.prop.1] with z hz hq hf
    rw [hz]
    exact velocitySpinToLab_screen ϑ z hq hf
  · intro σ
    filter_upwards [he, (velocityPacketPerm_measurePreserving ϑ σ).quasiMeasurePreserving.ae he,
      f.prop.2 σ] with z hz hσ hf i
    rw [hz, hσ]
    let B := rotationlessBoost z.2.1
    change transport B.L (z.2.2 ∘ σ) (f.val (velocityPacketPerm σ z)).ofLp (i ∘ σ) =
      transport B.L z.2.2 (f.val z).ofLp i
    rw [transport_perm, funext hf]

private theorem ae_velocitySpinRestClass (ϑ : Cutoff) (f : VelocityLabSpin ϑ n) :
    ⇑(velocitySpinRestClass ϑ f).val =ᵐ[occupationVelocityProduct ϑ n]
      fun z => velocitySpinToRest ϑ z (f.val z) :=
  MemLp.coeFn_toLp (memLp_velocitySpinToRest ϑ f)

private theorem ae_velocitySpinLabClass (ϑ : Cutoff) (f : VelocityRestSpin ϑ n) :
    ⇑(velocitySpinLabClass ϑ f).val =ᵐ[occupationVelocityProduct ϑ n]
      fun z => velocitySpinToLab z (f.val z) :=
  MemLp.coeFn_toLp (memLp_velocitySpinToLab ϑ f)

private def velocitySpinRestIsometry (ϑ : Cutoff) :
    VelocityLabSpin ϑ n →ₗᵢ[ℂ] VelocityRestSpin ϑ n where
  toFun := velocitySpinRestClass ϑ
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_velocitySpinRestClass ϑ (f + g), ae_velocitySpinRestClass ϑ f,
      ae_velocitySpinRestClass ϑ g, Lp.coeFn_add f.val g.val,
      Lp.coeFn_add (velocitySpinRestClass ϑ f).val (velocitySpinRestClass ϑ g).val]
      with z hfg hf hg hj hi
    change (velocitySpinRestClass ϑ (f + g)).val z =
      ((velocitySpinRestClass ϑ f).val + (velocitySpinRestClass ϑ g).val) z
    rw [hfg, hi, Pi.add_apply, hf, hg]
    change velocitySpinToRest ϑ z ((f.val + g.val) z) = _
    rw [hj, Pi.add_apply]
    let B := inverseBoost (rotationlessBoost z.2.1)
    change WithLp.toLp 2 (transport B.L (occupationVelocityShell ϑ z) (f.val z + g.val z).ofLp) = _
    rw [WithLp.ofLp_add, occupationTransport_add B, WithLp.toLp_add]
    rfl
  map_smul' a f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_velocitySpinRestClass ϑ (a • f), ae_velocitySpinRestClass ϑ f,
      Lp.coeFn_smul a f.val, Lp.coeFn_smul a (velocitySpinRestClass ϑ f).val]
      with z haf hf hj hi
    change (velocitySpinRestClass ϑ (a • f)).val z = (a • (velocitySpinRestClass ϑ f).val) z
    rw [haf, hi, Pi.smul_apply, hf]
    change velocitySpinToRest ϑ z ((a • f.val) z) = _
    rw [hj, Pi.smul_apply]
    let B := inverseBoost (rotationlessBoost z.2.1)
    change WithLp.toLp 2 (transport B.L (occupationVelocityShell ϑ z) (a • f.val z).ofLp) = _
    rw [WithLp.ofLp_smul, occupationTransport_smul B, WithLp.toLp_smul]
    rfl
  norm_map' f := by
    change ‖(velocitySpinRestClass ϑ f).val‖ = ‖f.val‖
    exact transport_norm (memLp_velocitySpinToRest ϑ f) (norm_velocitySpinToRest_ae ϑ f)

/-- The inverse rest spin transport is onto the product submodule with both
the unit-rest screen and the original Bose permutations imposed. -/
def velocityScreenedSpin (ϑ : Cutoff) (n : ℕ) :
    VelocityLabSpin ϑ n ≃ₗᵢ[ℂ] VelocityRestSpin ϑ n := by
  apply LinearIsometryEquiv.ofSurjective (velocitySpinRestIsometry ϑ)
  intro f
  refine ⟨velocitySpinLabClass ϑ f, ?_⟩
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ae_velocitySpinRestClass ϑ (velocitySpinLabClass ϑ f),
    ae_velocitySpinLabClass ϑ f, ae_velocityRestLeg_ne_zero ϑ n, f.prop.1]
    with z hz hq hp hs
  change (velocitySpinRestClass ϑ (velocitySpinLabClass ϑ f)).val z = f.val z
  rw [hz, hq, velocitySpinToRest_toLab ϑ z hp hs]

theorem ae_velocityScreenedSpin (ϑ : Cutoff) (f : VelocityLabSpin ϑ n) :
    ⇑(velocityScreenedSpin ϑ n f).val =ᵐ[occupationVelocityProduct ϑ n]
      fun z => velocitySpinToRest ϑ z (f.val z) :=
  ae_velocitySpinRestClass ϑ f

theorem ae_velocityScreenedSpin_symm (ϑ : Cutoff) (f : VelocityRestSpin ϑ n) :
    ⇑((velocityScreenedSpin ϑ n).symm f).val =ᵐ[occupationVelocityProduct ϑ n]
      fun z => velocitySpinToLab z (f.val z) := by
  have he : (velocityScreenedSpin ϑ n).symm f = velocitySpinLabClass ϑ f := by
    apply (velocityScreenedSpin ϑ n).injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ae_velocityScreenedSpin ϑ (velocitySpinLabClass ϑ f),
      ae_velocitySpinLabClass ϑ f, ae_velocityRestLeg_ne_zero ϑ n, f.prop.1]
      with z hz hq hp hs
    rw [hz, hq, velocitySpinToRest_toLab ϑ z hp hs]
  rw [he]
  exact ae_velocitySpinLabClass ϑ f

end QG.Scalar.Scattering.AnnularFrame
