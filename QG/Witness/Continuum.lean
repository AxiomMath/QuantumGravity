import QG.Witness.Assembly
import QG.Witness.Core
import QG.Witness.Placement

/-! Volume I · The two maps. Build the end and cut continua before choosing any
oscillators. The field map goes from the cut to physical coordinates, the spectral map from
physical to free coordinates. -/

noncomputable section
namespace QG.Witness
open ScalarModel Construction Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X]

/-- Put the actual PVM in new coordinates and use the maximal calculus. -/
def carriedPVM (U : Unitary H H) (A : ScalarModel.Spectral H X) : PVM H X where
  P s := carry U (A.P s)
  unit := by
    ext v
    rw [carryApply, A.unit, one_apply_eq_self, U.apply_symm_apply, one_apply_eq_self]
  symm s hs := by
    have h := A.symm s hs
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] at h ⊢
    rw [← carryAdj, h]
  inter s t hs ht := by
    rw [A.inter s t hs ht]
    exact ContinuousLinearMap.ext (carryMul U _ _)
  add s hs hd v := by
    simp only [carryApply]
    exact (A.add s hs hd (U.symm v)).map U U.continuous
  law v := A.law (U.symm v)
  finite v := A.finite _
  mass v s hs := by rw [A.mass _ _ hs, carryApply, U.norm_map]

theorem carried (U : Unitary H H) (A : ScalarModel.Spectral H X) :
    Transported A (carriedPVM U A).spectral U :=
  fun s _ v => (carryAt U (A.P s) v).symm

variable {c : Constants} {b : ElementaryBoundary c} {m : Identification b.H}

structure MapLaws (b : ElementaryBoundary c) (m : Identification b.H) : Prop where
  field : b.boundary.symmetry.equivariant m.field
  spectral : b.boundary.symmetry.equivariant m.spectral
  forward : GraphControl b.boundary.fock.energy (m.field.trans m.spectral)
  backward : GraphControl b.boundary.fock.energy (m.field.trans m.spectral).symm

def CutPowerCore (b : ElementaryBoundary c) : Prop :=
  PowerCore b.boundary.fock.energy (fun z => b.boundary.cut.W z b.boundary.fock.o)

namespace MapLaws

variable (h : MapLaws b m)

def energy (m : Identification b.H) : Spectrum b.H :=
  (carriedPVM m.spectral.symm b.boundary.fock.energy).spectral

def charge (m : Identification b.H) : ScalarModel.Spectral b.H Four :=
  (carriedPVM m.spectral.symm b.boundary.fock.charge).spectral

theorem energyTransport (m : Identification b.H) :
    Transported (energy (b := b) m) b.boundary.fock.energy m.spectral :=
  Spectral.transportSymm (carried m.spectral.symm _)

theorem chargeTransport (m : Identification b.H) :
    Transported (charge (b := b) m) b.boundary.fock.charge m.spectral :=
  Spectral.transportSymm (carried m.spectral.symm _)

def system : System Label b.H.E c.hbar where
  hbar_pos := c.quantum
  vacuum := b.boundary.fock.o
  normalized := b.free.normalized
  act
    | .disp z => conjugate m.field (b.boundary.cut.W z)
    | .wait t => conjugate m.spectral.symm (b.free.V (-t, 0))
  cancel l v := by
    cases l with
    | disp z =>
      change m.field (b.boundary.cut.W z (m.field.symm (m.field
        (b.boundary.cut.W (-z) (m.field.symm v))))) = v
      rw [m.field.symm_apply_apply, b.laws.inverse, m.field.apply_symm_apply]
    | wait t =>
      change m.spectral.symm (b.free.V (-t, 0) (m.spectral (m.spectral.symm
        (b.free.V (- -t, 0) (m.spectral v))))) = v
      rw [m.spectral.apply_symm_apply, b.free.groupLaw,
        show ((-t, 0) : Four) + (- -t, 0) = 0 by ext <;> simp, b.free.identity,
        m.spectral.symm_apply_apply]
  stationary t := by
    change m.spectral.symm (b.free.V (-t, 0) (m.spectral b.boundary.fock.o)) = _
    rw [h.spectral.1, b.free.stationary, m.spectral.symm_apply_eq, h.spectral.1]
  wait_add s t v := by
    simp only [conjugate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.apply_symm_apply, b.free.groupLaw, neg_add, Prod.mk_add_mk, add_zero]
  sigma := sigma
  weyl z w v := by
    simp only [conjugate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      b.laws.weyl, map_smul]

theorem wait (t : ℝ) (v : b.H.E) :
    h.system.act (.wait t) v = (energy (b := b) m).bounded (ScalarModel.forward c.hbar t) v := by
  apply m.spectral.injective
  rw [Spectral.transportBounded (energyTransport m) (forwardBB _ _)]
  exact (m.spectral.apply_symm_apply _).trans (b.free.time t _)

def dynamics : Dynamics b.H c.hbar where
  S := h.system
  energy := energy m
  positive := by
    apply ContinuousLinearMap.ext
    intro v
    change carry m.spectral.symm (b.boundary.fock.energy.P _) v = _
    rw [carryApply, b.free.positive, zero_apply, map_zero, zero_apply]
  zero := stationaryZero _ _ h.wait
  wait := h.wait
  field z := (carriedPVM m.field (b.laws.field z)).spectral
  stone z := by
    apply stoneOfGroup
    intro t v
    obtain ⟨v, rfl⟩ := m.field.surjective v
    exact (conjugate_apply m.field _ v).trans ((congrArg m.field (b.laws.spectral z t v)).trans
      (Spectral.transportBounded (carried _ _) (waveBB t) v))

private theorem irreducible : Irreducible h.dynamics := by
  intro A hA
  have comm (z : Label) (v : b.H.E) :
      carry m.field.symm A (b.boundary.cut.W z v) =
        b.boundary.cut.W z (carry m.field.symm A v) := by
    rw [carryApply, carryApply, LinearIsometryEquiv.symm_symm]
    have he := hA z (m.field v)
    change A (conjugate m.field (b.boundary.cut.W z) (m.field v)) =
      m.field (b.boundary.cut.W z (m.field.symm (A (m.field v)))) at he
    rw [conjugate_apply] at he
    rw [he, m.field.symm_apply_apply]
  obtain ⟨s, hs⟩ := b.laws.commutant _ comm
  refine ⟨s, fun v => ?_⟩
  have hv := hs (m.field.symm v)
  rw [carryAt] at hv
  exact m.field.symm.injective (hv.trans (map_smul m.field.symm s v).symm)

private theorem simple : h.dynamics.simple := by
  intro v hv
  have hg := (Spectral.transportGraph (energyTransport (b := b) m) freqMeas v 0).mp hv
  rw [map_zero] at hg
  obtain ⟨s, hs⟩ := b.free.unique _ hg
  refine ⟨s, m.spectral.injective ?_⟩
  change m.spectral v = m.spectral (s • b.boundary.fock.o)
  rw [map_smul, h.spectral.1, hs]

def continuum (hc : CutPowerCore b) : Continuum c.hbar where
  H := b.H
  D := h.dynamics
  skew := rfl
  zeroLabel v := by
    change m.field (b.boundary.cut.W 0 (m.field.symm v)) = v
    rw [b.laws.zero, m.field.apply_symm_apply]
  strong v := m.field.continuous.comp (b.laws.strong (m.field.symm v))
  irreducible := h.irreducible
  generators z := by
    have hv := (Spectral.transportMem (carried m.field (b.laws.field z)) freqMeas _).mp
      (b.laws.vacuum z)
    rw [h.field.1] at hv
    exact hv
  simple := h.simple
  core := by
    refine physicalCore h.dynamics m.spectral (energyTransport m) b.free.positive ?_
      hc h.forward h.backward
    intro z
    change m.spectral (m.field (b.boundary.cut.W z (m.field.symm b.boundary.fock.o))) = _
    rw [m.field.symm_apply_eq.mpr h.field.1.symm]
    rfl
  charge := charge m
  future := by
    change carry m.spectral.symm (b.boundary.fock.charge.P coneᶜ) = 0
    rw [b.free.future]
    exact ContinuousLinearMap.ext fun v => by rw [carryApply, zero_apply, map_zero, zero_apply]
  energy s hs := congrArg (carry m.spectral.symm) (b.boundary.fock.totalEnergy s hs)
  V a := conjugate m.spectral.symm (b.free.V a)
  translates a v := by
    apply m.spectral.injective
    rw [Spectral.transportBounded (chargeTransport m) (charBB _ _)]
    exact (m.spectral.apply_symm_apply _).trans (b.free.spectral a _)
  groupLaw a a' v := by
    simp only [conjugate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.apply_symm_apply, b.free.groupLaw]
  stronglyContinuous v := m.spectral.symm.continuous.comp (b.free.strong (m.spectral v))
  time _ := rfl
  normal := globalConsistency _

/-- In the cut coordinates the physical energy is pulled back through
the composite B = Fₑ J. This is the continuum to supply to the fit. -/
def cutMaps (m : Identification H) : Identification H :=
  ⟨LinearIsometryEquiv.refl ℂ _, m.field.trans m.spectral⟩

include h in
theorem onCut : MapLaws b (cutMaps m) := by
  refine ⟨⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩, ?_,
    h.forward, h.backward⟩
  obtain ⟨jo, js, jm, jt, jr⟩ := h.field
  obtain ⟨so, ss, sm, st, sr⟩ := h.spectral
  exact ⟨(congrArg m.spectral jo).trans so,
    fun v => (congrArg m.spectral (js v)).trans (ss _),
    fun v => (congrArg m.spectral (jm v)).trans (sm _),
    fun a v => (congrArg m.spectral (jt a v)).trans (st a _),
    fun g hg v => (congrArg m.spectral (jr g hg v)).trans (sr g hg _)⟩

theorem cutIntertwines (hc : CutPowerCore b) :
    Intertwines (h.onCut.continuum hc) (h.continuum hc) m.field := by
  have endMap (a : Four) (v : b.H.E) :
      m.field ((h.onCut.continuum hc).V a v) = (h.continuum hc).V a (m.field v) :=
    m.field.apply_symm_apply (m.spectral.symm (b.free.V a (m.spectral (m.field v))))
  refine ⟨h.field.1, ?_, fun _ => endMap⟩
  rintro (z | t) v
  · exact (conjugate_apply m.field (b.boundary.cut.W z) v).symm
  · exact endMap (-t, 0) v

end MapLaws
end QG.Witness
