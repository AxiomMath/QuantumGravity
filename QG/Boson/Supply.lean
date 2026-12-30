import QG.Boson.Runs
import QG.Boson.Parity
import QG.Witness.Continuum

/-! Supply the boundary on the completed carrier. At prescribed maps the comparison of
smooth spaces uses both graph bounds on the composite. The construction of the elementary
boundary is unconditional. -/

noncomputable section
namespace QG.Boson
open ScalarModel Witness
open QG.Spectral (graphUnique transportSymm transportPower transportGraph)

def elementaryBoundary (c : Constants) : ElementaryBoundary c :=
  ⟨completedHilbert, boundary c, orbit c, laws c, inequivalent c⟩

theorem cutPowerCore (c : Constants) : CutPowerCore (elementaryBoundary c) := powerCore c

variable {H : Hilbert} {A B : Spectrum H} {U : Unitary H H}
  {ι : Type} [TopologicalSpace ι] {x : ι → H.E}

theorem SmoothFamily.transport (hx : SmoothFamily A x) (h : Transported A B U) :
    SmoothFamily B (U ∘ x) := by
  intro n
  obtain ⟨y,hy,hg⟩ := hx n
  exact ⟨_,U.continuous.comp hy,fun i => (transportPower h _ _ _).mp (hg i)⟩

theorem SmoothFamily.map_control (hx : SmoothFamily A x) (ha : A.nonnegative)
    (h : GraphControl A U) : SmoothFamily A (U ∘ x) := by
  apply smooth_of_bounds ha (U.continuous.comp hx.continuous)
  intro n
  obtain ⟨q,C,hq,_,hc⟩ := h n (Nat.cast_nonneg _)
  obtain ⟨y,hy,hg⟩ := hx.power ha hq
  refine ⟨_,hy.norm.const_mul C,fun i => ?_⟩
  obtain ⟨hm,he⟩ := hg i
  simpa only [he, Function.comp_apply] using hc ⟨x i,hm⟩

private theorem transport_core (h : Transported A B U) {u : Label → H.E}
    (hc : PowerCore B (U ∘ u)) : PowerCore A u := by
  intro p hp
  have mem (v : H.E) : v ∈ (A.power p).domain ↔ U v ∈ (B.power p).domain := by
    constructor
    · intro hv
      exact ((transportPower h p v _).mp ⟨hv,rfl⟩).choose
    · intro hv
      have hg := (transportPower (transportSymm h) p (U v) _).mp ⟨hv,rfl⟩
      rw [U.symm_apply_apply] at hg
      exact hg.choose
  have image (v : (A.power p).domain) :
      B.power p ⟨U v, (mem v).mp v.property⟩ = U (A.power p v) :=
    graphUnique ⟨_,rfl⟩ ((transportPower h p _ _).mp ⟨v.property,rfl⟩)
  obtain ⟨hm,hd⟩ := hc p hp
  refine ⟨fun z => (mem _).mpr (hm z), fun v ε hε => ?_⟩
  obtain ⟨⟨w,hw⟩,hs,he⟩ := hd ⟨U v,(mem v).mp v.property⟩ ε hε
  obtain ⟨w,rfl⟩ := U.surjective w
  let y : (A.power p).domain := ⟨w,(mem w).mpr hw⟩
  refine ⟨y,?_,?_⟩
  · let f := U.toLinearEquiv.toLinearMap
    rw [Set.range_comp] at hs
    change U w ∈ Submodule.span ℂ (f '' Set.range u) at hs
    rw [← Submodule.map_span] at hs
    obtain ⟨z,hz,hzw⟩ := Submodule.mem_map.mp hs
    change w ∈ Submodule.span ℂ (Set.range u)
    exact U.injective hzw ▸ hz
  · change ‖B.power p _ - B.power p ⟨U y, (mem y).mp y.property⟩‖ < ε at he
    rwa [image v, image y, ← map_sub, U.norm_map] at he

namespace Prescribed
variable {c : Constants} {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m)

theorem powerCore (hc : CutPowerCore b) : PowerCore h.dynamics.energy h.dynamics.displaced := by
  apply transport_core (MapLaws.energyTransport (b := b) m)
  have e : m.spectral ∘ h.dynamics.displaced =
      (m.field.trans m.spectral) ∘ (fun z => b.boundary.cut.W z b.boundary.fock.o) := by
    funext z
    change m.spectral (m.field (b.boundary.cut.W z (m.field.symm b.boundary.fock.o))) = _
    rw [m.field.symm_apply_eq.mpr h.field.1.symm]
    rfl
  rw [e]
  exact movePowerCore hc h.forward h.backward

theorem smooth {x : ι → b.H.E} :
    SmoothFamily h.dynamics.energy x ↔ SmoothFamily b.boundary.fock.energy (m.field.symm ∘ x) := by
  have ht := MapLaws.energyTransport (b := b) m
  constructor
  · intro hx
    have hs := (hx.transport ht).map_control b.free.positive h.backward
    change SmoothFamily _ (fun i => m.field.symm (m.spectral.symm (m.spectral (x i)))) at hs
    simp only [LinearIsometryEquiv.symm_apply_apply] at hs
    exact hs
  · intro hx
    have hs := (hx.map_control b.free.positive h.forward).transport (transportSymm ht)
    change SmoothFamily _ (fun i => m.spectral.symm
      (m.spectral (m.field (m.field.symm (x i))))) at hs
    simp only [LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply] at hs
    exact hs

theorem actions (a : SmoothActions b.continuum.D b.boundary.fock.energy) :
    SmoothActions h.dynamics h.dynamics.energy where
  nonnegative := h.dynamics.positive
  vacuum := by
    intro ι _
    apply (smooth h).mpr
    change SmoothFamily _ (fun _ => m.field.symm b.boundary.fock.o)
    rw [m.field.symm_apply_eq.mpr h.field.1.symm]
    exact a.vacuum
  energy hx := hx.energy h.dynamics.positive
  heat hq ht hx := hx.flight (D := h.dynamics) hq ht
  disp := by
    intro ι _ z x hz hx
    apply (smooth h).mpr
    change SmoothFamily _ (fun i => m.field.symm (m.field (b.boundary.cut.W (z i) (m.field.symm (x i)))))
    simp only [LinearIsometryEquiv.symm_apply_apply]
    exact a.disp hz ((smooth h).mp hx)
  field := by
    intro ι _ z x hz hx
    obtain ⟨y,hy,gy⟩ := a.field hz ((smooth h).mp hx)
    refine ⟨m.field ∘ y,(smooth h).mpr ?_,fun i => ?_⟩
    · change SmoothFamily _ (fun i => m.field.symm (m.field (y i)))
      exact (funext (fun i => m.field.symm_apply_apply (y i))).symm ▸ hy
    have hg := (transportGraph (carried m.field (b.laws.field (z i))) Recognition.freqMeas _ _).mp
      (gy i)
    simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply] at hg
    exact hg

private theorem equivariant_inverse {F : H.E → H.E} (he : ∀ v, U (F v) = F (U v))
    (v : H.E) : U.symm (F v) = F (U.symm v) := by
  apply U.injective
  rw [U.apply_symm_apply, he, U.apply_symm_apply]

private theorem equivariant_action {F : H.E → H.E} {V W : Unitary H H}
    (he : ∀ v, U (F v) = F (U v)) (ha : ∀ v, F (V v) = W (F v)) (v : H.E) :
    F (Recognition.conjugate U V v) = Recognition.conjugate U W (F v) := by
  change F (U (V (U.symm v))) = U (W (U.symm (F v)))
  rw [← he, ha, equivariant_inverse he]

theorem parity {S : Sectors b.H} (a : LetterSymmetries S b.continuum.D.S)
    (hs : S.sign = b.boundary.symmetry.sign) (hr : S.mate = b.boundary.symmetry.mate) :
    LetterSymmetries S h.dynamics.S where
  vacuum := a.vacuum
  sign l v := by
    have hf : ∀ v, m.field (S.sign v) = S.sign (m.field v) := hs.symm ▸ h.field.2.1
    have he : ∀ v, m.spectral (S.sign v) = S.sign (m.spectral v) := hs.symm ▸ h.spectral.2.1
    cases l with
    | disp z => exact equivariant_action hf (a.sign (.disp z)) v
    | wait t => exact equivariant_action (equivariant_inverse he) (a.sign (.wait t)) v
  mate l v := by
    have hf : ∀ v, m.field (S.mate v) = S.mate (m.field v) := hr.symm ▸ h.field.2.2.1
    have he : ∀ v, m.spectral (S.mate v) = S.mate (m.spectral v) := hr.symm ▸ h.spectral.2.2.1
    cases l with
    | disp z => exact equivariant_action hf (a.mate (.disp z)) v
    | wait t => exact equivariant_action (equivariant_inverse he) (a.mate (.wait t)) v

end Prescribed

variable {c : Constants} {m : Identification completedHilbert}
    (h : MapLaws (elementaryBoundary c) m)

theorem prescribedPowerCore : PowerCore h.dynamics.energy h.dynamics.displaced :=
  Prescribed.powerCore h (cutPowerCore c)

theorem prescribedActions : SmoothActions h.dynamics h.dynamics.energy :=
  Prescribed.actions h (actions c)

theorem prescribedParity : LetterSymmetries completedSectors h.dynamics.S :=
  Prescribed.parity h (parity c) rfl rfl

end QG.Boson
