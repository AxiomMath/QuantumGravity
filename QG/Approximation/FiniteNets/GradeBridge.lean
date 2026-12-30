import QG.Approximation.FiniteNets.ActionPrices

/-! The prescribed maps. Gain the requested output power by the forward graph estimate and pay for the input by the inverse graph estimate. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson QG.Spectral

open QG.Witness

variable {H : Hilbert} {A B : Spectrum H} {U : Unitary H H} {x : H.E}

theorem transport_grade (h : Transported A B U) (hx : x ∈ regularSet A) (p : ℕ) :
    grade B p (U x) = grade A p x := by
  rw [grade,applied_eq ((transportPower h _ _ _).mp (reg_graph hx p)),U.norm_map]
  rfl

def GradeBound (A B : Spectrum H) (U : Unitary H H) :=
  ∀ p, ∃ q : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ x ∈ regularSet A, grade B p (U x) ≤ K * grade A q x

theorem grade_control (hp : A.nonnegative) (h : GraphControl A U) :
    GradeBound A A U := by
  intro p
  obtain ⟨q,K,_,hK,hq⟩ := h p (Nat.cast_nonneg _)
  obtain ⟨n,hn⟩ := exists_nat_ge q
  refine ⟨n,K,hK,fun x hx => ?_⟩
  obtain ⟨y,⟨hm,he⟩,hy⟩ := powerMono hp hn (reg_graph hx n)
  have hh := grade_le (p := p) (hq ⟨x,hm⟩)
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hy hK.le)

variable {c : Constants} {b : ElementaryBoundary c} {m : Identification b.H}
    (h : MapLaws b m)

theorem regular_inverse {x : b.H.E} (hx : x ∈ regularSet h.dynamics.energy) :
    m.field.symm x ∈ regularSet b.boundary.fock.energy :=
  smooth_regular ((Prescribed.smooth h).mp (regular_constant hx)) ()

theorem regular_forward {x : b.H.E} (hx : x ∈ regularSet b.boundary.fock.energy) :
    m.field x ∈ regularSet h.dynamics.energy := by
  have hg : Boson.SmoothFamily b.boundary.fock.energy (m.field.symm ∘ fun _ : Unit => m.field x) := by
    simp only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply]
    exact regular_constant hx
  exact smooth_regular ((Prescribed.smooth h).mpr hg) ()

theorem grade_forward :
    GradeBound b.boundary.fock.energy h.dynamics.energy m.field := by
  intro p
  obtain ⟨q,K,hK,hq⟩ := grade_control b.free.positive h.forward p
  refine ⟨q,K,hK,fun x hx => ?_⟩
  exact (transport_grade (MapLaws.energyTransport (b := b) m) (regular_forward h hx) p).ge.trans (hq x hx)

theorem grade_backward :
    GradeBound h.dynamics.energy b.boundary.fock.energy m.field.symm := by
  intro p
  obtain ⟨q,K,hK,hq⟩ := grade_control b.free.positive h.backward p
  refine ⟨q,K,hK,fun x hx => ?_⟩
  have ht := MapLaws.energyTransport (b := b) m
  have hu := hq _ (smooth_regular ((regular_constant hx).transport ht) ())
  change grade _ p (m.field.symm (m.spectral.symm (m.spectral x))) ≤
    K * grade _ q (m.spectral x) at hu
  rwa [m.spectral.symm_apply_apply,transport_grade ht hx] at hu

end QG.Approximation
