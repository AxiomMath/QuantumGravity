import QG.Scalar.BlackHoles.Binding.Receipts.AxialParity
import QG.Scalar.BlackHoles.Binding.Receipts.AxialPlaneAction
import QG.Scalar.BlackHoles.Binding.Receipts.AxialExchangeCoordinates
import QG.Scalar.Fields.Operators.PlaneAxes

/-! The finite signed axial exchange on all ordinary Fock vectors, using the
Gaussian orbit of the literal two-packet Weyl plane. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Approximation QG.Recognition
open scoped InnerProductSpace Classical

namespace QG.Scalar.Binding.AxialFockExchange

open Fields AxialParity AxialExchangeCoordinates AxialPlaneAction
open QG.Canonical.BH.AxialInput
open private axial_valid from QG.Scalar.BlackHoles.Binding.Receipts.AxialParity

variable {H : Hilbert} {hbar : ℝ}

private def sectors (F : Fock H hbar) : Sectors H := ⟨F.wave,F.valid,F.inner,F.full⟩

private theorem exp_eq (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    F.expVec f = (sectors F).expVec f := by
  apply (sectors F).ext
  intro n
  exact (F.exponential f hf n).trans ((sectors F).exponential hf n).symm

private theorem disp_eq (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    (sectors F).displacement f = F.D f := by
  apply unitaryOnTotal (sectors F).total
  rintro ⟨g,hg⟩
  change (sectors F).displacement f ((sectors F).expVec g) = F.D f ((sectors F).expVec g)
  rw [(sectors F).ordinary hf hg, ← exp_eq F (amplitude_add hf hg), ← exp_eq F hg,
    F.ordinary f g hf hg]
  rfl

private theorem exact_weyl (F : Fock H hbar) {u v : Amp} (hu : Amplitude u) (hv : Amplitude v)
    (x : H.E) : F.D u (F.D v x) = ordinaryPhase u v • F.D (u+v) x := by
  simpa only [disp_eq F hu, disp_eq F hv, disp_eq F (amplitude_add hu hv)] using
    (sectors F).displacement_mul hu hv x

private theorem phase_zero {u v : Amp} (h : skew u v = 0) : ordinaryPhase u v = 1 := by
  have he : (pairAmp u v).im = 0 := by unfold skew at h; linarith
  simp [ordinaryPhase, he]

private theorem skew_neg_of_swap {u v : Amp} (h : skew u v = 0) : skew v u = 0 := by
  unfold skew at *
  rw [← pair_conj u v, Complex.conj_im]
  linarith

private theorem axial_sum {B : Harmonics} {ι : Type*} (s : Finset ι) (a : ι → Amp)
    (h : ∀ i ∈ s, axial B (a i)) : axial B (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, axial_iff zero_amplitude, ampLp_zero]
    exact Submodule.zero_mem _
  | @insert i s hi hs =>
    rw [Finset.sum_insert hi]
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := hs (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h₁' := axial_valid h₁
    have h₂' := axial_valid h₂
    rw [axial_iff (amplitude_add h₁' h₂'), ampLp_add h₁' h₂']
    exact Submodule.add_mem _ ((axial_iff h₁').mp h₁) ((axial_iff h₂').mp h₂)

private theorem axial_smul_add {B : Harmonics} {u v : Amp}
    (hu : axial B u) (hv : axial B v) (s t : ℝ) :
    axial B (s • u + t • v) := by
  have hu' := axial_valid hu
  have hv' := axial_valid hv
  rw [← Complex.coe_smul, ← Complex.coe_smul, axial_iff
    (amplitude_add (amplitude_smul _ hu') (amplitude_smul _ hv')),
    ampLp_add (amplitude_smul _ hu') (amplitude_smul _ hv'), ampLp_smul _ hu', ampLp_smul _ hv']
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ((axial_iff hu').mp hu))
    (Submodule.smul_mem _ _ ((axial_iff hv').mp hv))

private theorem axial_finite {B : Harmonics} {a b : Frame5}
    (ha : ∀ j p, axial B (a j p)) (hb : ∀ j p, axial B (b j p)) (v : PhaseSpace (5+5)) :
    axial B (finite a b v) := by
  unfold finite planeAmp
  apply axial_sum
  intro j _
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases j
  · simpa [joined] using axial_smul_add (ha _ false) (ha _ true) (v.fst _) (v.snd _)
  · simpa [joined] using axial_smul_add (hb _ false) (hb _ true) (v.fst _) (v.snd _)

variable {a b : Frame5} (ha : canonical a) (hb : canonical b)
  (h : ∀ i p j q, skew (a i p) (b j q) = 0)

private def action (F : Fock H hbar) : PlaneAction H (5+5) :=
  ordinaryPlane (sectors F) (joined_canonical ha hb h)

private theorem action_weyl (F : Fock H hbar) (v : PhaseSpace (5+5)) :
    (action ha hb h F).W v = F.D (finite a b v) :=
  disp_eq F (planeAmp_valid (joined_canonical ha hb h) v)

private theorem finite_neg (v : PhaseSpace (5+5)) :
    finite a b (-v) = -finite a b v := by
  unfold finite planeAmp
  change (∑ i, ((-(v.fst i)) • joined a b i false + (-(v.snd i)) • joined a b i true)) = _
  simp only [neg_smul, ← neg_add, Finset.sum_neg_distrib]

include ha hb h in
/-- The actual undilated Fock unitary implements the full finite exchange.
It fixes all Weyl factors from its symplectic complement. When the two
packets are axial it also commutes with the canonical axial parity. -/
theorem exists_exchange {c : Constants} (x : Realized c) (B : Harmonics)
    (ha₀ : ∀ j p, axial B (a j p)) (hb₀ : ∀ j p, axial B (b j p)) :
    ∃ U : Unitary x.H x.H,
      (∀ u, Amplitude u → ∀ v, U (x.F.D u v) = x.F.D (symplecticSwap a b u) (U v)) ∧
      (∀ v, (parity x B).flip (U v) = U ((parity x B).flip v)) := by
  let A := action ha hb h x.F
  let U := implement A exchange exchange_skew
  refine ⟨U, ?_, ?_⟩
  · intro u hu v
    let z := point a b u
    let r := remainder a b u
    have hr : Amplitude r := remainder_valid ha hb h hu
    have hf (w : PhaseSpace (5+5)) : Amplitude (finite a b w) :=
      planeAmp_valid (joined_canonical ha hb h) w
    have hw (w : PhaseSpace (5+5)) : A.W w = x.F.D (finite a b w) := action_weyl ha hb h x.F w
    have hs (w : PhaseSpace (5+5)) : skew (finite a b w) r = 0 :=
      skew_finite_remainder ha hb h hu w
    have hWd (w : PhaseSpace (5+5)) (v : x.H.E) :
        A.W w (x.F.D r v) = x.F.D (finite a b w + r) v := by
      rw [hw, exact_weyl x.F (hf w) hr, phase_zero (hs w), one_smul]
    have hComm (w : PhaseSpace (5+5)) (v : x.H.E) :
        x.F.D r (A.W w v) = A.W w (x.F.D r v) := by
      rw [hWd, hw, exact_weyl x.F hr (hf w), phase_zero (skew_neg_of_swap (hs w)),
        one_smul, add_comm]
    have hG := maps_ground A (x.F.D r) (LinearIsometryEquiv.refl ℝ _) hComm
    have he : x.F.D u v = A.W z (x.F.D r v) := by
      rw [hWd, finite_add_remainder]
    rw [he, implement_weyl A exchange exchange_skew z, implement_commute A exchange exchange_skew
      (x.F.D r) hComm hG, hWd, ← swap_eq]
  · intro v
    have hp (w : PhaseSpace (5+5)) (v : x.H.E) :
        (parity x B).flip (A.W w v) = A.W (-w) ((parity x B).flip v) := by
      rw [action_weyl ha hb h x.F, action_weyl ha hb h x.F, finite_neg,
        odd_weyl x B (axial_finite ha₀ hb₀ w)]
    exact (implement_commute_parity A exchange exchange_skew (parity x B).flip hp v).symm

end QG.Scalar.Binding.AxialFockExchange
