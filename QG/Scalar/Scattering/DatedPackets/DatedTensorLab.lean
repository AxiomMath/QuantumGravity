import QG.Scalar.Scattering.DatedPackets.DatedTensorVector
import QG.Scalar.Scattering.DatedPackets.DatedTensorParity
import QG.Scalar.Scattering.DatedPackets.DatedGapBand

/-! Read both chronological TT entries and the marked shear at once.
The same upper radius suffices for every positive lower radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {C : WickVertexCubeFamily N}
    {x : Realized c} {S : Sectors x.H} {Z : Unitary x.H x.H}
    {U : Fin 2 → ℕ → Op x.H} {Γ : Fin 2 → Spectrum x.H}

open Boson.TensorTests
open private shearTerm split_fibre from QG.Scalar.Scattering.DatedPackets.DatedTensorVector

private theorem tensor_vector_wave (p : Packets x) (hF : x.F = S.fock c.hbar) (T B : Op x.H)
    (l m w : ℂ) (f g : Amp) :
    let a := orderedPure (p.single f) (p.single g)
    let b := orderedPure (p.single g) (p.single f)
    x.F.wave 1 (datedTensorVector p S T B l m w f g) =ᵐ[volume]
      l • x.F.wave 1 ((orderedOpening S T).adjoint a) +
      m • x.F.wave 1 ((orderedOpening S T).adjoint b) +
      w • x.F.wave 1 (B.adjoint ((orderedSplit S 1 1).adjoint a)) := by
  intro a b
  rw [hF]
  exact (S.wave_add 1 _ _).trans (((S.wave_add 1 _ _).trans
    ((S.wave_smul 1 l _).add (S.wave_smul 1 m _))).add (S.wave_smul 1 w _))

set_option maxHeartbeats 800000 in
/-- On a sufficiently low annulus the complete join has no scalar
component. Its two tensor orientations are the filtered physical kernels. -/
theorem DatedGapSum.lab (p : Packets x) {b : ℕ} {E : ℝ} {T B : Op x.H}
    (hB : DatedGapSum x S Γ b E B) (hE : 0 < E) (hd : 25 ≤ w.d)
    (h : Scheduled W j₀ w)
    (hF : x.F = S.fock c.hbar)
    (hU : ∀ i, w.DatedWindow C (ramp c) (profile c) S (U i))
    (hLimit : ∀ i, w.DatedLimit x S i (U i) (Γ i))
    (hT : OrderedVertex S (lateShear c) T) (white : WhiteBasis) :
    ∃ e > (0 : ℝ), ∀ {r R : ℝ}, 0 < r → R ≤ e → ∀ {f g : Amp},
      Amplitude f → Amplitude g → TensorOnly f → TensorOnly g → inBand r R f → inBand r R g →
      ∀ l m δ : ℂ, DatedTensorWave x (lateShear c).cut (datedGapCut c W j₀ w.d)
        1 (l*(6/c.hbar)) (m*(6/c.hbar)) (δ*(c.hbar : ℂ)⁻¹) f g
        (datedTensorVector p S T B l m δ f g) := by
  obtain ⟨e,he,hRead⟩ := hB.tensor p hE hd h hF hU hLimit
  obtain ⟨e',he',hMatrix⟩ := hB.adjoint p hE hd h hF hU hLimit
  have hpos := mul_pos (by norm_num : (0 : ℝ) < 2) c.quantum
  refine ⟨min e e' / (2*c.hbar),div_pos (lt_min he he') hpos,?_⟩
  intro r R hr hR f g hf hg hfTT hgTT hfb hgb l m δ
  rw [le_div_iff₀ hpos, mul_comm] at hR
  let v := (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g))
  have hv := boundedEnergy_mono hR (datedGap_double_band p S hF hf hg hfb hgb)
  let Y := datedTensorVector p S T B l m δ f g
  let D := datedGapCut c W j₀ w.d
  let cut := (lateShear c).cut
  constructor
  · have hp (a : Space3 → ℂ) (ha : Amplitude (fun k => a k • screenCoordinate sc k)) :
        ⟪p.single (fun k => a k • screenCoordinate sc k),Y⟫_ℂ = 0 := by
      let u : Amp := fun k => a k • screenCoordinate sc k
      have hs : ScalarOnly u := ae_of_all _ fun k i j => by simp [u, screenCoordinate, sc, tt]
      obtain ⟨hfg,hzero⟩ := datedTensor_parity p hF hT white ha hs hf hg hfTT hgTT
      have hgf := (datedTensor_parity p hF hT white ha hs hg hf hgTT hfTT).1
      have ht := hMatrix v (datedGap_sharp S 1 1 _ _)
        (boundedEnergy_mono (min_le_right _ _) hv) (p.single u) (orderedCount_one_single p hF ha)
      have hz : ⟪p.single u,B.adjoint v⟫_ℂ = 0 := by
        refine tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds ?_
        exact Eventually.of_forall fun _ => Finset.sum_eq_zero fun n _ => hzero cut D n
      simp only [Y, datedTensorVector, inner_add_right, inner_smul_right, hfg, hgf,
        show ⟪p.single (fun k => a k • screenCoordinate sc k),
          B.adjoint ((orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g)))⟫_ℂ = 0
          from hz, mul_zero, add_zero]
    have ht := datedJoinWave_of_screened_pairing p Y sc (fun _ => 0) fun a ha => by
      simp [hp a ha]
    exact ht.mono fun q hq => hq.trans (integral_zero _ _)
  · intro d
    let A := shearTerm c cut f g d
    let A' := shearTerm c cut g f d
    let K := datedGapJoin c cut D d f g
    let K' := datedGapJoin c cut D d g f
    have hY := tensor_vector_wave p hF T B l m δ f g
    have h₁ := datedShear_tensor_wave p hT hF hf hg hfTT hgTT d
    have h₂ := datedShear_tensor_wave p hT hF hg hf hgTT hfTT d
    have h₃ := hRead hr hf hg hfTT hgTT hfb hgb (boundedEnergy_mono (min_le_left _ _) hv) d
    filter_upwards [hY,h₁,h₂,h₃] with q hq h₁' h₂' h₃'
    intro F G
    let α := l*(6/(c.hbar : ℂ))
    let γ := m*(6/(c.hbar : ℂ))
    let β := δ*(c.hbar : ℂ)⁻¹
    have hL (a b : Axis × Axis) := split_fibre c cut D α β f g d a b (q 0)
      (h₁'.2 a b) (h₃'.2 a b).1
    have hR' (a b : Axis × Axis) := split_fibre c cut D γ β g f d a b (q 0)
      (h₂'.2 a b) (h₃'.2 a b).2
    refine ⟨?_, fun a b => ⟨(hL a b).2,(hR' a b).2⟩⟩
    rw [hq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁'.1, h₂'.1, h₃'.1]
    have hgap (a b : Axis × Axis) :
        (∫ y, K a b (y,q 0-y) + K' a b (y,q 0-y)) =
          (∫ y, K a b (y,q 0-y)) + (∫ y, K' a b (y,q 0-y)) :=
      integral_add (h₃'.2 a b).1 (h₃'.2 a b).2
    have hleft (a b : Axis × Axis) :
        (∫ y, F a b (q 0) y) =
        α * (∫ y, A a b (y,q 0-y)) + β * (∫ y, K a b (y,q 0-y)) := (hL a b).1
    have hright (a b : Axis × Axis) :
        (∫ y, G a b (q 0) y) =
        γ * (∫ y, A' a b (y,q 0-y)) + β * (∫ y, K' a b (y,q 0-y)) := (hR' a b).1
    dsimp only [K, K', cut, D] at hgap
    simp only [hleft, hright, hgap, Finset.sum_add_distrib, ← Finset.mul_sum]
    dsimp only [α,β,γ, A, A', shearTerm, K, K', cut, D]
    ring

end QG.Scalar.Scattering
