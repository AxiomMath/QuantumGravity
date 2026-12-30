import QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerBodyEnergy

/-! Rounded field phases on physical modes and on the slot vacuum. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Boson QG.Recognition
open scoped Classical InnerProductSpace ComplexConjugate ENNReal

namespace QG.Scalar.Microscopic

open private gridSumObservable gridAmplitude_valid gridForward_add gridForward_sum
  gridAmplitude_exponential from QG.Scalar.BlackHoles.Microscopic.Partners.VisitGridEnergy
open private center_of_port_support from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes

variable {c : Constants} {s : IdleLaw.Setting}

/-- The rounded physical energy on the original Fock factor, with no
body or slot price added. -/
def gridFieldEnergy (x : Realized c) (s : IdleLaw.Setting) : Spectrum x.H :=
  (gridSumObservable c s 0).spectral (visitSectors x)

theorem gridFieldEnergy_exp (x : Realized c) (t : ℝ) {f : Amp} (hf : Amplitude f) :
    (gridFieldEnergy x s).bounded (forward 1 t) (x.F.expVec f) =
      x.F.expVec (gridAmplitude c s t f) := by
  let u := gridAmplitude c s t f
  let S := visitSectors x
  apply S.ext
  intro n
  filter_upwards [(gridSumObservable c s 0).spectral_bounded S (forwardBB 1 t) n (x.F.expVec f),
    x.F.exponential f hf n, x.F.exponential u (gridAmplitude_valid (c := c) (s := s) t hf) n]
    with k hB hf' hu'
  change S.wave n (x.F.expVec f) k = exponentialSector f n k at hf'
  change S.wave n (x.F.expVec u) k = exponentialSector u n k at hu'
  rw [gridFieldEnergy, hB, hf', hu']
  funext b
  simp only [gridSumObservable, zero_add, Pi.smul_apply, smul_eq_mul]
  exact (gridAmplitude_exponential t f n k b).symm

private theorem gridPair_wave (d : Mesh s) (hs : 0 < spacing s) (H : Harmonics)
    (i : Bin) (n : ℤ) (t : ℝ) (f : Amp) :
    pairAmp (IdleLaw.wave c H d i n) (gridAmplitude c s t f) =
      forward 1 t (IdleLaw.mass s i.2) * pairAmp (IdleLaw.wave c H d i n) f := by
  rw [← pair_smul_right]
  apply integral_congr_ae
  refine .of_forall fun k => Finset.sum_congr rfl fun a _ => ?_
  have hp (h : port d i.2 n (frequency c k) = 0) : IdleLaw.wave c H d i n k a = 0 := by
    have hlen : 0 < c.length := Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)
    have hfreq : ‖c.length • k‖ = frequency c k := by
      simp [frequency, norm_smul, abs_of_pos hlen]
    simp [IdleLaw.wave, dilate, mode, hfreq, h]
  by_cases h : port d i.2 n (frequency c k) = 0
  · simp [hp h]
  · have he := center_of_port_support d hs (subset_tsupport _ h)
    simp only [gridAmplitude, Pi.smul_apply, smul_eq_mul, he]

private theorem gridForward_nat_mul (t u : ℝ) (n : ℕ) :
    forward 1 t ((n : ℝ) * u) = forward 1 t u ^ n := by
  induction n with
  | zero => simp [forward]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, gridForward_add, ih, pow_succ]

theorem gridInsertions (d : Mesh s) (hs : 0 < spacing s) (H : Harmonics)
    (ν : IdleLaw.Word) (t : ℝ) (f : Amp) :
    insertions c H d (gridAmplitude c s t f) ν =
      forward 1 t (IdleLaw.mass s (index ν)) * insertions c H d f ν := by
  have hh : IdleLaw.mass s (index ν) =
      ∑ i ∈ ν.support, (ν i : ℝ) * IdleLaw.mass s i.2 := by
    simp only [index, Finsupp.sum, IdleLaw.mass, Nat.cast_sum, Finset.sum_mul, Nat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [insertions, Finsupp.prod, gridPair_wave d hs H, mul_pow, mul_div_assoc,
    Finset.prod_mul_distrib, hh, gridForward_sum, gridForward_nat_mul]

private theorem gridField_vacuum_mem (x : Realized c) (d : Mesh s) (hs : 0 < spacing s)
    (H : Harmonics) (t : ℝ) {v : x.H.E}
    (hv : v ∈ Set.range ((visitPhysicalSlot x H d hs).V visitVacuumWord)) :
    (gridFieldEnergy x s).bounded (forward 1 t) v ∈
      Set.range ((visitPhysicalSlot x H d hs).V visitVacuumWord) := by
  let S := visitSectors x
  let A := (gridFieldEnergy x s).bounded (forward 1 t)
  let Z := visitSlotSpace x H d (· ≠ 0)
  rw [visitSlotSpace_vacuum] at hv ⊢
  let Q : Submodule ℂ x.H.E := Z.comap A.toLinearMap
  change v ∈ Q
  have hclosed : IsClosed (Q : Set x.H.E) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  apply closure_minimal (t := (Q : Set x.H.E)) ?_ hclosed hv
  apply Submodule.span_le.mpr
  rintro _ ⟨f, hf, hcut, rfl⟩
  change A (S.expVec f) ∈ Z
  rw [visitSectors_expVec x f hf, gridFieldEnergy_exp x t hf]
  let f' := gridAmplitude c s t f
  have hf' := gridAmplitude_valid (c := c) (s := s) t hf
  rw [← visitSectors_expVec x f' hf']
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨f', hf', ?_, rfl⟩
  rintro ⟨i,n⟩ hn
  change pairAmp (IdleLaw.wave c H d i.val n) f' = 0
  rw [gridPair_wave d hs H, hcut (i,n) hn, mul_zero]

private theorem gridPhase_adjoint {K : Hilbert} (S : Spectrum K) (t : ℝ) :
    (S.bounded (forward 1 t)).adjoint = S.bounded (forward 1 (-t)) := by
  rw [boundedAdj S (forwardBB 1 t), forwardWave, forwardWave, ← waveNeg]
  simp

theorem gridField_vacuum_projector (x : Realized c) (d : Mesh s) (hs : 0 < spacing s)
    (H : Harmonics) (t : ℝ) :
    Commute (projector ((visitPhysicalSlot x H d hs).V visitVacuumWord))
      ((gridFieldEnergy x s).bounded (forward 1 t)) := by
  let E := (visitPhysicalSlot x H d hs).V visitVacuumWord
  let P := projector E
  let B := (gridFieldEnergy x s).bounded (forward 1 t)
  have hfix (u : x.H.E) (hu : u ∈ Set.range E) : P u = u := by
    obtain ⟨v,rfl⟩ := hu
    exact includeApply E 1 v
  have hsrc (u : x.H.E) : P u ∈ Set.range E := ⟨E.toContinuousLinearMap.adjoint u, rfl⟩
  have hPB : P * B * P = B * P := by
    ext v
    exact hfix (B (P v)) (gridField_vacuum_mem x d hs H t (hsrc v))
  have hBP : P * B = P * B * P := by
    have he : P.adjoint = P := by
      unfold P projector
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    have hn : P * B.adjoint * P = B.adjoint * P := by
      ext v
      change P (B.adjoint (P v)) = B.adjoint (P v)
      rw [show B.adjoint = _ from gridPhase_adjoint _ t]
      exact hfix _ (gridField_vacuum_mem x d hs H (-t) (hsrc v))
    change ((P.comp B.adjoint).comp P) = B.adjoint.comp P at hn
    have hh := congrArg ContinuousLinearMap.adjoint hn
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, he] at hh
    change P * (B * P) = P * B at hh
    rw [← mul_assoc] at hh
    exact hh.symm
  exact hBP.trans hPB

end QG.Scalar.Microscopic
