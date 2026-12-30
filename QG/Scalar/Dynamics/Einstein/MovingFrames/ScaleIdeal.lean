import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMarks
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleMoving
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScalePhase
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleIncrements
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCentres

/-! The ideal comparison of `sp:II:scaled-time`. The scalar actions cancel on the two sides
of each mark. Differentiation of the comparison frames costs R per variation. The probe
minus identity is always present, including when both derivatives hit the phase. -/

noncomputable section
open Filter Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow
open private cis_mul from QG.Scalar.Fields.Reconstruction.ReadingTransfer

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {H : Hilbert} {E : Spectrum H} {s : ResponseScale}

theorem ScaleMoving.insertion {P : ℕ → ℝ → Op H} {U : ℕ → ℝ → Unitary H H}
    (h : ScaleMoving E s U) (g : ScaleJet E s s.R s.probe s.probe P P) :
    let A := fun n t => pullOp (U n t) (P n t)
    ScaleJet E s s.R s.probe s.probe A A := by
  intro A
  obtain ⟨c,hc,h₁,h₂⟩ := h
  have hJet := (h₂.jet.product g).product h₁.jet
  rw [one_mul,mul_one] at hJet
  have he (n : ℕ) (t : ℝ) :
      conj (c n t) • unitaryOp (U n t).symm * P n t * (c n t • unitaryOp (U n t)) =
      A n t := by
    rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.conj_mul', hc]
    norm_num [A,pullOp,mul_assoc]
  exact hJet.congr (.of_forall fun n => funext (he n)) (.of_forall fun n => funext (he n))

variable {c : Constants} {x : Realized c} {A : Shear c}
    {S : Sectors x.H} {B : WhiteBasis} (w : Field x) (W : ℝ → Unitary x.H x.H)
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)

private def idealIncrement (w : Field x) (W : ℝ → Unitary x.H x.H)
    (L u : ℝ) (Y : History → Amp) (p : History × Label) : Op x.H :=
  pullOp (responseCutPrefix w W L u p.1 (Y p.1)) (responseProbeDelta w L p.2)

include hx in
private theorem ideal_word (a : TestsAtMarks) {L : ℝ} (hL : 0 < L)
    (u : ℝ) (Y : History → Amp)
    (h : ∀ p ∈ a, X 0 (Y p.1) ∧ Amplitude (toAmp c (Y p.1))) :
    responseClockWord w W a L u =
      cis (a.map fun p => ellPhase c p.2 (coordinates 0 (Y p.1))).sum •
        (a.map fun p => 1 + idealIncrement w W L u Y p).prod := by
  unfold responseClockWord
  induction a with
  | nil => simp [cis]
  | cons p a ih =>
    obtain ⟨hy,ha⟩ := h p List.mem_cons_self
    have hP := response_centred_probe w (responseClockFrame w W L u p.1) hx hL ha p.2
    let q := cis (ell c (amplitude c.hbar p.2) (Y p.1))
    have he : responseClockMark w W L u p = q • (1 + idealIncrement w W L u Y p) := by
      rw [smul_add,add_comm]
      exact sub_eq_iff_eq_add.mp hP
    rw [List.map_cons,List.prod_cons,he,ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]
    simp only [List.map_cons,List.sum_cons,List.prod_cons,ellPhase_coordinates c p.2 hy,
      cis_mul,smul_mul_assoc,mul_smul_comm,smul_smul,q]
    congr 1
    exact mul_comm _ _

include hx hF in
theorem response_scale_ideal {e : Canonical.Background x} (a : TestsAtMarks)
    {b : ℕ → ℝ} {Y : ℕ → History → ℝ → Amp}
    (hJets : ResponsePhaseJets e a (responseCentrePhase a Y c) b)
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1)
    (hy : ∀ p ∈ a, ∀ᶠ n in atTop, ∀ᶠ h in 𝓝 (0 : ℝ),
      let y := Y n p.1 (b n * t n + h)
      X 0 y ∧ Amplitude (toAmp c y))
    (hMove : ∀ p ∈ a, ScaleMoving x.F.energy s (fun n h =>
      responseCutPrefix w W (s.L n) (b n * t n + h) p.1 (Y n p.1 (b n * t n + h))))
    {P : ℕ → ℝ} {v : ℕ → x.H.E} (hv : ScaleColumn x.F.energy s P v) :
    ∃ d y : ℕ → x.H.E, ScaleColumn x.F.energy s (s.R * (s.R * (s.probe * P))) y ∧
      ∀ᶠ n in atTop, ResponseExpansion (fun h =>
        responseClockWord w W a (s.L n) (b n * t n + h) (v n) -
          cis (responseCentrePhase a Y c n (b n * t n + h)) • v n) (d n) (y n) := by
  let u (n : ℕ) (h : ℝ) := b n * t n + h
  let Z (n : ℕ) (h : ℝ) (d : History) := Y n d (u n h)
  let F (p : History × Label) (n : ℕ) (h : ℝ) := idealIncrement w W (s.L n) (u n h) (Z n h) p
  have hr : ∀ᶠ n in atTop, 0 ≤ s.R n := s.range.mono fun _ hn => zero_le_one.trans hn.1
  have hF' (p) (hp : p ∈ a) : ScaleJet x.F.energy s s.R s.probe s.probe (F p) (F p) :=
    (hMove p hp).insertion (response_scale_probe (s := s) w hx hF p.2 hr)
  have hQ := response_scale_increments x.F.energy s a F hF'
  have hC := response_scale_cis e a s hJets t ht
  have hOp := hC.product hQ
  rw [one_mul] at hOp
  obtain ⟨d,_,y,_,_,_,h₂,hx'⟩ := hOp.expand (ScalePair.same hv)
  refine ⟨d,y,h₂.actual,?_⟩
  classical
  have hAll : ∀ᶠ n in atTop, ∀ᶠ h in 𝓝 (0 : ℝ), ∀ p ∈ a,
      X 0 (Z n h p.1) ∧ Amplitude (toAmp c (Z n h p.1)) := by
    have hAll' := (eventually_all_finset a.toFinset).mpr
      (fun p hp => hy p (List.mem_toFinset.mp hp))
    filter_upwards [hAll'] with n hn
    filter_upwards [(eventually_all_finset a.toFinset).mpr hn] with h hh p hp
    exact hh p (List.mem_toFinset.mpr hp)
  filter_upwards [hx',s.large.eventually_gt_atTop 0,hAll] with n hn hl hall
  apply hn.1.congr
  filter_upwards [hall] with h hh
  let q := cis (responseCentrePhase a Y c n (u n h))
  let R := (a.map fun p => 1 + F p n h).prod
  have he : responseClockWord w W a (s.L n) (u n h) = q • R :=
    ideal_word w W hx a hl (u n h) (Z n h) hh
  change q • ((R - 1) (v n)) = responseClockWord w W a (s.L n) (u n h) (v n) - q • v n
  rw [he,smul_apply,sub_apply,one_apply_eq_self,smul_sub]

end QG.Scalar.Fields
