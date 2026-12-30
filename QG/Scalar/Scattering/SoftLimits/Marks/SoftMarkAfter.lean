import QG.Scalar.Scattering.SoftLimits.Marks.SoftMarkDecay
import QG.Scalar.Scattering.Shifts.SoftShiftAdjoint
import QG.Scalar.Scattering.SoftLimits.Packets.SoftHardMargins
import QG.Scalar.Scattering.Trees.Expansion.FastTreeEndWalk

/-! A raising after the incoming two-cubic walk against a physical soft column. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private fastTimed_cartesian_symmetrize from QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale
open private fastTreeEndWalk_timed_congr from QG.Scalar.Scattering.Trees.Expansion.FastTreeEndWalk

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {P Q : Set (Shell 2)}
    {F : Set (Sector 2)} {a : ℕ → ℝ} {t : ℕ → Dates}

/-- A raising applied after the incoming two-cubic word has a vanishing
cubic-normalized pairing with the physical soft injection. -/
theorem softMark_after (D : RareGapCut) (p : Packets x) (hF : x.F = S.fock c.hbar)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2)
    (hard : Hard P Q) (hf : SmoothPackets c F P)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) (ht : fastDates a t) (ha : ∀ j, 0 < a j)
    {u : ℕ → Sector 2} {v : ℕ → Sector 3} (hu : ∀ j, u j ∈ F)
    (hv : ∀ j, supported {k : Shell 3 | firstTwo k ∈ Q ∧ ‖k 2‖ ∈ Icc r R} (v j))
    (hn : ∀ j, normSector (cartesian c (v j)) ≤ 1) (X : ℕ → x.H.E)
    (hX : ∀ m, FastTreeWalk c D
      (fun j (_ : Unit) => labTimedSector (t j).incoming (cartesian c (rescalePacket (a j) (u j)))) 2
      (fun j _ => S.wave m (x.F.free (t j).incoming (X j))))
    (s : ℕ → ℝ) :
    Tendsto (fun j => ⟪p.inject 3 (softPacket (a j) (v j)),
      delayFreeConjugate x (hardShiftGatedRaising hB hb) (s j) (X j)⟫_ℂ / (a j : ℂ)^3)
      atTop (𝓝 0) := by
  classical
  obtain ⟨δ, hδ, P', Q', hP'Q', hP', hQ', _⟩ := softHardMargins hard
  have hsub : P ⊆ P' := fun k hk => hP' k hk k ((dist_self _).trans_le hδ.le)
  have hPQ' : Hard P Q' := by
    obtain ⟨_, hcomp, d, hd, hin, hout, hmass⟩ := hP'Q'
    exact ⟨hard.1, hcomp, d, hd, fun k hk => hin k (hsub hk), hout, fun k hk => hmass k (hsub hk)⟩
  let Q₀ := permutedShellSet Q'
  have hPQ₀ : Hard P Q₀ := softHard_enclosure hPQ'
  obtain ⟨C, _, hAdj⟩ := softShift_adjoint p hB hb hard hr hR hPQ' hδ hQ'
  let Z := fun j => delayFreeConjugate x (hardShiftGatedRaising hB hb).adjoint (s j)
    (p.inject 3 (softPacket (a j) (v j)))
  let Test (j : ℕ) (g : Sector 2) : Prop :=
    supported Q₀ g ∧ ‖p.inject 2 g‖ ≤ 1 ∧ Z j = ((a j*C : ℝ) : ℂ) • p.trial (a j) g
  have hTest : ∀ᶠ j in atTop, ∃ g : Sector 2, Test j g :=
    (ht.1.eventually hAdj).mono fun j hj => hj (s j) (v j) (hv j) (hn j)
  have hOrd {g : Sector 2} (hg : supported Q₀ g) : Ordered (cartesian c g) :=
    (hard_cartesian c hPQ₀ (hf.1 _ (hu 0)).1 hg).2
  have hNorm {g : Sector 2} (hg : supported Q₀ g) :
      normSector (cartesian c (symmetrize g)) = ‖p.inject 2 g‖ := by
    rw [fastTimed_cartesian_symmetrize, normSector, ← inject_inner p (hOrd hg) (hOrd hg)]
    exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm
  have hZero : supported Q₀ (0 : Sector 2) :=
    ⟨⟨fun _ => MemLp.zero', Eventually.of_forall fun k _ i => Boson.screen_zero (k i)⟩,
      Eventually.of_forall fun _ _ => rfl⟩
  have hChoice (j : ℕ) : ∃ g : Sector 2, supported Q₀ g ∧ ‖p.inject 2 g‖ ≤ 1 ∧
      ((∃ w : Sector 2, Test j w) → Z j = ((a j*C : ℝ) : ℂ) • p.trial (a j) g) := by
    by_cases hj : ∃ w : Sector 2, Test j w
    · obtain ⟨g, hg, hnorm, heq⟩ := hj
      exact ⟨g, hg, hnorm, fun _ => heq⟩
    · refine ⟨0, hZero, ?_, fun h => (hj h).elim⟩
      rw [← hNorm hZero]
      simp [normSector, sectorInner, cartesian, symmetrize]
  choose g hg hgn he using hChoice
  have hEq : ∀ᶠ j in atTop, Z j = ((a j*C : ℝ) : ℂ) • p.trial (a j) (g j) :=
    hTest.mono he
  let G := fun j => symmetrize (g j)
  have hG (j : ℕ) : supported Q₀ (G j) := by
    have hSym := ordered_symmetrize (hg j).1
    refine ⟨⟨hSym.1, hSym.2.2⟩, ?_⟩
    filter_upwards [symmetrize_support (hg j)] with k hk hnot
    by_contra hne
    obtain ⟨σ, τ, hτ⟩ := hk hne
    exact hnot ⟨τ.trans σ, hτ⟩
  have hGn (j : ℕ) : normSector (cartesian c (G j)) ≤ 1 :=
    (hNorm (hg j)).trans_le (hgn j)
  let U₀ := fun j => cartesian c (rescalePacket (a j) (u j))
  let V₀ := fun j => cartesian c (rescalePacket (a j) (G j))
  let r₀ := fun j => (t j).incoming
  let s₀ := fun j => (t j).outgoing
  let Y := fun j => p.trial (a j) (g j)
  have hUL2 (j : ℕ) : FastTreeL2 (U₀ j) :=
    (ordered_rescale c _ (ha j) _ (hf.1 _ (hu j)).2.1).1
  have hVL2 (j : ℕ) : FastTreeL2 (V₀ j) :=
    (ordered_rescale c _ (ha j) _ (hOrd (hG j))).1
  have hY (m : ℕ) : FastTreeWalk c D
      (fun j (_ : Unit) => labTimedSector (s₀ j) (V₀ j)) 0
      (fun j _ => S.wave m (x.F.free (s₀ j) (Y j))) := by
    by_cases hm : m = 2
    · subst m
      apply (FastTreeWalk.start (c := c) (D := D)).congr
      intro j _
      have hW : S.wave 2 (Y j) =ᵐ[volume] V₀ j := by
        have hw := p.same 2 (rescalePacket (a j) (g j))
          (ordered_rescale c _ (ha j) _ (hOrd (hg j)))
        have hcomm : symmetrize (cartesian c (rescalePacket (a j) (g j))) = V₀ j := by
          rw [← fastTimed_cartesian_symmetrize]
          exact congrArg (cartesian c) (funext fun k => funext (symmetrize_rescalePacket (a j) (g j) k))
        rw [hcomm] at hw
        change S.wave 2 (Y j) =ᵐ[volume] _
        simpa only [hF, Y, Packets.trial, Sectors.fock] using hw
      exact ((fastTreeClock_wave hF (s₀ j) 2 (Y j)).trans
        (fastTreeEndWalk_timed_congr (s₀ j) hW)).symm
    · apply FastTreeWalk.zero.congr
      intro j _
      have hW : S.wave m (Y j) =ᵐ[volume] 0 := by
        have hw := p.others 2 (rescalePacket (a j) (g j))
          (ordered_rescale c _ (ha j) _ (hOrd (hg j))) m (Ne.symm hm)
        simpa only [hF, Y, Packets.trial, Sectors.fock] using hw
      have ht := (fastTreeClock_wave hF (s₀ j) m (Y j)).trans
        (fastTreeEndWalk_timed_congr (s₀ j) hW)
      refine EventuallyEq.trans ?_ ht.symm
      exact .of_forall fun k => by
        funext i
        simp only [labTimedSector, Pi.zero_apply, mul_zero]
  have hread : Tendsto (fun j => ⟪Y j,X j⟫_ℂ / (a j : ℂ)^2) atTop (𝓝 0) := by
    refine FastTreeWalk.pair_readout (D := D) (r := r₀) (s := s₀) (d := 2) (e := 0) ?_
      hF hUL2 hVL2 X Y hX hY
    intro m v w h₁ h₂
    exact h₁.spin_pair h₂ rfl hUL2 hVL2 (initial := fun _ => True)
      (fun _ _ _ he => (he trivial).elim) (softMark_branch D hPQ₀ hf ht ha hu hG hGn)
  have hscaled := hread.const_mul (C : ℂ)
  rw [mul_zero] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [hEq] with j hj
  rw [softShift_adjoint_inner]
  change (C : ℂ) * (⟪Y j,X j⟫_ℂ / (a j : ℂ)^2) = ⟪Z j,X j⟫_ℂ / (a j : ℂ)^3
  rw [hj, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
  change (C : ℂ) * (⟪Y j,X j⟫_ℂ / (a j : ℂ)^2) =
    ((a j : ℂ) * (C : ℂ)) * ⟪Y j,X j⟫_ℂ / (a j : ℂ)^3
  field_simp [Complex.ofReal_ne_zero.mpr (ha j).ne']

end QG.Scalar.Scattering
