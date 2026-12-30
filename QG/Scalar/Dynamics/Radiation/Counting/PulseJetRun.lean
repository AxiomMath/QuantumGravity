import QG.Scalar.Dynamics.Radiation.Counting.PulseJetWord

/-! Construction of the laboratory paths for all strengths on a
bounded count interval, with a common error coefficient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private innerPulse_cases from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
open private innerPulseColour_time from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour

variable {c : Constants} {H : Hilbert} {N : ℕ}

private theorem pulse_jet_rate {G J I K : ℝ → ℝ} (F : ℝ)
    (hG : subpower atTop id G 0) (hJ : subpower atTop id J 0)
    (hI : subpower atTop id I 0) (hK : subpower atTop id K 0) :
    subpower atTop id (fun L => G L + (J L + K L*(2*F)*G L) +
        (|I L| *F*(2*F) + |I L| *F*G L)) 0 := by
  have hI' : subpower atTop id (fun L => |I L|) 0 := by
    intro ε hε
    simpa only [abs_abs] using hI ε hε
  have hIF := radialSubpower_mul hI' (radialSubpower_const F)
  exact freePrice_add (freePrice_add hG (freePrice_add hJ
    (radialSubpower_mul (radialSubpower_mul hK (radialSubpower_const (2*F))) hG)))
    (freePrice_add (radialSubpower_mul hIF (radialSubpower_const (2*F)))
      (radialSubpower_mul hIF hG))

set_option maxHeartbeats 2000000 in
/-- Simultaneous construction through any prefix of the word. The
coefficient does not depend on the incident data in Fock space, the
strength, the sign of a colour, or the two cutoffs. -/
theorem pulseRun_exists (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (A : Shear c) (B₀ : WhiteBasis)
    (T : ℝ) {a : Amp} (ha : Annular a) {D : ℝ} (hD : 0 ≤ D) (p : ℕ) (hp : p ≤ 11) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ G L ∧ ∀ {B}, PulseContacts P R ρ w S B →
        ∀ {b : ℝ}, L*b^2 ≤ D → ∃ X θ, PulseRun w S B A T a L b (G L) p X θ := by
  induction p with
  | zero =>
    refine ⟨_,radialSubpower_const 1,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    refine ⟨le_rfl,fun {_} _ {b} _ => ⟨fun _ => 0,fun _ => 0,rfl,?_,fun _ h => by omega⟩⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [show pulseLeading T a 0 = 0 by rfl,pulseLab_zero, pulseSecond]
    refine ⟨zero_amplitude,fun _ _ => rfl,zero_amplitude,zero_amplitude,?_,?_⟩ <;>
      simp only [smul_zero,sub_zero,normAmp_zero] <;> positivity
  | succ p ih =>
    obtain ⟨G,hG,hRun⟩ := ih (by omega)
    obtain ⟨δ,M,hδ,hM,hSupp⟩ := ha.2.2
    let F := normAmp a + 1
    have hF : 1 ≤ F := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    obtain ⟨I,hI,hDrift⟩ := idealImpulseDrift_annular A B₀ hδ hM.le
    obtain ⟨J,hJ,hPath⟩ := pulseRegion_path P R hρ hρ₀ hρ₁ w S (pulseDepth p) hD hF
    obtain ⟨K₀,hK₀,hPrice⟩ := pulseIndices_norm P R hρ hρ₀ hρ₁ w S
    let K (L : ℝ) := K₀ * pulsePrefixPrice L (pulseDepth (p+1))
    have hK : subpower atTop id K 0 :=
      radialSubpower_mul (radialSubpower_const K₀) (pulsePrefixPrice_subpower _)
    refine ⟨_,pulse_jet_rate F hG hJ hI hK,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ),hRun,hDrift,hPath,pulseRegion_fixed (M := M) hδ,
      pulse_subpower_bounded hG hD,pulseWidth_eventually (pulseDepth (p+1))]
      with L hL hRun hDrift hPath hFix hSmall hSize
    have hl := zero_lt_one.trans_le hL
    have hK₁ : 1 ≤ K L := one_le_mul_of_one_le_of_one_le hK₀ (pulsePrefixPrice_one hL _)
    obtain ⟨hg,hRun⟩ := hRun
    obtain ⟨hj,hPath⟩ := hPath
    let C := G L + (J L + K L*(2*F)*G L) + (|I L| *F*(2*F)+|I L| *F*G L)
    have hc : G L + (J L + K L*(2*F)*G L) ≤ C := le_add_of_nonneg_right (by positivity)
    have hc' : G L + (|I L| *F*(2*F)+|I L| *F*G L) ≤ C :=
      add_le_add_left (le_add_of_nonneg_right (by positivity)) _
    have hg' : G L ≤ C := (le_add_of_nonneg_right (by positivity)).trans hc
    refine ⟨hg.trans hg',?_⟩
    intro B hB b hb
    obtain ⟨X,θ,hX⟩ := hRun hB hb
    have h := hX.jet p le_rfl
    have hu₀ : normAmp (pulseLab L (pulseLeading T a p)) ≤ normAmp a * L := by
      obtain ⟨hv,hn,_⟩ := pulseLeading_data T ha.1 hSupp p
      rw [pulseLab_norm hl hv,mul_comm L]
      exact mul_le_mul_of_nonneg_right hn hl.le
    have hu : normAmp (pulseLab L (pulseLeading T a p)) ≤ F*L :=
      hu₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hl.le)
    have hx : normAmp (X p) ≤ F*L*|b| :=
      h.bound hl.le (by rw [← abs_of_nonneg (zero_le_one.trans hg)]; exact hSmall hb) hu₀
    have hNext : pulseDepth p ≤ pulseDepth (p+1) := by rw [pulseDepth_succ]; omega
    rcases innerPulse_cases hp with hKick | rfl | ⟨i,t,hs⟩
    · let e := innerPulseImpulseEdge T a L p
      have he : Amplitude e := innerPulseImpulseEdge_valid hl ha.1 hKick
      obtain ⟨hes,hbe⟩ := pulse_edge_support (T := T) (b := b) hl hFix ha.1 hSupp hKick
      have heN : normAmp e ≤ F*L := by
        unfold e
        rw [pulse_edge_norm hl ha.1 hKick,mul_comm L]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hl.le
      obtain ⟨Y,hY,hOut⟩ := h.kick A hL (zero_le_one.trans hg) (abs_nonneg (I L)) hF hx hNext
        (by unfold pulseDepth; omega) he hes heN (hDrift (line_valid he b) h.valid hbe)
      let α := idealImpulseAngle A L (dilate L⁻¹ (X p)) (b • e)
      refine ⟨_,_,hX.extend (Y := Y) (α := α) hl.le hg' ?_ ⟨fun _ => ⟨hY,rfl⟩,?_,?_⟩⟩
      · rw [pulseLeading_kick hl T a hKick,pulseSecond_kick w S B A T a L hKick]
        exact hOut.mono hl.le hc'
      · omega
      · intro i t ht
        rcases hKick with rfl | rfl <;> simp [innerPulseColourSlot] at ht
    · refine ⟨_,_,hX.extend (Y := freeFlight (L*T) (X 5)) (α := 0) hl.le hg' ?_
        ⟨by omega,fun _ => ⟨rfl,rfl⟩,fun {_ _} h => by simp [innerPulseColourSlot] at h⟩⟩
      rw [pulseLeading_wait hl T a,pulseSecond_wait]
      exact (h.wait hL hNext (L*T)).mono hl.le hg'
    · have ht := (innerPulseColour_time hp hs).le
      obtain ⟨Z,hZ⟩ := hPath hB i ht hb h.valid h.support hx
      rw [← pulseDepth_succ] at hZ
      have hOut := h.colour S hl (zero_le_one.trans hg) (zero_le_one.trans hK₁)
        (hPrice hB hL hSize i) hF hu hx ht hZ
      refine ⟨_,_,hX.extend (Y := Z.centre t) (α := -Z.action t) hl.le hg' ?_ ⟨?_,?_,?_⟩⟩
      · rw [pulseLeading_colour hp hs,pulseSecond_colour w S B A h.linear hs]
        exact hOut.mono hl.le hc
      · rintro (rfl | rfl) <;> simp [innerPulseColourSlot] at hs
      · rintro rfl
        simp [innerPulseColourSlot] at hs
      · intro i' t' hs'
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans hs'))
        have hj' : J L ≤ C := le_trans
          (le_add_of_nonneg_right (by positivity))
          ((le_add_of_nonneg_left (by positivity)).trans hc)
        exact ⟨h.valid,Z,hZ.mono hl.le hj',rfl,rfl⟩

end QG.Scalar.Dynamics.Radiation
