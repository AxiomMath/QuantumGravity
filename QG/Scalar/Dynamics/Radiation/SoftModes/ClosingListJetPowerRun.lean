import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetPowerPath
import QG.Scalar.Dynamics.Radiation.Counting.PulseJetRun
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra

/-! Power-small pulse paths with an incoming quadratic coefficient. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ContDiff

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields
open private radialSubpower_const radialSubpower_mul from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private freePrice_add from QG.Scalar.Fields.Returns.Gap.RareReturnGapNonlinearPrices
open private innerPulse_cases from QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerFrames
open private innerPulseColour_time from QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColour
open private pulse_jet_rate from QG.Scalar.Dynamics.Radiation.Counting.PulseJetRun
open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

variable {c : Constants} {H : Hilbert} {N : ℕ}

/-- One letter at depth `q+d*(j+1)`, using its original impulse or signed wait. -/
structure PulsePowerLetterPath (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L b G : ℝ) (q d j : ℕ) (X Y : Amp) (θ : ℝ) : Prop where
  impulse : j = 2 ∨ j = 8 →
    let e := b • innerPulseImpulseEdge T a L j
    Y =ᵐ[volume] e + (X + idealImpulseDrift A e X) ∧ θ = idealImpulseAngle A L (dilate L⁻¹ X) e
  wait : j = 5 → Y = freeFlight (L*T) X ∧ θ = 0
  colour : ∀ {i t}, innerPulseColourSlot j = some (i,t) →
    ∃ (hX : Amplitude X) (Z : IdealColourFinitePath (-1/c.hbar) t),
      PulseColourPath S c (pulseContactBlock S B (pulseIndices w L (q+d*(j+1)) i))
        L b G (q+d*(j+1)) hX Z ∧ Y = Z.centre t ∧ θ = -Z.action t

private theorem PulsePowerLetterPath.mono {w : SplittingWindows N c} {S : Sectors H}
    {B : ℕ → Op H} {A : Shear c} {T L b G K θ : ℝ} {a X Y : Amp} {q d j : ℕ}
    (h : PulsePowerLetterPath w S B A T a L b G q d j X Y θ) (hL : 0 ≤ L) (hG : G ≤ K) :
    PulsePowerLetterPath w S B A T a L b K q d j X Y θ := by
  refine ⟨h.impulse, h.wait, ?_⟩
  intro i t hi
  obtain ⟨hX, Z, hZ, hY, hθ⟩ := h.colour hi
  exact ⟨hX, Z, hZ.mono hL hG, hY, hθ⟩

/-- The path starts at the actual incoming amplitude. The incoming
quadratic coefficient is carried through each letter and flown at the wait. -/
structure PulsePowerRun (w : SplittingWindows N c) (S : Sectors H) (B : ℕ → Op H)
    (A : Shear c) (T : ℝ) (a : Amp) (L b G : ℝ) (q d p : ℕ) (Y v : Amp)
    (X : ℕ → Amp) (θ : ℕ → ℝ) : Prop where
  start : X 0 = Y
  jet : ∀ j ≤ p, PulseJet L b G (q+d*j) (pulseLab L (pulseLeading T a j))
    (pulseSecond w S B A T a L j + (if j ≤ 5 then v else freeFlight (L*T) v)) (X j)
  path : ∀ j < p, PulsePowerLetterPath w S B A T a L b G q d j (X j) (X (j+1)) (θ j)

private theorem PulsePowerRun.extend {w : SplittingWindows N c} {S : Sectors H}
    {B : ℕ → Op H} {A : Shear c} {T L b G K α : ℝ} {a Y v Z : Amp} {q d p : ℕ}
    {X : ℕ → Amp} {θ : ℕ → ℝ}
    (h : PulsePowerRun w S B A T a L b G q d p Y v X θ) (hL : 0 ≤ L) (hG : G ≤ K)
    (hZ : PulseJet L b K (q+d*(p+1)) (pulseLab L (pulseLeading T a (p+1)))
      (pulseSecond w S B A T a L (p+1) + (if p+1 ≤ 5 then v else freeFlight (L*T) v)) Z)
    (hPath : PulsePowerLetterPath w S B A T a L b K q d p (X p) Z α) :
    PulsePowerRun w S B A T a L b K q d (p+1) Y v
      (Function.update X (p+1) Z) (Function.update θ p α) := by
  refine ⟨(Function.update_of_ne (by omega) _ _).trans h.start, ?_, ?_⟩
  · intro j hj
    rcases hj.eq_or_lt with rfl | hj
    · rw [Function.update_self]
      exact hZ
    rw [Function.update_of_ne hj.ne]
    exact (h.jet j (by omega)).mono hL hG
  · intro j hj
    rw [Function.update_of_ne hj.ne]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hj
    · rw [Function.update_self, Function.update_self]
      exact hPath
    rw [Function.update_of_ne (by omega : j+1 ≠ p+1), Function.update_of_ne hj.ne]
    exact (h.path j hj).mono hL hG

private theorem pulsePowerJet_second_congr {L b G : ℝ} {q : ℕ} {u v v' X : Amp}
    (h : PulseJet L b G q u v X) (hv : v =ᵐ[volume] v') : PulseJet L b G q u v' X := by
  refine ⟨h.valid, h.support, h.linear, amplitude_of_ae_eq h.second hv, h.firstError, ?_⟩
  have he : X - b • u - b^2 • v =ᵐ[volume] X - b • u - b^2 • v' :=
    hv.mono fun k hk => by simp only [Pi.sub_apply, Pi.smul_apply, hk]
  rw [← normAmp_ae_eq he]
  exact h.secondError

private theorem pulsePowerColour_velocity {P : WickVertexCubeFamily N} {R : WickShellRamp}
    {ρ : ℝ → ℝ} {w : SplittingWindows N c} {S : Sectors H} {B : ℕ → Op H}
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (hB : PulseContacts P R ρ w S B) {L : ℝ} (hL : 1 ≤ L) {r : ℕ} (hr : 2 ≤ r)
    {u : Amp} (hu : Amplitude u) (hSupp : ∀ k ∉ pulseRegion L 2, u k = 0) (i : Fin 2) :
    idealColourVelocity S c (pulseContactBlock S B (pulseIndices w L r i)) hu =ᵐ[volume]
      idealColourVelocity S c (pulseContactBlock S B (pulseIndices w L 2 i)) hu := by
  have hSubset : pulseIndices w L 2 i ⊆ pulseIndices w L r i := by
    intro n hn
    obtain ⟨hRange, hParity, k, hk⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hRange, hParity, ⟨k, hk.1, pulseRegion_mono hL hr hk.2⟩⟩
  have hUnused (n : ℕ) (hn : n ∈ pulseIndices w L r i) (hNot : n ∉ pulseIndices w L 2 i) :
      ¬ (idealColourLocalRegion w n ∩ pulseRegion L 2).Nonempty := by
    intro he
    obtain ⟨hRange, hParity, _⟩ := Finset.mem_filter.mp hn
    exact hNot (Finset.mem_filter.mpr ⟨hRange, hParity, he⟩)
  exact (pulseContactBlock_stable hρ₀ hρ₁ hB hSubset hUnused hu hSupp).2.1.symm

set_option maxHeartbeats 2500000 in
/-- Build any prefix of the eleven-letter pulse with one subpower cost
uniform over the contacts, entering jet, and allowed signed strengths. -/
theorem pulsePowerRun_exists (P : WickVertexCubeFamily N) (R : WickShellRamp)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) (S : Sectors H) (A : Shear c) (B₀ : WhiteBasis)
    (T : ℝ) {a : Amp} (ha : Annular a) (q : ℕ) (hq : 2 ≤ q) (d : ℕ) (hd : 2 ≤ d)
    {G₀ : ℝ → ℝ} (hG₀ : subpower atTop id G₀ 0) (p : ℕ) (hp : p ≤ 11) :
    ∃ G : ℝ → ℝ, subpower atTop id G 0 ∧
      ∀ᶠ L : ℝ in atTop, 1 ≤ G L ∧ ∀ {B}, PulseContacts P R ρ w S B →
        ∀ {b : ℝ}, |b| ≤ L^(-(16:ℝ)/d) → ∀ {Y v : Amp}, PulseJet L b (G₀ L) q 0 v Y →
          ∃ X θ, PulsePowerRun w S B A T a L b (G L) q d p Y v X θ := by
  induction p with
  | zero =>
    have hAbs : subpower atTop id (fun L => |G₀ L|) 0 := by
      intro ε hε
      simpa only [abs_abs] using hG₀ ε hε
    let G (L : ℝ) := 1 + |G₀ L|
    refine ⟨G, freePrice_add (radialSubpower_const 1) hAbs, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    refine ⟨le_add_of_nonneg_right (abs_nonneg _), ?_⟩
    intro B hB b hb Y v hY
    refine ⟨fun _ => Y, fun _ => 0, rfl, ?_, fun j hj => by omega⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    have hCost : G₀ L ≤ G L :=
      (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
    simpa [pulseLeading, pulseSecond] using hY.mono (zero_le_one.trans hL) hCost
  | succ p ih =>
    obtain ⟨G,hG,hRun⟩ := ih (by omega)
    obtain ⟨δ,M,hδ,hM,hSupp⟩ := ha.2.2
    let F := normAmp a + 1
    have hF : 1 ≤ F := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    obtain ⟨I,hI,hDrift⟩ := idealImpulseDrift_annular A B₀ hδ hM.le
    obtain ⟨J,hJ,hPath⟩ := pulseRegion_path_power P R hρ hρ₀ hρ₁ w S (q+d*p) d hd hF
    obtain ⟨K₀,hK₀,hPrice⟩ := pulseIndices_norm P R hρ hρ₀ hρ₁ w S
    let K (L : ℝ) := K₀ * pulsePrefixPrice L (q+d*(p+1))
    have hK : subpower atTop id K 0 :=
      radialSubpower_mul (radialSubpower_const K₀) (pulsePrefixPrice_subpower _)
    refine ⟨_,pulse_jet_rate F hG hJ hI hK,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ),hRun,hDrift,hPath,pulseRegion_fixed (M := M) hδ,
      pulse_subpower_power d hd hG,pulseWidth_eventually (q+d*(p+1))]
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
    intro B hB b hb Y v hIn
    obtain ⟨X,θ,hX⟩ := hRun hB hb hIn
    have h := hX.jet p le_rfl
    obtain ⟨hLead,hLeadNorm,hLeadSupp⟩ := pulseLeading_data T ha.1 hSupp p
    have hu₀ : normAmp (pulseLab L (pulseLeading T a p)) ≤ normAmp a * L := by
      rw [pulseLab_norm hl hLead,mul_comm L]
      exact mul_le_mul_of_nonneg_right hLeadNorm hl.le
    have hu : normAmp (pulseLab L (pulseLeading T a p)) ≤ F*L :=
      hu₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hl.le)
    have hSmall' : G L * |b| ≤ 1 := by
      rw [← abs_of_nonneg (zero_le_one.trans hg)]
      exact (hSmall hb).trans (Real.rpow_le_one_of_one_le_of_nonpos hL
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)))
    have hx : normAmp (X p) ≤ F*L*|b| := h.bound hl.le hSmall' hu₀
    have hDepth : q+d*(p+1) = q+d*p+d := by rw [Nat.mul_succ, Nat.add_assoc]
    have hNext : q+d*p ≤ q+d*(p+1) := by rw [hDepth]; omega
    have hNext₂ : 2 ≤ q+d*(p+1) := by omega
    rcases innerPulse_cases hp with hKick | rfl | ⟨i,t,hs⟩
    · let e := innerPulseImpulseEdge T a L p
      have he : Amplitude e := innerPulseImpulseEdge_valid hl ha.1 hKick
      obtain ⟨hes,hbe⟩ := pulse_edge_support (T := T) (b := b) hl hFix ha.1 hSupp hKick
      have heN : normAmp e ≤ F*L := by
        unfold e
        rw [pulse_edge_norm hl ha.1 hKick,mul_comm L]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hl.le
      obtain ⟨Z,hZ,hOut⟩ := h.kick A hL (zero_le_one.trans hg) (abs_nonneg (I L)) hF hx hNext
        hNext₂ he hes heN (hDrift (line_valid he b) h.valid hbe)
      let α := idealImpulseAngle A L (dilate L⁻¹ (X p)) (b • e)
      refine ⟨_,_,hX.extend (Z := Z) (α := α) hl.le hg' ?_ ⟨fun _ => ⟨hZ,rfl⟩,?_,?_⟩⟩
      · have hIncoming : (if p+1 ≤ 5 then v else freeFlight (L*T) v) =
            (if p ≤ 5 then v else freeFlight (L*T) v) := by
          rcases hKick with rfl | rfl <;> rfl
        rw [pulseLeading_kick hl T a hKick, pulseSecond_kick w S B A T a L hKick, hIncoming,
          add_right_comm (pulseSecond w S B A T a L p) (idealImpulseDrift A e
            (pulseLab L (pulseLeading T a p)))]
        exact hOut.mono hl.le hc'
      · omega
      · intro i t ht
        rcases hKick with rfl | rfl <;> simp [innerPulseColourSlot] at ht
    · refine ⟨_,_,hX.extend (Z := freeFlight (L*T) (X 5)) (α := 0) hl.le hg' ?_
        ⟨by omega,fun _ => ⟨rfl,rfl⟩,fun {_ _} h => by simp [innerPulseColourSlot] at h⟩⟩
      rw [pulseLeading_wait hl T a, pulseSecond_wait,
        ite_eq_right (by decide : ¬ (5+1 : ℕ) ≤ 5), ← freeFlight_add_amp]
      exact (h.wait hL hNext (L*T)).mono hl.le hg'
    · have ht := (innerPulseColour_time hp hs).le
      obtain ⟨Z,hZ⟩ := hPath hB i ht hb h.valid h.support hx
      rw [← hDepth] at hZ
      have hOut := h.colour S hl (zero_le_one.trans hg) (zero_le_one.trans hK₁)
        (hPrice hB hL hSize i) hF hu hx ht hZ
      refine ⟨_,_,hX.extend (Z := Z.centre t) (α := -Z.action t) hl.le hg' ?_ ⟨?_,?_,?_⟩⟩
      · have hNot : p ≠ 5 := by
          rintro rfl
          simp [innerPulseColourSlot] at hs
        have hIncoming : (if p+1 ≤ 5 then v else freeFlight (L*T) v) =
            (if p ≤ 5 then v else freeFlight (L*T) v) := by
          by_cases hp₅ : p ≤ 5
          · rw [ite_eq_left (show p+1 ≤ 5 by omega), ite_eq_left hp₅]
          · rw [ite_eq_right (show ¬ p+1 ≤ 5 by omega), ite_eq_right hp₅]
        have hSupp₂ := pulseLab_support hl hFix hLeadSupp
        have hVel :=
          (pulsePowerColour_velocity hρ₀ hρ₁ hB hL hNext₂ h.linear hSupp₂ i).trans
            (pulsePowerColour_velocity hρ₀ hρ₁ hB hL
              (show 2 ≤ pulseDepth (p+1) by unfold pulseDepth; omega) h.linear hSupp₂ i).symm
        rw [pulseLeading_colour hp hs, pulseSecond_colour w S B A h.linear hs, hIncoming]
        refine (pulsePowerJet_second_congr (hOut.mono hl.le hc) ?_)
        filter_upwards [hVel] with k hk
        simp only [Pi.add_apply, Pi.smul_apply, hk]
        abel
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
