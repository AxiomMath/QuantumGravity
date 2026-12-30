import QG.Scalar.Dynamics.Radiation.PulseExpansion.PulseInnerSquare
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealColourUncutContact
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes

/-! Translation on the uncompressed contact at each fixed colour prefix.
The finite generator consumes the same reference column at both ends. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering Fields QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting
open private radialSubpower_const from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialRate
open private toAmp_zero from QG.Scalar.Fields.Operators.Restart

variable {c : Constants} {x : Realized c} {N : ℕ}

/-- One finite comoving order sufficient for rapid gain j on the
installed colour, including the energy and square cuts. -/
def pulseCutOrder (j : ℕ) : ℕ := 252 + 1000*(j+3)

private theorem pulseCut_order (j : ℕ) :
    (pulseCutOrder j : ℝ) = 252 + 1000*((↑(j+1:ℕ):ℝ)+2) := by
  unfold pulseCutOrder
  push_cast
  ring

/-- The uncompressed graph domain is that of an ordinary laboratory
power. One family T is chosen before L, all label and moment bounds,
and the required accuracy. -/
def PulseColourApprox (S : Sectors x.H) (w : SplittingWindows N c)
    (U : Fin 2 → ℕ → ℕ → Op x.H)
    (T : ℕ → Fin 2 → (((S.fock c.hbar).energy.power 253).domain →ₗ[ℂ] x.H.E)) : Prop :=
  ∀ (A : ℕ → ℝ) (j : ℕ), ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ i {v : x.H.E} {B : ℝ}, ‖v‖ ≤ B →
      (S.fock c.hbar).energy.graphBound (pulseCutOrder j) v (B*(L^(181/200:ℝ))^(pulseCutOrder j)) →
      ∀ {y}, PulseCentre c L A y →
      let u := S.scaling L (S.displacement (L • toAmp c y) v)
      ∃ hu : u ∈ ((S.fock c.hbar).energy.power 253).domain,
        ‖idealColourFinitePrefix w S U i M k u - T M i ⟨u,hu⟩‖ ≤ L^(-(j:ℝ))*B

set_option maxHeartbeats 1600000 in
/-- Both ordered limits are taken on the literal scheduled rows.
The contact remaining on T is `idealColourUncut_prefix_contact`. -/
theorem pulseColour_approx
    (P : WickVertexCubeFamily N) (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    (w : SplittingWindows N c) {W : Canonical.RadialDelay.Windows} {j₀ : ℕ}
    (hw : Scheduled W j₀ w) (S : Sectors x.H) (U : Fin 2 → ℕ → ℕ → Op x.H)
    (hRows : ∀ (i : Fin 2) (k n : ℕ), IdealColourCutRow P R ρ w S ((2*w.C₁+1)*((k : ℝ)+1))
      n (w.cap n) (w.F n) (U i k n)) :
    let E := (S.fock c.hbar).energy
    ∃ (V : ℕ → ℕ → Op x.H) (T : ℕ → Fin 2 → ((E.power 253).domain →ₗ[ℂ] x.H.E)),
      (∀ k n : ℕ, let d := (2*w.C₁+1)*((k : ℝ)+1)
        IdealColourCutRow P R ρ w S d n (idealColourCutReferenceCap w d n)
          (idealColourCutReferenceProfile w d n) (V k n)) ∧
      (∀ M i (u : (E.power 253).domain),
        Tendsto (fun k => idealColourCutReferencePrefix w S V i M k (u : x.H.E))
          atTop (𝓝 (T M i u))) ∧ PulseColourApprox S w U T := by
  intro E
  obtain ⟨V,C,hC,hV,hCap,hZero⟩ := idealColourCut_installed_prefix P R hρ hρ₀ hρ₁ w hw S U hRows
  choose T b hb hlim hT hRate using
    idealColourUncut_prefix_limit_colours P R hρ hρ₀ hρ₁ w S V hV
  refine ⟨V,T,hV,hT,?_⟩
  intro A j
  let p := pulseCutOrder j
  have hp : 253 ≤ (p:ℝ) := by
    have h : 253 ≤ p := by unfold p pulseCutOrder; omega
    exact_mod_cast h
  obtain ⟨K,hK,hLab⟩ := pulseCentre_lab (c := c) S A p
  have hRapid := idealColourCut_prefix_rapid_finite w S U V hC hCap hZero (j+1)
    (radialSubpower_const K)
  filter_upwards [eventually_ge_atTop (2:ℝ), pulseCentre_square S c A (j+1+2), hRapid]
    with L hL hSquare hRapid
  have hL₁ : 1 ≤ L := by linarith
  have hL₀ := zero_lt_one.trans_le hL₁
  have hR : L^(181/200:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL₁ (by norm_num : (181/200:ℝ) ≤ 1)
  intro M
  have hKlim : Tendsto (fun k => b M k * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hlim M).mul_const K
  filter_upwards [hKlim.eventually_le_const (Real.rpow_pos_of_pos hL₀ (-((j:ℝ)+1)))]
    with k hk
  intro i v B hv hTop y hy u
  have hB := (norm_nonneg _).trans hv
  obtain ⟨z,hz,hn⟩ := id hTop
  have hPower : E.graphBound p u (K*B) :=
    hLab hL₁ hy hv ⟨z,hz,hn.trans (by gcongr)⟩
  obtain ⟨z',hz',hn'⟩ := id hPower
  obtain ⟨a,ha,haN⟩ := powerMono (S.energyScale c.quantum).nonnegative hp hz'
  refine ⟨ha.choose,?_⟩
  have hQ : ‖((relativeEntry_countSquareEnergy c.hbar).spectral S).P (Ici (L^(-1/8:ℝ))) u‖ ≤
      L^(-((↑(j+1:ℕ):ℝ)+2))*B := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      hSquare hy (N := pulseCutOrder j) (by unfold pulseCutOrder; omega) hv hTop
  have hFirst := hRapid i M k u hB (by rw [← pulseCut_order]; exact hPower) hQ
  rw [Nat.cast_add, Nat.cast_one] at hFirst
  have hSecond := hRate M i k ⟨u,ha.choose⟩ ha
  refine (norm_sub_le_norm_sub_add_norm_sub _ (idealColourCutReferencePrefix w S V i M k u) _).trans
    ((add_le_add hFirst (hSecond.trans (show b M k * ‖a‖ ≤ L^(-((j:ℝ)+1))*B from ?_))).trans ?_)
  · exact (mul_le_mul_of_nonneg_left (haN.trans hn') (hb M k)).trans
      ((mul_assoc (b M k) K B).ge.trans (mul_le_mul_of_nonneg_right hk hB))
  · rw [← two_mul]
    calc
      _ ≤ L * (L^(-((j:ℝ)+1))*B) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by
        rw [← mul_assoc]
        nth_rw 1 [← Real.rpow_one L]
        rw [← Real.rpow_add hL₀, show 1 + -((j:ℝ)+1) = -(j:ℝ) by ring]

end QG.Scalar.Dynamics.Radiation
