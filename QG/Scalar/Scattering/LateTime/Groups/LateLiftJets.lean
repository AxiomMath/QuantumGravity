import QG.Scalar.Scattering.LateTime.Angles.LateAngularJets

/-! Both sides of the PV comparison at one active arity. Pull out
a single polynomial before summing over the physical bands. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

theorem late_wave_price_mono {a b : ℕ} {C J D μ : ℝ}
    (hμ : μ ∈ Ioc (0 : ℝ) 1) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hJ : C ≤ J) (hab : a ≤ b) : C*D/μ^a ≤ J*D/μ^b :=
  div_le_div₀ (mul_nonneg (hC.trans hJ) hD) (mul_le_mul_of_nonneg_right hJ hD)
    (pow_pos hμ.1 _) (pow_le_pow_of_le_one hμ.1.le hμ.2 hab)

set_option maxHeartbeats 850000 in
theorem late_lift_jets (A : CollisionData) (c : Constants) (ϑ : Cutoff) (d : Data)
    (hR : A.Rs ≤ 1/2) (m l n L : ℕ) (hp : LateRestPrices A c d m l) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ᶠ B in 𝓝[>] (0 : ℝ),
    ∀ {x : Realized c} {p : Packets x} {N : ℕ} {E μ D : ℝ} {u : x.H.E},
      2+m+n ≤ L → 2+m+n ≤ N → E < B → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      LateWave x L E μ D u →
      ∀ H : ∀ j, LateLift p (block d A c j (2+m) (2+l)) B n,
      ∃ F : ℕ → ℝ, (∀ j, (H j).Jets ϑ N u (C*D/μ^b) (F j)) ∧
        Summable F ∧ (∑' j, F j) ≤ C*D/μ^b := by
  obtain ⟨e,he,k,J,hJ,hrest⟩ := hp
  obtain ⟨a,I,hI,hin⟩ := late_wave_incident_jets c ϑ m n
  obtain ⟨b,K,hK,hout⟩ := late_angular_jets A c ϑ hR m l n
  let r := min 1 c.hbar / 4
  have hr : 0 < r := by unfold r; positivity [c.quantum]
  let V := K*J/r^k
  have hV : 0 ≤ V := by unfold V; positivity
  refine ⟨a+(b+2*k),I+V,add_nonneg hI hV,?_⟩
  have hcap : 0 < min 1 (c.mass * Real.exp (-((L : ℝ)^2))) := by
    positivity [planck_pos c]
  filter_upwards [Ioo_mem_nhdsGT he,Ioo_mem_nhdsGT hcap] with B h₁ h₂
  intro x p N E μ D u hL hN hE hμ hD hu H
  have hB := (le_min_iff.mp h₂.2.le).2
  have hgate : E ≤ gateActiveCap c B n := by rw [late_gate_cap hB (by omega)]; exact hE.le
  obtain ⟨F,hs,hf,hrow⟩ := hrest _ (late_leg_floor c hμ)
  obtain ⟨U,hw,hj⟩ := hu.cut hE hB hμ.1 (by omega) hN hL
  refine ⟨fun j => K*D/μ^b*F j,?_,hs.mul_left _,?_⟩
  · intro j
    refine ⟨fun s => (hin hL hN hE h₂.2.le hμ hD hu s).mono
      (late_wave_price_mono hμ hD hI (le_add_of_nonneg_right hV) (by omega)),?_⟩
    intro s i j'
    exact hout d j (hE.le.trans (le_min_iff.mp h₂.2.le).1) (hE.trans h₁.2).le
      hgate hμ hD hw hj (hrow j) s i j' ((H j).slot i j')
  rw [tsum_mul_left]
  calc
    _ ≤ K*D/μ^b * (J/(r*μ^2)^k) := mul_le_mul_of_nonneg_left hf (by positivity [hμ.1])
    _ = V*D/μ^(b+2*k) := by
      unfold V
      rw [mul_pow, pow_add μ, pow_mul μ]
      ring
    _ ≤ _ := late_wave_price_mono hμ hD hV (le_add_of_nonneg_left hI) (by omega)

end QG.Scalar.Scattering
