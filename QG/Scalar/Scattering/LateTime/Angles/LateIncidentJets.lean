import QG.Scalar.Scattering.LateTime.Angles.LateBoxSpin

/-! A single polynomial pays for every incoming section in the table.
The arity and spectator count are fixed before the mass cutoff. -/

noncomputable section
open Set MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass

theorem LateRadialJets.mono {ϑ : Cutoff} {m n : ℕ}
    {U : Spins (2+m) → RadialProductL2 (activeSpectatorRestMeasure m n)} {D F : ℝ}
    (h : LateRadialJets ϑ m n U D) (hDF : D ≤ F) : LateRadialJets ϑ m n U F := by
  obtain ⟨hD,a,b,μ,E,K,M,hμ,hE,hK,hc,hM,hd⟩ := h
  exact ⟨hD.trans hDF,a,b,μ,E,K,M,hμ,hE,hK,hc,hM,hd.trans (pow_le_pow_left₀ hD hDF _)⟩

set_option maxHeartbeats 600000 in
theorem late_incident_product (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} {u : x.H.E}
        {U : Sector (2+m+n)} {E μ D : ℝ}, E ≤ 1 → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
      x.F.wave (2+m+n) u =ᵐ[volume] U → LateWaveJet c U E μ D → ∀ a : Spins n,
      LateRadialBox ϑ m n (activeSpectatorRestHalfDensity ϑ m n u a)
        (lateLegFloor c μ) (C*D/(lateLegFloor c μ)^b) := by
  obtain ⟨J,hJ,hd⟩ := late_incident_density c ϑ m n
  obtain ⟨b,K,hK,hs⟩ := late_incoming_spin c ϑ m
  let C := (Fintype.card (Spins (2+m)) : ℝ) * (2*K*J)
  refine ⟨b,C,by unfold C; positivity,?_⟩
  intro x u U E μ D hE hμ hD hw hu a
  apply late_incident_box ϑ hw
  intro i k v q hq hne
  have hp (j : Spins (2+m)) := hs hq hne (late_leg_floor c hμ)
    (hd hE hμ hD hu (Fin.append j a) k v q hq hne) i j
  have h := LateRadialLine.sum hp
  have he : C*D/(lateLegFloor c μ)^b =
      (Fintype.card (Spins (2+m)) : ℝ) * (2*(K/(lateLegFloor c μ)^b)*(J*D)) := by
    unfold C
    ring
  rw [he]
  apply LateRadialLine.box
  convert h using 1
  funext y
  simp only [restWave,transport,invariant,Finset.mul_sum,lateDensityLine,Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 500000 in
/-- The incoming side of every band with the given two counts. The
physical gate is evaluated on the very same wave, including the
Gaussian count bound. -/
theorem late_wave_incident_jets (c : Constants) (ϑ : Cutoff) (m n : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ), ∀ {x : Realized c} {u : x.H.E}
        {L N : ℕ} {E B μ D : ℝ},
      2+m+n ≤ L → 2+m+n ≤ N → E < B → B ≤ min 1 (c.mass * Real.exp (-((L : ℝ)^2))) →
      μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D → LateWave x L E μ D u → ∀ a : Spins n,
      LateRadialJets ϑ m n
        (activeSpectatorRestHalfDensity ϑ m n (LowerClock.cut x B N u) a) (C*D/μ^b) := by
  obtain ⟨b,J,hJ,hp⟩ := late_incident_product c ϑ m n
  obtain ⟨K,hK,hbox⟩ := late_radial_box_price ϑ m n
  let r := min 1 c.hbar / 4
  have hr : 0 < r := by unfold r; positivity [c.quantum]
  refine ⟨2*(b+7),K*J/r^(b+7),by positivity,?_⟩
  intro x u L N E B μ D hL hN hE hB hμ hD hu a
  obtain ⟨U,hw,hj⟩ := hu.cut hE (le_min_iff.mp hB).2 hμ.1 (by omega) hN hL
  have hd := late_leg_floor c hμ
  have hb := hp (hE.le.trans (le_min_iff.mp hB).1) hμ hD hw hj a
  have h := hbox hd (by positivity [hd.1]) _ hb
  apply h.mono
  apply le_of_eq
  change K*(J*D/(r*μ^2)^b)/(r*μ^2)^7 = _
  rw [← mul_div_assoc,← div_mul_eq_div_div,← pow_add,mul_pow,← pow_mul]
  ring

end QG.Scalar.Scattering
