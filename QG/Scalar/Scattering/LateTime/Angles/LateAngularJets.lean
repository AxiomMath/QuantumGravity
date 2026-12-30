import QG.Scalar.Scattering.LateTime.Angles.LateAngularIntegral
import QG.Scalar.Scattering.LateTime.Angles.LateIncidentJets
import QG.Scalar.Scattering.LateTime.Groups.LateLift

/-! Price of a physical outgoing angular column at the actual
occupation cut. The only angular price used is the incident integral
of the first jet in the unit-rest chart. -/

noncomputable section
open Set MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

open private lowerClock_cutKernel from QG.Scalar.Scattering.LowerClock.LowerClockSlotBounds
open private LowerClockSlotBound from QG.Scalar.Scattering.LowerClock.LowerClockSlotForm

private theorem late_angular_price (r κ μ J K I F D : ℝ) (a b : ℕ) :
    let δ := r*μ^2
    let η := κ*δ^9
    J*(2*(K/η^a)*(I*D/δ^b*F))/η^7 =
      (2*J*K*I/(κ^(a+7)*r^(b+9*(a+7))))*D/μ^(2*(b+9*(a+7)))*F := by
  dsimp only
  rw [pow_mul μ, pow_add r b, pow_add (μ^2) b, pow_mul r 9, pow_mul (μ^2) 9,
    pow_add κ, pow_add (r^9), pow_add ((μ^2)^9)]
  simp only [mul_pow]
  ring

set_option maxHeartbeats 850000 in
theorem late_angular_jets (A : CollisionData) (c : Constants) (ϑ : Cutoff)
    (hR : A.Rs ≤ 1/2) (m l n : ℕ) :
    ∃ b : ℕ, ∃ C ≥ (0 : ℝ),
    ∀ (d : Data) (t : ℕ), let K := ActiveBands.block d A c t (2+m) (2+l)
    ∀ {x : Realized c} {p : Packets x} {u : x.H.E} {U : Sector (2+m+n)}
      {E e μ D B F : ℝ}, E ≤ 1 → E ≤ e → E ≤ B → μ ∈ Ioc (0 : ℝ) 1 → 0 ≤ D →
    x.F.wave (2+m+n) u =ᵐ[volume] U → LateWaveJet c U E μ D →
    LateRestRow K (lateLegFloor c μ) e F →
    ∀ (a : Spins n) (i : Spins (2+m)) (j : Spins (2+l)) {P : ℝ}
      (hc : LowerClockSlotBound p (lowerClock_cutKernel B K) n i j P),
    LateRadialJets ϑ l n (lateAngularColumn p (lowerClock_cutKernel B K) ϑ a i j hc u)
      (C*D/μ^b*F) := by
  obtain ⟨κ,hκ,b,I,hI,hi⟩ := late_angular_integral A c ϑ hR m l n
  obtain ⟨a,K,hK,hspin⟩ := late_outgoing_spin c ϑ l
  obtain ⟨J,hJ,hjet⟩ := late_radial_box_price ϑ l n
  let r := min 1 c.hbar / 4
  have hr : 0 < r := by unfold r; positivity [c.quantum]
  let C := 2*J*K*I/(κ^(a+7)*r^(b+9*(a+7)))
  refine ⟨2*(b+9*(a+7)),C,by unfold C; positivity [hκ.1],?_⟩
  intro d t W x p u U E e μ D B F hE he hB hμ hD hw hu hrow s i j P hc
  let δ := lateLegFloor c μ
  let η := κ*δ^9
  have hd : δ ∈ Ioc (0 : ℝ) 1 := late_leg_floor c hμ
  have hη : η ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hκ.1 (pow_pos hd.1 _),(late_output_floor_le hκ hd).trans hd.2⟩
  have hraw := late_cut_angular_input p ϑ hw hu hB s i j hc
    (measurable_lowerClock_block d A c t _ _ (by omega) (by omega) i j)
  have hbox : LateRadialBox ϑ l n
      (lateAngularColumn p (lowerClock_cutKernel B W) ϑ s i j hc u)
      η (2*(K/η^a)*(I*D/δ^b*F)) := by
    apply late_angular_box c ϑ hraw j
    intro z k v q hq hn
    exact (hspin hq hn hη (hi d t hE he hμ hD hu hrow s i j k v q hq hn) z j).box
  apply (hjet hη (by positivity [hη.1,hd.1,hrow.1]) _ hbox).mono
  exact (late_angular_price r κ μ J K I F D a b).le

end QG.Scalar.Scattering
