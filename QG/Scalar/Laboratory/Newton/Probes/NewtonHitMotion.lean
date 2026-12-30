import QG.Scalar.Laboratory.Newton.Probes.NewtonHitProfile
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitReplace
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitScale
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTests

/-! Position on the actual partial trajectories. The detector is chosen
on the entrance before the fluctuation and both signed times. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open Canonical.RadialDelay (Bump Windows)
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : Bool → ℕ → ℕ → Op completedHilbert} {D : Bool → NewtonLocalGroup c}
    {C : ℝ} {near : ℕ → Op completedHilbert}

theorem newton_hit_label_norm {f : Amp} (hf : Amplitude f) {m : ℕ}
    (hw : Amplitude (weightAmp (labelWeight m) f)) :
    normAmp f ≤ normAmp (weightAmp (labelWeight m) f) := by
  have dom (p : Space3) : |(1:ℝ)| ≤ 1 * |labelWeight m p| := by
    rw [abs_one,one_mul,abs_of_nonneg (labelWeight_nonneg _ _)]
    exact labelWeight_ge_one _ _
  have one : weightAmp (fun _ => 1) f = f := by
    funext p
    exact one_smul ℂ (f p)
  simpa only [one,one_mul] using
    (weightAmp_budget hf measurable_const hw zero_le_one dom).2

/-- The same transfer handles fixed incident data and the moving
centres at both ends of a signed wait. -/
theorem newton_hit_follow {G : ℕ → Set (Op completedHilbert)}
    (hG : ∀ j P, P ∈ G j → IsStarProjection P)
    (ready : ∀ᶠ j : ℕ in atTop, NewtonHitPrepared c s visible stage K D (G j) j (near j))
    (hC : 0 ≤ C) (hidden : ∀ i, Hidden c visible (K i) C)
    (pos : Position c first near)
    {A b B R : ℝ} (hA : 0 < A) (hb : 0 < b) (hB : 0 < B) (hR : 1 ≤ R) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      normAmp (weightAmp (labelWeight 65) f) ≤ R * L^(1/4:ℝ) →
      (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖ + 1) f)).re + 1 ≤ A →
      b ≤ normAmp (toEnergy c f)^2 → normAmp (toEnergy c f)^2 ≤ B →
      ∀ v : completedHilbert.E, ‖v‖ ≤ 1 →
      (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4:ℝ)) →
      let u := completedSectors.scaling L (completedSectors.displacement (L • f) v)
      (∀ j, b/(8*c.mass)*L ≤ r j → r j ≤ (8*B/c.mass)*L →
        ∃ P ∈ G j, ‖u - P u‖ ≤ (L^8)⁻¹) →
      NewtonRayPosition c s visible first stage K near D L f v := by
  obtain ⟨j₀,prepared⟩ := eventually_atTop.mp ready
  have transfer := eventually_all.mpr fun i =>
    newton_hit_replace s (stage := stage) hC (hidden i) pos D i
  filter_upwards [newton_hit_scale c hb hB j₀, newton_hit_count D hA hR, transfer,
    eventually_gt_atTop (0:ℝ)] with L scale count move hL
  intro f hf hw h65 ha hLo hHi v hv hvG u choose i F T a t ht w j hj hd _ _ x hx
  let d := L * normAmp (toEnergy c f)^2
  let n := ⌈L^4⌉₊
  have time : |-1/c.hbar*t| ≤ c.hbar⁻¹ := by
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht.2).trans_eq
      (by rw [abs_div, abs_neg, abs_one, abs_of_pos c.quantum, one_div])
  have lo : b*L ≤ d := (mul_comm b L).trans_le (mul_le_mul_of_nonneg_left hLo hL.le)
  have hi : d ≤ B*L := (mul_le_mul_of_nonneg_left hHi hL.le).trans_eq (mul_comm _ _)
  obtain ⟨late,lower,upper,hn,cap,cost⟩ := scale lo hi j hd
  obtain ⟨P,hP,input⟩ := choose j lower upper
  obtain ⟨R,hR,hRQ,high,accurate⟩ :=
    prepared j late n ⟨hn,cap⟩ i P hP _ time
  have hu : ‖u‖ ≤ 1 := by simpa only [u,LinearIsometryEquiv.norm_map] using hv
  refine move i d j hj _ P R u (hG _ _ hP) hR hRQ hu input (count hf hw h65 ha hv hvG i time)
    (high.trans (mul_le_mul_of_nonneg_left cost zero_le_two)) ?_ x hx
  intro b'
  have h := accurate d hd b'
  exact ⟨h.1.trans cost, h.2.1.trans cost, h.2.2.trans cost⟩

variable {N q j₀ : ℕ} {ε : ℝ} {W : Windows} {cube : WickVertexCubeFamily N}
    {Z : Choice c cube q ε j₀ W}

/-- Choose a single distance profile for the literal two-colour
position tests and every nonzero incident energy neighbourhood. -/
theorem newton_hit_tests (rot : NewtonLocalRotation Z D)
    (g : Bump) (s : Schedule) (stage : ℕ → ℕ) (hC : 0 ≤ C)
    (hidden : ∀ i, Hidden c visible (K i) C)
    (acts : ∀ i l, visible ≤ l → ∀ n, ActsOnHidden c (outerHiddenBand_measurable c l) n (K i n l)) :
    ∃ space₀ : ℕ → ℝ, ∀ space : ℕ → ℝ, space₀ ≤ space → ∀ first,
      NewtonHitTests c s visible first stage K (nearTest c g space) D := by
  obtain ⟨G,hG,detect⟩ := newton_hit_detectors c
  obtain ⟨floor,good⟩ := newton_hit_profile rot g s stage hidden acts hG
  refine ⟨floor,?_⟩
  intro space hSpace first y hy hyPos
  obtain ⟨η,hη,entry⟩ := detect y hy hyPos
  refine ⟨η,hη,?_⟩
  intro A b B R hA hb hB hR
  have hm := mass_pos c
  have find := entry (b/(8*c.mass)) (8*B/c.mass) R (by positivity)
    (by positivity) (zero_lt_one.trans_le hR) 8
  have follow := newton_hit_follow (fun j P hP => ((hG j).2 P hP).1)
    (good space hSpace) hC hidden (nearTest_position c g space first) hA hb hB hR
  filter_upwards [find,follow] with L hit turn
  intro f hf hw he hNear h65 ha hLo hHi v hv hvN hvG
  apply turn hf hw h65 ha hLo hHi v hvN hvG
  intro j lower upper
  obtain ⟨P,hP,input⟩ := hit j lower upper f hf he
    ((newton_hit_label_norm hf (hw 65)).trans h65) hNear
  exact ⟨P,hP,input v hv hvN⟩

end QG.Scalar.Laboratory
