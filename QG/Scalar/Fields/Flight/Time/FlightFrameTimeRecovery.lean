import QG.Scalar.Fields.Flight.Corrections.FlightFrameWeakPackets
import QG.Scalar.Fields.Flight.Corrections.FlightFramePacketSize
import QG.Scalar.Fields.Flight.Time.FlightFramePacketRecovery
import QG.Scalar.Fields.Flight.Corrections.FlightFrameNormalizedPlane
import QG.Scalar.Fields.Flight.Corrections.FlightFrameTerminalTest

/-! Recover the physical velocity in energy to the order required by
a differentiated time test, with one threshold for all orders. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Split" => Bool → Block
local notation "Model" => Space3 → Bool → Mat
local notation "Pair" => amplitudeSpace × amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {R : E → ℝ → Split} {U : Out} {V : In}

private theorem time_size
    (hVU : ∀ u, V (U u) = u) (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    {F : E → Space3 → Model} {a : Model} (hR : FlightFrameSplit I 1 R F a)
    {n : ℕ} {v : E → ℝ → (Slots) → Pair} (hv : FlightFrameMarch K U R n v) :
    ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      ‖(v t l u).1‖ ≤ C*L ∧ ‖(v t l u).2‖ ≤ C*L*l^2 := by
  obtain ⟨N,C,hC,size⟩ := flight_frame_packet_size V hI hK hKI hR
    (v := fun t l u => U (v t l u).1) hv.1
  obtain ⟨M,D,hD,defect⟩ := FlightFrameTestBound.collect (r := fun _ => 0)
    (fun i => (hv.2 i).lower (Nat.zero_le n))
  let B := ‖V‖ * D
  have hCB : C ≤ C+B := le_add_of_nonneg_right (mul_nonneg (norm_nonneg V) hD)
  refine ⟨max N M,C+B,hC.trans hCB,?_⟩
  intro t ht l hl p hp hp' u L hL hu
  obtain ⟨h₀,h₁⟩ := size t ht hl p hp hp' hL (u := u) (fun i => (hu i).lower (le_max_left ..))
  rw [hVU] at h₀
  refine ⟨h₀.trans (mul_le_mul_of_nonneg_right hCB hL),?_⟩
  let d := flightFrameRemainder U (R t l) l (v t l u)
  have hd : ‖d‖ ≤ D * L := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hD hL)).mpr
    intro i
    simpa only [pow_zero,mul_one] using
      defect t ht hl p hp hp' hL (u := u) (fun j => (hu j).lower (le_max_right ..)) i
  have hl₀ : 0 < l := by linarith
  have hV : ‖(l:ℂ)^2 • V d‖ ≤ B*L*l^2 := by
    rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hl₀.le,mul_comm]
    refine mul_le_mul_of_nonneg_right ((V.le_opNorm d).trans ?_) (sq_nonneg l)
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg V)).trans_eq (mul_assoc ..).symm
  have he : (v t l u).2 = (l:ℂ)^2 • V (flightFrameRealAct (R t l) (U (v t l u).1)) -
      (l:ℂ)^2 • V d := by
    dsimp only [d,flightFrameRemainder]
    rw [map_sub,map_smul,hVU,smul_sub,smul_smul,← mul_pow,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hl₀.ne'),one_pow,one_smul,sub_sub_cancel]
  rw [he,add_mul,add_mul]
  exact (norm_sub_le ..).trans (add_le_add h₁ hV)

theorem flight_frame_time_recovery {c : Constants} (F : EinsteinFlow c)
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ {I K : Set E} {y : E → Amp},
      IsOpen I → IsCompact K → K ⊆ I →
      (∀ t ∈ I, SmoothEnergy (y t) ∧ xNorm 6 (y t) < r) →
      (∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) →
      let H := fun t => baseDensityValues c (y t) (F.base.lift (y t))
      let z := fun t => flightFrameBase c (y t) (F.base.lift (y t))
      (∀ t ∈ I, ∀ x, ∃ ψ > (0:ℝ), (H t x).metric = ψ^4 • (1:Mat3)) →
      (∀ i j, FlightFrameAtInfinity I (fun t => flightFrameJetEntry c (z t) i j)
        (flightFrameJetEntry c (fun _ => (flatValues.coords,0)) i j 0)) →
      (∀ i j, FlightFrameSeparable I (fun t x k => flightFramePlaneN c (H t x) k i j)
        (fun k => flightFramePlaneN c flatValues k i j)) →
      ∀ n : ℕ, ∀ {v : E → ℝ → (Slots) → Pair},
      FlightFrameMarch K U (fun t => flightFrameNormalized c (z t) (H t) (3*n+33))
        (2*n+20+5) v →
      ∃ N : ℕ, ∃ C ≥ (1:ℝ), ∀ t ∈ K, ∀ {l : ℝ}, 2 ≤ l →
      ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 → ∀ {u : Slots} {L : ℝ}, 0 ≤ L →
      (∀ i, FlightFrameMoment l p N (u i) L) →
      let a := v t l u
      ‖a.1‖ ≤ C*L ∧ ‖a.2‖ ≤ C*L*l^2 ∧
      normAmp (flightFrameRestore c l a.2 -
        vectorField (F.gradient.linearization (y t) (flightFrameRestore c l a.1))) ≤
          C*L*(l⁻¹)^n := by
  obtain ⟨δ,hδ,D,hD,recover⟩ := flight_frame_packet_recovery F.gradient
  filter_upwards [flight_frame_fourier_price (E := E) F.base hU hV,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min hδ F.gradient.positive))] with r hPrice hr
  intro I K y hI hK hKI hy hc H z hH hA hN n v hv
  have lower (t) (ht : t ∈ I) {m : ℕ} (hm : m ≤ 6) : xNorm m (y t) < r :=
    (lower_X hm ((hy t ht).1 6)).2.trans_lt (hy t ht).2
  have hz (t : E) (_ : t ∈ I) (x : Space3) :
      ∃ A : DensityRates, z t x = ((H t x).coords,A.entry) :=
    ⟨baseDensityRates c (y t) (F.base.lift (y t)) x,rfl⟩
  have hm : 3*(2*n+20)+7 ≤ 2*(3*n+33+1) := by omega
  obtain ⟨N,C,hC,h⟩ := hv.price hU hV hVU hI hK hKI hH hz hA hN hm
  obtain ⟨A,hA₀,g⟩ := hPrice hI (fun t ht => ⟨(hy t ht).1,(lower t ht (by decide)).le⟩) hc hK hKI
  obtain ⟨m,B,hB,size⟩ := time_size hVU hI hK hKI
    (flight_frame_normalized_plane hI hH hz hA hN _) hv
  let M := max (A*C) B
  have hM : 1 ≤ M := hB.trans (le_max_right ..)
  have hDM : M ≤ D*M := le_mul_of_one_le_left (zero_le_one.trans hM) hD
  refine ⟨max N m,D*M,hM.trans hDM,?_⟩
  intro t ht l hl p hp hp' u L hL hu a
  have hy₀ := hy t (hKI ht)
  have hr' : r < min δ F.gradient.radius := hr
  have hSmall := (lower t (hKI ht) (m := 4) (by decide)).trans (lt_min_iff.mp hr').1
  have hBall : inBall F.gradient.radius (y t) :=
    ⟨hy₀.1 2,(lower t (hKI ht) (by decide)).trans (lt_min_iff.mp hr').2⟩
  have hL' := mul_nonneg (zero_le_one.trans hM) hL
  obtain ⟨h₁,h₂⟩ := size t ht hl p hp hp' hL (u := u) (fun i => (hu i).lower (le_max_right ..))
  have hBL : B*L ≤ M*L := mul_le_mul_of_nonneg_right (le_max_right ..) hL
  have h₁' : ‖a.1‖ ≤ M*L := h₁.trans hBL
  have h₂' : ‖a.2‖ ≤ M*L*l^2 := h₂.trans (mul_le_mul_of_nonneg_right hBL (sq_nonneg l))
  have hML := mul_le_mul_of_nonneg_right hDM hL
  refine ⟨h₁'.trans hML,h₂'.trans (mul_le_mul_of_nonneg_right hML (sq_nonneg l)),?_⟩
  rw [mul_assoc D M]
  apply recover hBall hy₀.1 hSmall.le n hl hL' h₁' h₂'
  have weak := g t ht hl (mul_nonneg (zero_le_one.trans hC) hL) _ _ _
    (h t ht hl p hp hp' hL (u := u) (fun i => (hu i).lower (le_max_left ..)))
  rw [← mul_assoc A C] at weak
  have hl₀ : 0 < l := by linarith
  exact weak.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left ..) hL) (by positivity))

end QG.Scalar.Fields
