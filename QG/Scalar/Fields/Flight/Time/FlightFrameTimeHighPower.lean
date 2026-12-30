import QG.Scalar.Fields.Flight.Screen.FlightFramePower
import QG.Scalar.Fields.Flight.Columns.FlightFrameMomentAlgebra
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm

/-! Fixed-scale physical weight bounds for the exponential of a moment-preserving generator. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry
open private normAmp_componentwise from QG.Scalar.Geometry.Radial.Mesh.RadialMeshPhysicalNorm

set_option autoImplicit false

attribute [local instance] flightFrameTopology
local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

theorem flight_frame_time_high_power {U : Out}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D ≥ (0:ℝ), ∀ A : FrameOp,
      (∀ {u : amplitudeSpace} {B : ℝ}, 0 ≤ B →
        (∀ i, FlightFrameMoment 2 0 m (U u i) B) →
        ∀ j, FlightFrameMoment 2 0 m (U (A u) j) (C * B)) →
      let w := fun k => flightFrameOffset 2 0 k ^ m
      ∀ {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
        amplitudePoint hg = (NormedSpace.exp A) (amplitudePoint hf) →
        Amplitude (weightedAmp f w) →
        Amplitude (weightedAmp g w) ∧ normAmp (weightedAmp g w) ≤ D * normAmp (weightedAmp f w) := by
  let M := Real.sqrt (Fintype.card Component) * C
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) hC
  refine ⟨Real.exp M, (Real.exp_pos _).le, ?_⟩
  intro A hA w f g hf hg he hw
  refine flight_frame_power A w hM ?_ hf hg he hw
  intro x y hx hy hxy hxW
  let F := weightedAmp x w
  let G := weightedAmp y w
  have hFNonneg : 0 ≤ normAmp F := Real.sqrt_nonneg _
  have hRead {z : Amp} (hz : Amplitude z) (i : Component) :
      ⇑(U (amplitudePoint hz) i) =ᵐ[volume] fun k => z k i :=
    (hU (amplitudePoint hz) i).trans ((frameRep_ampLp hz).mono fun _ h => congrFun h i)
  have hInput (i : Component) : FlightFrameMoment 2 0 m (U (amplitudePoint hx) i) (normAmp F) := by
    apply (FlightFrameMoment.coe_iff (hRead hx i)).2
    change MemLp (fun k => F k i) 2 volume ∧ lpNorm (fun k => F k i) 2 volume ≤ normAmp F
    refine ⟨hxW.1 i, le_of_sq_le_sq ?_ hFNonneg⟩
    rw [normAmp_componentwise hxW.1]
    exact Finset.single_le_sum (fun a _ => sq_nonneg (lpNorm (fun k => F k a) 2 volume))
      (Finset.mem_univ i)
  have hOutput (i : Component) :
      MemLp (fun k => G k i) 2 volume ∧ lpNorm (fun k => G k i) 2 volume ≤ C * normAmp F := by
    have h := hA hFNonneg hInput i
    rw [← hxy] at h
    exact (FlightFrameMoment.coe_iff (hRead hy i)).1 h
  have hMem (i : Component) : MemLp (fun k => G k i) 2 volume := (hOutput i).1
  refine ⟨⟨hMem, ?_⟩, ?_⟩
  · filter_upwards [hy.2] with k hk
    change Screen k (w k • y k)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact screen_smul _ hk
  · change normAmp G ≤ M * normAmp F
    apply le_of_sq_le_sq _ (mul_nonneg hM hFNonneg)
    calc
      normAmp G ^ 2 = ∑ i, lpNorm (fun k => G k i) 2 volume ^ 2 := normAmp_componentwise hMem
      _ ≤ ∑ _i : Component, (C * normAmp F) ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ lpNorm_nonneg (hOutput i).2 2
      _ = _ := by
        dsimp only [M]
        simp only [mul_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QG.Scalar.Fields
