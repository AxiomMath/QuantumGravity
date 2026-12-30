import QG.Scalar.Scattering.Delay.FieldDelayMeshAssembly
import QG.Scalar.Scattering.Delay.FieldDelayMeshQuartic
import QG.Scalar.Scattering.Transport.FieldTotalRadial

/-! Field action of the two actual delay mesh flows and their ordered pulse. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialDelay LogMass

open private Piece P circleMeshPiece from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private circleMeshGenerator circleMeshGenerator_skew circleMeshGenerator_support
  from QG.Scalar.Scattering.Delay.DelayCanonicalPulse
open private activeMeshGenerator activeMeshGenerator_skew activeMeshGenerator_support
  delayPna_low_count from QG.Scalar.Scattering.Delay.DelayPhysicalPulse
open private delayPulsePiece delayPulsePiece_unitary delayPulsePiece_support
  from QG.Scalar.Scattering.Delay.DelayPulseAssembly
open private fieldDelayMeshIsometry fieldDelayMeshRun fieldDelayActiveMeshGenerator
  from QG.Scalar.Scattering.Delay.FieldDelayMeshAssembly
open private delayOccupation delayOccupation_adjoint fieldDelayFixedQuartic
  from QG.Scalar.Scattering.Delay.FieldDelayMeshQuartic

variable {c : Constants} {x : Realized c} {M : UpperMesh}
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem delayCarrier_wave_congr {ϑ : Cutoff} {w : ℕ → Option ℝ} (T : Carrier x ϑ w)
    (m : ℕ) {u v : x.H.E} (h : x.F.wave m u =ᵐ[volume] x.F.wave m v) :
    x.F.wave m (T.op u) =ᵐ[volume] x.F.wave m (T.op v) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hu : Ordered (x.F.wave (2+k) u) := ⟨(x.F.valid _ u).1, (x.F.valid _ u).2.2⟩
    exact (T.wave _ u).trans ((occupationCartesianRadialTransform_congr c ϑ (T.widthValid _) hu h).trans
      (T.wave _ v).symm)
  · exact (T.wave_small (lt_of_not_ge hm) u).trans (T.wave_small (lt_of_not_ge hm) v).symm

private theorem delayCarrier_occupation {ϑ : Cutoff} {w : ℕ → Option ℝ} (T : Carrier x ϑ w)
    (n : ℕ) : T.op * delayOccupation x n = delayOccupation x n * T.op := by
  ext v : 1
  apply wave_extensionality x.F
  intro m
  let N := delayOccupation x n
  let S : Boson.Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  change x.F.wave m (T.op (N v)) =ᵐ[volume] x.F.wave m (N (T.op v))
  have hv := x.F.count {(n : ℝ)} (measurableSet_singleton _) m v
  have ht := x.F.count {(n : ℝ)} (measurableSet_singleton _) m (T.op v)
  by_cases hm : m = n
  · subst m
    have h₁ : x.F.wave n (N v) =ᵐ[volume] x.F.wave n v := by
      filter_upwards [hv] with z hz
      change x.F.wave n (x.F.number.P {(n : ℝ)} v) z = x.F.wave n v z
      simpa only [mem_singleton_iff, ite_true] using hz
    have h₂ : x.F.wave n (N (T.op v)) =ᵐ[volume] x.F.wave n (T.op v) := by
      filter_upwards [ht] with z hz
      change x.F.wave n (x.F.number.P {(n : ℝ)} (T.op v)) z = x.F.wave n (T.op v) z
      simpa only [mem_singleton_iff, ite_true] using hz
    exact (delayCarrier_wave_congr T n h₁).trans h₂.symm
  · have hcast : (m : ℝ) ≠ n := by exact_mod_cast hm
    have h₁ : x.F.wave m (N v) =ᵐ[volume] 0 := by
      filter_upwards [hv] with z hz
      change x.F.wave m (x.F.number.P {(n : ℝ)} v) z = 0
      simpa only [mem_singleton_iff, hcast, ite_false, Pi.zero_apply] using hz
    have h₂ : x.F.wave m (N (T.op v)) =ᵐ[volume] 0 := by
      filter_upwards [ht] with z hz
      change x.F.wave m (x.F.number.P {(n : ℝ)} (T.op v)) z = 0
      simpa only [mem_singleton_iff, hcast, ite_false, Pi.zero_apply] using hz
    have hz := Fields.wave_zero S m
    exact (delayCarrier_wave_congr T m (h₁.trans hz.symm)).trans (by
      rw [map_zero]
      exact hz.trans h₂.symm)

private theorem fieldDelayCircleGenerator_of_close (p : Packets x) (A : CollisionData)
    (d : Design c M) (ϑ : Cutoff) (n : ℕ) (a : ℤ) (out : Bool)
    (hL : FieldAction out (fieldFamilies x) (fieldFamilies x) (Lna x d n a)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (delayCircleGenerator p A d ϑ n a) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    let P₀ := Pna x d (2+k) a
    let N := delayOccupation x (2+k)
    let T := (delayPieceCarrier x d ϑ).op
    let K := delayPieceQuartic p A d (2+k) a
    have hNP : N * P₀ = P₀ := ContinuousLinearMap.ext (delayPna_numberProjection x d (2+k) a)
    have hPN : P₀ * N = P₀ := by
      have h := congrArg ContinuousLinearMap.adjoint hNP
      simpa only [show (N * P₀).adjoint = P₀.adjoint * N.adjoint from adjoint_comp _ _,
        show P₀.adjoint = P₀ from (delayPna_selfAdjoint x d (2+k) a).adjoint_eq,
        show N.adjoint = N from delayOccupation_adjoint x (2+k)] using h
    have hTN : T * N = N * T := delayCarrier_occupation (delayPieceCarrier x d ϑ) (2+k)
    have hPTN : P₀ * T * N = P₀ * T := by rw [mul_assoc, hTN, ← mul_assoc, hPN]
    have hNTP : N * T * P₀ = T * P₀ := by rw [← hTN, mul_assoc, hNP]
    have he₁ : P₀ * (T * (N * K * N)) * P₀ = P₀ * (T * K) * P₀ := by
      calc
        _ = (P₀ * T * N) * K * (N * P₀) := by simp only [mul_assoc]
        _ = _ := by rw [hPTN, hNP, mul_assoc P₀ T K]
    have he₂ : P₀ * ((N * K * N) * T) * P₀ = P₀ * (K * T) * P₀ := by
      calc
        _ = (P₀ * N) * K * (N * T * P₀) := by simp only [mul_assoc]
        _ = _ := by rw [hPN, hNTP]; simp only [mul_assoc]
    have he : P₀ * (T * (N * K * N) + (N * K * N) * T) * P₀ =
        P₀ * (T * K + K * T) * P₀ := by
      simp only [mul_add, add_mul, he₁, he₂]
    have hp := fieldDelayPna x d (2+k) a out
    have ht := fieldTotalRadial (delayPieceCarrier x d ϑ) out
    have hk : FieldAction out (fieldFamilies x) (fieldFamilies x) (N * K * N) :=
      fieldDelayFixedQuartic p A ϑ d.windows (delayPieceEnergyCap c d.windows (2+k) a) k out
    have hl := (FieldAction.one out (fieldFamilies x)).sub hL
    have h := ((hp.mul ((ht.mul hk).add (hk.mul ht))).mul hp).smul (-1 / 4 : ℂ)
    have h' := (hl.mul h).mul hl
    change FieldAction out (fieldFamilies x) (fieldFamilies x)
      ((1 - Lna x d (2+k) a) * ((-1 / 4 : ℂ) • (P₀ * (T * K + K * T) * P₀)) * (1 - Lna x d (2+k) a))
    rw [← he]
    exact h'
  · have hP := delayPna_low_count (x := x) d n a (lt_of_not_ge hn)
    simpa only [delayCircleGenerator, delayTotalUnsandwiched, hP, zero_mul, mul_zero, smul_zero, sub_self]
      using (FieldAction.one out (fieldFamilies x)).sub (FieldAction.one out _)

/-- The installed circle mesh flow preserves the field families at each signed parameter. -/
theorem fieldDelayCircleMesh_of_close (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (out : Bool)
    (hL : ∀ n a, FieldAction out (fieldFamilies x) (fieldFamilies x) (Lna x d n a)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (delayCircleMesh p A d ϑ s)) := by
  refine fieldDelayMeshIsometry d (circleMeshPiece p A d ϑ s)
    (fun i => delayCircleEvolution_unitary p A d ϑ i.1 i.2 s)
    (fun i => delayCircleEvolution_piece p A d ϑ i.1 i.2 s) out ?_
  intro i
  unfold circleMeshPiece
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  exact fieldFamilies_exp ((fieldDelayCircleGenerator_of_close p A d ϑ i.1 i.2 out (hL i.1 i.2)).smul _)

theorem fieldDelayCanonicalSecond_of_close (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (s : ℝ) (out : Bool)
    (hL : ∀ n a, FieldAction out (fieldFamilies x) (fieldFamilies x) (Lna x d n a)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp ((delayCanonicalPulse p A d ϑ).second.run s)) :=
  fieldDelayMeshRun d (circleMeshGenerator p A d ϑ) (circleMeshGenerator_skew p A d ϑ)
    (circleMeshGenerator_support p A d ϑ) s out
    (fun i => fieldDelayCircleGenerator_of_close p A d ϑ i.1 i.2 out (hL i.1 i.2))

/-- Both orientations of the installed physical pulse preserve the field families. -/
theorem fieldDelayPhysicalPulse_of_close (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (inverse out : Bool)
    (hL : ∀ n a, FieldAction out (fieldFamilies x) (fieldFamilies x) (Lna x d n a)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp (if inverse then (delayPhysicalPulse p A d ϑ).symm else delayPhysicalPulse p A d ϑ)) := by
  let X := activeMeshGenerator p A d ϑ
  let hX := activeMeshGenerator_skew p A d ϑ
  let hP := activeMeshGenerator_support p A d ϑ
  have h : FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp (delayPulseMesh p A d ϑ X hX hP inverse)) := by
    refine fieldDelayMeshIsometry d (delayPulsePiece p A d ϑ X inverse)
      (delayPulsePiece_unitary p A d ϑ X hX inverse)
      (delayPulsePiece_support p A d ϑ X hP inverse) out fun i => ?_
    have hx := fieldDelayActiveMeshGenerator p A d ϑ out i
    have hc := fieldDelayCircleGenerator_of_close p A d ϑ i.1 i.2 out (hL i.1 i.2)
    have hcircle (s : ℝ) :
        FieldAction out (fieldFamilies x) (fieldFamilies x) (circleMeshPiece p A d ϑ s i) := by
      unfold circleMeshPiece
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
      exact fieldFamilies_exp (hc.smul _)
    cases inverse
    · exact (hcircle (-1)).mul (fieldFamilies_exp hx)
    · have hneg : FieldAction out (fieldFamilies x) (fieldFamilies x) (-X i) := by
        simpa only [neg_one_smul] using hx.smul (-1 : ℂ)
      exact (fieldFamilies_exp hneg).mul (hcircle 1)
  cases inverse
  · exact h
  · simpa only [delayPhysicalPulse, ite_true, delayPulseMesh_inverse, Bool.not_false] using h

theorem fieldDelayCanonicalPulse_of_close (p : Packets x) (A : CollisionData) (d : Design c M)
    (ϑ : Cutoff) (inverse out : Bool)
    (hL : ∀ n a, FieldAction out (fieldFamilies x) (fieldFamilies x) (Lna x d n a)) :
    FieldAction out (fieldFamilies x) (fieldFamilies x)
      (unitaryOp (if inverse then (delayCanonicalPulse p A d ϑ).apply.symm else
        (delayCanonicalPulse p A d ϑ).apply)) := by
  rw [delayCanonicalPulse_apply]
  exact fieldDelayPhysicalPulse_of_close p A d ϑ inverse out hL

end QG.Scalar.Scattering
