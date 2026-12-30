import QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftOrdinary

noncomputable section

open Set

namespace QG.Scalar.Integration.RegisteredImpulse

open ScalarModel Boson QG.Scalar.Dynamics.Radiation

set_option autoImplicit false

/-- Uniform graph bounds for both orientations of a fixed unitary transport
the ordinary impulse estimate to the conjugated action. -/
theorem transfer {c : Constants} (P : Unitary completedHilbert completedHilbert) :
    let S := completedSectors
    let E := (S.fock c.hbar).energy
    (∀ U ∈ ({P, P.symm} : Set (Unitary completedHilbert completedHilbert)),
      ∀ k : ℕ, 0 < k → ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L →
        ∀ {v z : completedHilbert.E}, Graph (E.power k) v z →
          E.graphBound k ((S.scaling L).symm (U (S.scaling L v))) (C * ‖z‖)) →
    ∀ {X : ℝ → ℝ → Unitary completedHilbert completedHilbert},
      OrdinaryBeforeBinding c S X →
        OrdinaryBeforeBinding c S (fun L t => (P.symm.trans (X L t)).trans P) := by
  intro S E hP X hX k hk ζ hζ
  obtain ⟨Cforward, hCforward, priceForward⟩ := hP P (Set.mem_insert _ _) k hk
  obtain ⟨Cinverse, hCinverse, priceInverse⟩ := hP P.symm (Set.mem_insert_of_mem _ (Set.mem_singleton _)) k hk
  obtain ⟨C, hC, price⟩ := hX k hk ζ hζ
  let Dforward := (2 : ℝ)^k * (Cforward + 1)
  let Dinverse := (2 : ℝ)^k * (Cinverse + 1)
  have hTwo : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hDforward : 1 ≤ Dforward :=
    one_le_mul_of_one_le_of_one_le hTwo (by linarith only [hCforward])
  have hDinverse : 1 ≤ Dinverse :=
    one_le_mul_of_one_le_of_one_le hTwo (by linarith only [hCinverse])
  refine ⟨Dforward * C * Dinverse, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hDforward hC) hDinverse, ?_⟩
  intro L hL t ht A hA v z E' hz
  let R := S.scaling L
  let inverse := (R.trans P.symm).trans R.symm
  let forward := (R.trans P).trans R.symm
  have hE : E.nonnegative := (S.energyScale c.quantum).nonnegative
  have hInput : 0 ≤ A + L^2 * t^2 :=
    add_nonneg (zero_le_one.trans hA) (mul_nonneg (sq_nonneg L) (sq_nonneg t))
  have hOutput : 0 ≤ A - 1 := sub_nonneg.mpr hA
  obtain ⟨w, hw, hwN⟩ := impulse_shift_of_power_bound hE hInput k inverse hCinverse
    (fun _ _ h => priceInverse hL h) hz
  obtain ⟨u, hu, huN⟩ := price L hL t ht A hA (inverse v) w hw
  obtain ⟨y, hy, hyN⟩ := impulse_shift_of_power_bound hE hOutput k forward hCforward
    (fun _ _ h => priceForward hL h) hu
  refine ⟨y, ?_, hyN.trans ?_⟩
  · simpa only [forward, inverse, R, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply] using hy
  · have hL₀ : 0 ≤ L := zero_le_one.trans hL
    have hRate : 0 ≤ C * (1 + L * t^2)^ζ :=
      mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg (by positivity) _)
    calc
      _ ≤ Dforward * (C * (1 + L * t^2)^ζ * ‖w‖) :=
        mul_le_mul_of_nonneg_left huN (zero_le_one.trans hDforward)
      _ ≤ Dforward * (C * (1 + L * t^2)^ζ * (Dinverse * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hwN hRate) (zero_le_one.trans hDforward)
      _ = _ := by ring

end QG.Scalar.Integration.RegisteredImpulse
