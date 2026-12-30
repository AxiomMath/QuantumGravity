import QG.Scalar.Scattering.Trees.Expansion.FastTreeRecovery
import QG.Scalar.Scattering.Trees.Expansion.FastTreeDense
import QG.Scalar.Scattering.Trees.Expansion.FastTreeEndWalk

/-! The actual ordered shear after residue cancellation, followed by
the two colours with their physical dyadic masks. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition QG.Scalar.Integration.RegisteredSplitting

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T : Op x.H}
    {n : ℕ} {l : Fin n → MarkKind}

namespace DatedFlightColumns

theorem shear_walk (C : DatedFlightColumns z S T l)
    (hF : x.F = S.fock c.hbar) (hT : OrderedVertex S (lateShear c) T) (D : RareGapCut)
    (P : ℕ → DatedPacketMap c (fun i => z.z (l i)) (2^n))
    (t : ℕ → ℝ) (U : ℕ → Sector n) (hu : ∀ j, Ordered (cartesian c (U j))) (k m : ℕ) :
    FastTreeWalk c D (fun j (_ : Unit) => labTimedSector (t j) (cartesian c (U j))) k
      (fun j _ => S.wave m (C.C k (t j) ((P j).act (U j)))) := by
  let Y (j : ℕ) (u : Sector n) := C.C k (t j) ((P j).act u)
  refine FastTreeWalk.extend hF t Y (B := fun _ => |C.price k| * 2^n)
    ?_ ?_ ?_ (u := fun j (_ : Unit) => U j) (fun j _ => hu j)
  · intro j u hv
    rw [mul_assoc]
    exact (C.bound k (t j) _ ((P j).ordered u hv)).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ((P j).bound u hv) (abs_nonneg _)))
  · intro j v b hv hb a
    have hv' := (P j).ordered v hv
    have hb' := (P j).ordered b hb
    unfold Y
    rw [C.congr k (t j) ((P j).ordered _ (ordered_packet_linear c hv hb a))
        (ordered_packet_linear c hv' hb' a) ((P j).linear v b hv hb a),
      C.linear k (t j) _ _ hv' hb' a]
  · let g (j : ℕ) (a : FastTreeSamples n) (i : Fin n) := freeFlight (t j) (a.val i)
    have hg := fun j (a : FastTreeSamples n) i => freeFlight_valid (t j) (a.property i)
    have h := FastTreeLabels.univ (fastTreeRecovery (D := D) p hF hT l g hg Finset.univ k m)
    simp only [fastTreeClock_product]
    apply (h.wave_smul (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ)).congr
    intro j a
    unfold Y
    rw [C.product_cancel (P j) k (t j) a.val a.property,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    exact EventuallyEq.rfl

/-- Each finite prefix acts on the freely timed input by exactly
as many cubic arrows as the degree of the coefficient. -/
theorem prefix_walk {N : ℕ} {windows : SplittingWindows N c} {C : WickVertexCubeFamily N}
    {W : Canonical.RadialDelay.Windows} {j₀ : ℕ} {clock : Fin 2 → ℕ → Op x.H}
    (A : ∀ l : Fin n → MarkKind, DatedFlightColumns z S T l)
    (hF : x.F = S.fock c.hbar) (hT : OrderedVertex S (lateShear c) T)
    (hs : Scheduled W j₀ windows) (hd : 25 ≤ windows.d)
    (hU : ∀ i, windows.DatedWindow C (ramp c) (profile c) S (clock i))
    (K : ℕ) (M : ℕ → ℕ) {L r : ℕ → ℝ} (Y : ∀ j, DatedResidueFamily z n (L j) (r j))
    (t : ℕ → ℝ) (U : ℕ → Sector n) (hu : ∀ j, Ordered (cartesian c (U j)))
    (i : EndKind n) (k m : ℕ) :
    FastTreeWalk c (datedGapCut c W j₀ windows.d)
      (fun j (_ : Unit) => labTimedSector (t j) (cartesian c (U j))) k
      (fun j _ => S.wave m (x.F.free (t j)
        (finiteEnd A K (fastTreePrefix windows S clock (M j)) (Y j) i (t j) (U j) k))) := by
  let I := fun b j => wickVertexDyadic_colourBlockPrefix windows.d b (M j)
  exact finiteEnd_walk A hF K (fun j => fastTreePrefix windows S clock (M j))
    (fun b => .gap (I b)) (fun _ => Complex.I * (c.hbar : ℂ) * Real.sqrt 2)
    (fun b j => fastTreePhysical_gap p hs hd hF (hU b) (I b) j)
    Y t U hu (fun l => (A l).shear_walk hF hT _ (fun j => (Y j l).forward) t U hu) i k m

end DatedFlightColumns

end QG.Scalar.Scattering
