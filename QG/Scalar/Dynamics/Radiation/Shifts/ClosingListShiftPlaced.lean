import QG.Scalar.Dynamics.Radiation.Shifts.PlacedHistory

/-! The ordered placed impulse and chronological history on the same carrier. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c}

def shiftPlaced (f : Factors x) (U : Unitary x.H x.H) : Unitary x.H x.H :=
  (f.placement.symm.trans U).trans f.placement

/-- Build the actual placed impulse from the placed prefix factors and the
regular factors already acting on the output carrier. -/
theorem shiftPlaced_letters (P : (ℝ → ℝ → Unitary x.H x.H) → Prop)
    (hTrans : ∀ {U V}, P U → P V → P (fun L t => (U L t).trans (V L t)))
    (f : Factors x)
    (hReg : P (fun _ _ => f.regular)) (hRegInv : P (fun _ _ => f.regular.symm))
    (hFactors : ∀ X ∈ [f.emission, f.occupied, f.clockRotation, f.binding],
      P (fun _ _ => shiftPlaced f X) ∧ P (fun _ _ => shiftPlaced f X.symm))
    {U : ℝ → ℝ → Unitary x.H x.H} (hU : P (fun L t => shiftPlaced f (U L t))) :
    P (fun L t => pulsePlaced f (U L t)) := by
  obtain ⟨he, hei⟩ := hFactors f.emission (by simp)
  obtain ⟨ho, hoi⟩ := hFactors f.occupied (by simp)
  obtain ⟨hc, hci⟩ := hFactors f.clockRotation (by simp)
  obtain ⟨hb, hbi⟩ := hFactors f.binding (by simp)
  have hIn := hTrans (hTrans (hTrans (hTrans hRegInv hbi) hc) hoi) hei
  have hOut := hTrans (hTrans (hTrans (hTrans he ho) hci) hb) hReg
  convert hTrans (hTrans hIn hU) hOut using 1
  funext L t
  apply LinearIsometryEquiv.ext
  intro v
  simp only [pulsePlaced, pulsePrefix, shiftPlaced, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_symm]

def placedRun (f : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) :
    History → ℝ → ℝ → Unitary x.H x.H
  | [], _, _ => LinearIsometryEquiv.refl ℂ x.H.E
  | (z,T)::d, L, t =>
    ((pulsePlaced f (A.W S B (dilate L ((L*t) • amplitude c.hbar z)))).trans
      (pulseRadialWait f (L*T))).trans (placedRun f A S B d L t)

theorem placedRun_letters (P : (ℝ → ℝ → Unitary x.H x.H) → Prop)
    (hTrans : ∀ {U V}, P U → P V → P (fun L t => (U L t).trans (V L t)))
    (hId : P (fun _ _ => LinearIsometryEquiv.refl ℂ x.H.E))
    (f : Factors x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hKick : ∀ z : Label, Annular (amplitude c.hbar z) →
      P (fun L t => pulsePlaced f (A.W S B (dilate L ((L*t) • amplitude c.hbar z)))))
    (hWait : ∀ T : ℝ, P (fun L _ => pulseRadialWait f (L*T)))
    (d : History) (hd : ∀ j ∈ d, Annular (amplitude c.hbar j.1)) :
    P (placedRun f A S B d) := by
  induction d with
  | nil => exact hId
  | cons j d ih =>
    obtain ⟨z, T⟩ := j
    have hHead := hKick z (hd (z,T) (List.mem_cons_self ..))
    have hTail := ih (fun j hj => hd j (List.mem_cons_of_mem _ hj))
    change P (fun L t => placedRun f A S B ((z,T)::d) L t)
    simp only [placedRun]
    exact hTrans (hTrans hHead (hWait T)) hTail

theorem placedRun_eq {f : Factors x} (w : Field x) (A : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B) (ha : Assigned x f)
    (d : History) {l : ℝ} (hl : 0 < l) (b : ℝ) :
    placedRun f A S B d l b = placedExit w f d l b := by
  induction d with
  | nil =>
    apply LinearIsometryEquiv.ext
    intro v
    exact (placedExit_nil w f l b v).symm
  | cons j d ih =>
    obtain ⟨z, T⟩ := j
    apply LinearIsometryEquiv.ext
    intro v
    rw [placedExit_cons w A S B hx ha z T d hl b v]
    simp only [placedRun, LinearIsometryEquiv.trans_apply, ih]

end QG.Scalar.Dynamics.Radiation
