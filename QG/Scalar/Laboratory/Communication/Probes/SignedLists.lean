import QG.Scalar.Laboratory.Communication.Probes.MomentumEntries

/-! In the physical order of the ordinary momentum integrals, before
grouping the created and removed legs of the normal form. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m : ℕ}

def signedFrequency (a : Fin m → Bool) (q : Shell m) : ℝ :=
  ∑ i, labSplitLegSign (a i) * ‖q i‖

def signedVector (a : Fin m → Bool) (q : Shell m) : Space3 :=
  ∑ i, -(reflectLeg (a i) (q i))

def signedIncident (a : Fin m → Bool) (s : Spins m) (f g : Amp) (q : Shell m) : ℂ :=
  ∏ i, incident (a i) f g (q i) (s i)

def signedAverage (R : Smoothing) (a : Fin m → Bool) (F : Shell m → ℂ)
    (ρ : ℝ) (r : Space3) (q : Shell m) : ℂ :=
  labSplitTimeFactor R ρ (signedFrequency a q) *
    labSplitCenterFactor R ρ r (signedVector a q) * F q

def signedEntry (R : Smoothing) (a : Fin m → Bool) (s : Spins m) (F : ℕ → Shell m → ℂ)
    (ρ : ℝ) (r : Space3) (n : ℕ) (f g : Amp) : ℂ :=
  ∫ q, signedAverage R a (F n) ρ r q * signedIncident a s f g q

variable (c : Constants) (K : Shell 3 → Spins 3 → ℂ) (R : Smoothing)

def doubleList (s t : Spins 3) (e d : Bool) (n : ℕ) (q : Shell 2) : ℂ :=
  doubleKernel c K R s t e d n (q 0, q 1)

def cubicList (j : Index) (a : Bool) (s : Spins 3) (e b : Bool) (n : ℕ) (q : Shell 3) : ℂ :=
  labSplitLegConj a (labSplitY c 1 j (q 0) sc * labSplitProbeProfile R n (q 0)) *
    labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b (q 1, q 2)

def quarticList (s : Spins 3) (e b : Bool) (t : Spins 3) (d a : Bool) (n : ℕ) (q : Shell 4) : ℂ :=
  labSplitWickMode c K 1 0 s (labSplitProbeProfile R n) e b (q 0, q 1) *
    labSplitWickMode c K 1 0 t (labSplitProbeProfile R n) d a (q 2, q 3)

end QG.Scalar.Measurements.Laboratory
