import BAVWindow
import BAVVolume
import BAPSection
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BBF
open Dimension ND NP NJ BAP BAV
variable {n : ℕ} {ε η t : ℝ}

abbrev Side (n : ℕ) := Bool × (Fin n ⊕ Unit)

def pole (n : ℕ) : Side n := (true, Sum.inr ())

def posNormal : Fin n ⊕ Unit → Dual n
  | .inl i => axis i
  | .inr _ => total n

def normal (i : Side n) : Dual n :=
  if i.1 then posNormal i.2 else -posNormal i.2

def mass (ε : ℝ) (i : Side (n+1)) : ℝ :=
  match i.2 with
  | .inl _ => 2^n-ε^n/(n.factorial:ℝ)
  | .inr _ => ε^n/(n.factorial:ℝ)

structure Patch (K : Set (Space (n+1))) (l : Dual (n+1)) where
  e : NI.Chart n
  z : ℝ
  a : ℝ
  F : Set (Space n)
  q : Space (n+1)
  hz : 0<z
  ha : 0<a
  hj : Jacobian e z
  he : ∀ x, (e x).1=l x
  hF : IsCompact F
  hv : Convex ℝ F
  h0 : 0∈F
  hq : q∈K
  hsup : ∀ x∈K, l x≤l q
  zone : window e F a ⊆ interior (planarZone e (NJ.center K q))

def Patch.region {K : Set (Space (n+1))} {l : Dual (n+1)} (w : Patch K l) :=
  (fun x => w.q+x) '' window w.e w.F w.a

theorem Patch.support {K : Set (Space (n+1))} {l : Dual (n+1)} (w : Patch K l)
    (hK : PR.Solid K) : l w.q=supVal K l := by
  obtain ⟨x,hx,he,_⟩ := sup_bound hK l
  exact le_antisymm (sup_mem hK w.hq l) (he.trans_le (w.hsup x hx))

end Planar.BBF
