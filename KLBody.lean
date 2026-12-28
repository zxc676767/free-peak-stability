import KLQuadratic
import KLFace

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.KL
open KG
variable {A B : Set E} {Y : E →ₗ[ℝ] ℝ} {x y z a b p q t : ℝ} {X : ℝ → E}

structure Body (A : Set E) : Prop where
  compact : IsCompact A
  convex : Convex ℝ A
  nonempty : A.Nonempty

theorem Body.add (hA : Body A) (hB : Body B) : Body (A+B) := by
  obtain ⟨x,hx⟩ := hA.nonempty
  obtain ⟨y,hy⟩ := hB.nonempty
  exact ⟨hA.compact.add hB.compact,hA.convex.add hB.convex,⟨_,Set.add_mem_add hx hy⟩⟩

theorem Body.smul (hA : Body A) (a : ℝ) : Body (a • A) := by
  obtain ⟨x,hx⟩ := hA.nonempty
  exact ⟨hA.compact.smul _,hA.convex.smul _,⟨_,Set.smul_mem_smul_set hx⟩⟩

abbrev Trace := (ℝ → E) × (ℝ → E)

def Selects (A : Set E) (X : Trace) :=
  Exposed A up X.1 ∧ Exposed A down X.2

def sample (X : Trace) (n : ℕ) :=
  approxArea up X.1 n + approxArea down X.2 n

theorem Body.selects (hA : Body A) : ∃ X, Selects A X := by
  obtain ⟨X,hX⟩ := exposed_exists hA.compact hA.nonempty up
  obtain ⟨Z,hZ⟩ := exposed_exists hA.compact hA.nonempty down
  exact ⟨(X,Z),hX,hZ⟩

theorem Selects.add {U V : Trace} (hU : Selects A U) (hV : Selects B V) :
    Selects (A+B) (U+V) := ⟨hU.1.add hV.1,hU.2.add hV.2⟩

theorem Selects.smul {U : Trace} (hU : Selects A U) (ha : 0≤a) :
    Selects (a • A) (a • U) := ⟨hU.1.smul ha,hU.2.smul ha⟩

theorem sample_quad (U V : Trace) (a b : ℝ) (n : ℕ) :
    sample (a • U+b • V) n =
      a^2*sample U n+b^2*sample V n+
        a*b*(sample (U+V) n-sample U n-sample V n) := by
  simp only [sample,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    bilinear_grid]
  ring

theorem sample_triple (U V W : Trace) (n : ℕ) :
    sample (U+V+W) n+sample U n+sample V n+sample W n=
      sample (U+V) n+sample (U+W) n+sample (V+W) n := by
  simp only [sample,Prod.fst_add,Prod.snd_add]
  linarith only [triple_grid up U.1 V.1 W.1 n,triple_grid down U.2 V.2 W.2 n]

end Planar.KL
