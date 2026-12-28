import PESweep
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.PE
open Dimension NP NJ KY LD LY OD
variable {K : Profile₂} {G H L : ℕ → Profile₂} {δ : ℕ → ℝ}
  {A B M R t : ℝ} {b g : ℕ → Dual 2 → Space 2 → ℝ}
  {U V : Dual 2 → Space 2 → ℝ} {f w : Dir 2 → ℝ}

variable {x : ℕ → Space 2} {z : Space 2}
    {a : ℕ → Dual 2 → ℝ} {W : Dual 2 → ℝ}

def evaluate (b : ℕ → Dual 2 → Space 2 → ℝ) (x : ℕ → Space 2) (j : ℕ) (p : Dual 2) :=
  b j p (x j)

theorem Sweep.evaluate (h : Sweep b U) (hz : Tendsto x atTop (𝓝 z)) :
    OD.Sweep (PE.evaluate b x) (fun p => U p z) := by
  refine ⟨fun j => ?_,fun j p r hr => h.hom j p r hr (x j),?_⟩
  · exact (h.cont j).comp (continuous_id.prodMk (continuous_const (y:=x j)))
  exact fun l hl _ _ hp => h.moves l hl hp (hz.comp hl.tendsto_atTop)

/-- Enforce the required point by a constant shift of each concave function.
Taking a pointwise maximum at every position could destroy concavity. -/
def repair (G : ℕ → Profile₂) (δ : ℕ → ℝ) (x : ℕ → Space 2)
    (b : ℕ → Dual 2 → Space 2 → ℝ) (j : ℕ) (p : Dual 2) (y : Space 2) :=
  b j p y + (OD.repair G δ x (evaluate b x) j p-evaluate b x j p)

theorem repaired (G : ℕ → Profile₂) (x : ℕ → Space 2) (b : ℕ → Dual 2 → Space 2 → ℝ)
    {j : ℕ} (hd : 0<δ j) : x j∈slice (G j) (δ j) (repair G δ x b j) := by
  intro p
  have hh := OD.repaired G x (evaluate b x) hd p
  rw [repair,show evaluate b x j p=b j p (x j) by rfl,add_sub_cancel]
  exact hh

theorem repair_limit (hg : closeTo K G) (hd : ∀ j, 0<δ j) (ht : Tendsto δ atTop (𝓝 0))
    (ha : Sweep b U) (hb : OD.Sweep a W)
    (hx : ∀ᶠ j in atTop, x j ∈ OD.slice (G j) (δ j) (a j))
    (hz : Tendsto x atTop (𝓝 z))
    (hcontact : ∀ p : Dual 2, p z=supVal K.body p → W p≤U p z) :
    Sweep (repair G δ x b) U := by
  have he := ha.evaluate hz
  have hr := OD.repair_limit hg hd ht he hb hx hz hcontact
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    exact (ha.cont j).add (((hr.1 j).sub (he.1 j)).comp continuous_fst)
  · intro j p r ht' y
    rw [repair,repair,ha.hom j p _ ht',hr.2.1 j p r ht',he.2.1 j p r ht']
    ring
  · exact fun j p => (ha.conc j p).add_const _
  intro l hl q y p w hq hy
  have hu := (ha.moves l hl hq hy).add ((hr.2.2 l hl _ _ hq).sub (he.2.2 l hl _ _ hq))
  rw [sub_self,add_zero] at hu
  exact hu

end Planar.PE
