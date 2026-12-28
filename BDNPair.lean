import BDNPoly
import BDNMark
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BDN
open Dimension NP OP NJ OQ
variable {n : ℕ} {K A B : Set (Space n)} {p x y : Space n} {a b : Dual n}
  {S : ℕ → Set (Space n)} {ω : Dir n} {ε : ℕ → ℝ}

/-- Both approximations refer to the same sequence of radial directions. -/
structure Coupled (K : Set (Space n)) (p : Space n) (S : ℕ → Set (Space n))
    (ε : ℕ → ℝ) : Prop where
  body : ∀ j, PR.Solid (S j)
  center : ∀ j, 0∈interior (S j)
  nearA : Near K S
  nearP : Near K (fun j => enlarge (S j) p (ε j))
  marks : Matched K p S ε
  limit : Tendsto (fun j => point p (ε j)) atTop (𝓝 p)

theorem Coupled.solid (h : Coupled K p S ε) (j) :
    PR.Solid (enlarge (S j) p (ε j)) :=
  IAC.solid (h.body j) _

theorem Coupled.origin (h : Coupled K p S ε) (j) :
    0∈interior (enlarge (S j) p (ε j)) :=
  interior_mono (IAC.left _ _) (h.center j)

theorem mem (A : Set (Space n)) (p : Space n) (e : ℝ) :
    point p e∈enlarge A p e := IAC.right _ _

theorem Coupled.poly (h : Coupled K p S ε) (ha : ∀ j, ON.Polytope (S j)) (j) :
    ON.Polytope (enlarge (S j) p (ε j)) :=
  BDN.poly (h.body j) (interior_subset (h.center j)) (ha j) _

theorem Coupled.normals [Nontrivial (Space n)] (h : Coupled K p S ε)
    (hk : PR.Solid K) (hi : 0∈interior K) :
    ∀ᵐ ω ∂σ n, Tendsto (fun j => nu (S j) 0 ω) atTop (𝓝 (nu K 0 ω)) ∧
      Tendsto (fun j => nu (enlarge (S j) p (ε j)) 0 ω) atTop (𝓝 (nu K 0 ω)) :=
  (h.nearA.normals hk h.body hi).1.and (h.nearP.normals hk h.solid hi).1

theorem extract [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (ha : ∀ j, PR.Solid (S j)) (hS : Near K S)
    (he : ∀ j, ε j∈Ioo (0:ℝ) 1) (ht : Tendsto ε atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Coupled K p (S ∘ φ) ε := by
  obtain ⟨φ,hφ,h₀,h⟩ := accuracy hk hi ha hS p
    (ε:=fun j => ε j/2) (fun j => half_pos (he j).1)
  have hA : ∀ j, PR.Solid ((S ∘ φ) j) := fun j => ha (φ j)
  unfold Near at hS
  have hN : Near K (S ∘ φ) := hS.comp hφ.tendsto_atTop
  have hP : Tendsto (fun j => point p (ε j)) atTop (𝓝 p) := by
    simpa only [add_zero,one_smul] using (ht.const_add 1).smul (tendsto_const_nhds (x:=p))
  exact ⟨φ,hφ,hA,h₀,hN,IAC.near_upper hk hA hp hN hP,matching hp hA h₀ he ht h,hP⟩

/-- The explicit tolerance 1/(j+2) works after a common extraction. -/
theorem subsequence [Nontrivial (Space n)] (hk : PR.Solid K) (hi : 0∈interior K)
    (hp : p∈K) (ha : ∀ j, PR.Solid (S j)) (hS : Near K S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Coupled K p (S ∘ φ) OQ.shrink :=
  extract hk hi hp ha hS OQ.shrink_in OQ.shrink_lim

end Planar.BDN
