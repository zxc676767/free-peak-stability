import QPProduct
import QPChart
import QBSlots

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.QP
open QB
variable {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
  {F : X → X} {G : Y → Y} {U : X → ℝ} {W : Y → ℝ}
  {v w a b β : ℝ} {r n k m t j : ℕ}


variable {l : ℕ}

abbrev Slots (k m l : ℕ) := Fin (k+1) ⊕ (Fin m ⊕ Fin l)
abbrev Pieces (k m l : ℕ) := QL.X k × (Vec m × Vec l)
abbrev src (k m l : ℕ) := (QL.raw k).prod ((raw m).prod (raw l))

def sort (p : Slots k m l ≃ Fin t) : Vec t ≃ᵐ Pieces k m l :=
  ((perm p).trans (split (Fin (k+1)) (Fin m ⊕ Fin l))).trans
    ((hd k).prodCongr (split (Fin m) (Fin l)))

theorem chart_sort (p : Slots k m l ≃ Fin t) :
    Chart (raw t) (src k m l) (sort p) := by
  apply Chart.trans ((chart_perm p).trans (chart_split _ _))
  exact ⟨(chart_hd k).source.prod (chart_split (Fin m) (Fin l)).source,
    (chart_hd k).vol.prod (chart_split (Fin m) (Fin l)).vol,fun _ _ _ _ => rfl⟩

theorem sort_eq (p : Slots k m l ≃ Fin t) (x : Vec t) :
    sort p x = ((x (p (.inl 0)),fun i => x (p (.inl i.succ))),
      (fun i => x (p (.inr (.inl i))), fun i => x (p (.inr (.inr i))))) := by
  change (hd k (fun i => perm p x (.inl i)),
    ((fun i => perm p x (.inr (.inl i))),fun i => perm p x (.inr (.inr i)))) = _
  simp [hd_apply,perm_apply]

def coord (r : ℕ) (β : ℝ) (n i : ℕ) (h x : ℝ) : ℝ :=
  if kind r β n i = 0 then
    if i = 0 then QL.scale (D r β n) h else QL.scale (D r β n) h * Real.exp (-x)
  else if kind r β n i = 1 then x else Real.exp (-x)

def segment (r : ℕ) (β : ℝ) (n : ℕ) (ht : 0 < t) (x : Vec t) : Vec t :=
  fun i => coord r β n i (x ⟨0,ht⟩) (x i)

theorem segment_sort (ht : 0 < t) (p : Slots k m l ≃ Fin t)
    (h₀ : ∀ i, kind r β n (p (.inl i)) = 0)
    (h₁ : ∀ i, kind r β n (p (.inr (.inl i))) = 1)
    (h₂ : ∀ i, kind r β n (p (.inr (.inr i))) = 2)
    (hp : ∀ i, (i : Fin (k+1)).val = 0 → (p (.inl i)).val = 0) (x : Vec t) :
    sort p (segment r β n ht x) =
      Prod.map (QL.blockN k (D r β n)) (Prod.map id (QL.unif l)) (sort p x) := by
  have hh : p (.inl 0) = ⟨0,ht⟩ := Fin.ext (hp 0 rfl)
  have hb (i : Fin k) : (p (.inl i.succ)).val ≠ 0 := by
    intro he
    have h : p (.inl i.succ) = p (.inl 0) := Fin.ext (he.trans (hp 0 rfl).symm)
    exact Fin.succ_ne_zero _ (Sum.inl.inj (p.injective h))
  rw [sort_eq,sort_eq]
  simp only [segment,coord,h₀,h₁,h₂,hb,hh,Fin.val_mk,kind_zero,
    QL.blockN,QL.block,QL.unif,Prod.map,id_eq,Pi.smul_apply,smul_eq_mul]
  simp
  exact ⟨rfl,rfl⟩

end Planar.QP
