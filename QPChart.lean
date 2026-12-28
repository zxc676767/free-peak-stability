import QPTransport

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


variable {I J : Type} [Fintype I] [Fintype J]
abbrev iid (I : Type) [Fintype I] := Measure.pi fun _ : I => CX.noise
def perm (p : I ≃ J) : (J → ℝ) ≃ᵐ (I → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) p).symm
omit [Fintype I] [Fintype J] in
theorem perm_apply (p : I ≃ J) (x : J → ℝ) (i : I) : perm p x i = x (p i) := by
  simp [perm,MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft']

theorem chart_perm (p : I ≃ J) : Chart (iid J) (iid I) (perm p) := by
  refine ⟨(measurePreserving_piCongrLeft (fun _ : J => CX.noise) p).symm _,
    (measurePreserving_piCongrLeft (fun _ : J => (volume : Measure ℝ)) p).symm _,?_⟩
  intro i j x y
  ext
  simp [perm_apply]

def split (I J : Type) [Fintype I] [Fintype J] :
    (I ⊕ J → ℝ) ≃ᵐ ((I → ℝ) × (J → ℝ)) :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ => ℝ)

theorem chart_split (I J : Type) [Fintype I] [Fintype J] :
    Chart (iid (I ⊕ J)) ((iid I).prod (iid J)) (split I J) :=
  ⟨measurePreserving_sumPiEquivProdPi (fun _ => CX.noise),
    measurePreserving_sumPiEquivProdPi (fun _ => (volume : Measure ℝ)),fun _ _ _ _ => rfl⟩

def hd (k : ℕ) : Vec (k+1) ≃ᵐ QL.X k := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

theorem chart_hd (k : ℕ) : Chart (raw (k+1)) (QL.raw k) (hd k) :=
  ⟨measurePreserving_piFinSuccAbove (fun _ => CX.noise) 0,
    measurePreserving_piFinSuccAbove (fun _ => (volume : Measure ℝ)) 0,fun _ _ _ _ => rfl⟩

theorem hd_apply (x : Vec (k+1)) : hd k x = (x 0,fun i => x i.succ) := by
  change (x 0,fun i => x ((0 : Fin (k+1)).succAbove i)) = _
  simp

def cut (n m : ℕ) : Vec (n+m) ≃ᵐ Vec n × Vec m :=
  (perm finSumFinEquiv).trans (split (Fin n) (Fin m))

theorem chart_cut (n m : ℕ) : Chart (raw (n+m)) ((raw n).prod (raw m)) (cut n m) :=
  (chart_perm _).trans (chart_split _ _)

theorem cut_apply (x : Vec (n+m)) :
    cut n m x = (fun i => x (i.castAdd m),fun i => x (i.natAdd n)) := by
  change ((fun i => perm finSumFinEquiv x (.inl i)),fun i => perm finSumFinEquiv x (.inr i)) = _
  simp [perm_apply]

end Planar.QP
