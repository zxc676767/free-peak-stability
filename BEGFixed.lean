import OPGet
import OPDensity
noncomputable section
open MeasureTheory Set Filter Metric Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LU
open Dimension ND
variable {n : ℕ} {A B C : Set (Space n)} {s u v t : ℝ}

open JS LV
open scoped NNReal RealInnerProductSpace

set_option maxHeartbeats 1500000 in
theorem fixed_compactness (hn : 0<n)
    {f : ℕ → Space n → ℝ} (hf : Tendsto f atTop (near n s))
    {R D : ℝ} (N : ℕ) {e : ℕ → Space n ≃L[ℝ] Space n} {z : ℕ → Space n}
    (hR : 0<R) (hD : 0<D) (hz : ∀ j, good u v R D s (f (j+N)) (e j) (z j)) :
    let A := fun j => normalized (f (j+N)) u (e j) (z j)
      let B := fun j => normalized (f (j+N)) v (e j) (z j)
      let C := fun j => mix (A j) (B j) (1/2)
      let δ := fun j => Real.sqrt (V.errorV s (f (j+N)))
    ∃ (w : ℕ → Space n) (p : ℕ → ℕ) (K : Set (Space n)), StrictMono p ∧
      PR.Solid K ∧ Tendsto (fun j => hausdorffDist K (C (p j))) atTop (𝓝 0) ∧
      ∀ z₀ ∈ interior K, ∃ W : NJ.Edge n, OP.Factored K z₀ W ∧
        OP.Aligned (NJ.center K z₀)
          (fun j => OP.move (B (p j)) (-w (p j)) z₀)
          (fun j => OP.move (A (p j)) (w (p j)) z₀)
          (fun j => NJ.center (C (p j)) z₀)
          (δ ∘ p) (OP.component K z₀ W) := by
  intro A B C δ
  have ht : Tendsto δ atTop (𝓝 0) := by
    have hs' := ((error_limit n s).comp hf).sqrt
    rw [Real.sqrt_zero] at hs'
    exact hs'.comp (tendsto_add_atTop_nat N)
  have hp (j) := (hz j).2.2.2.2.2.2.2
  have hd₁ (j) : 0<δ j := Real.sqrt_pos.mpr (hp j).1
  have he (j) : volume.real (C j)-1 ≤ D*(δ j)^2 := (hp j).2
  obtain ⟨X,Y,w,p,V₀,T,hx,hg',hp',hv,hT,hv',hT',hd'⟩ := tight_first_variation (A:=A) (B:=B) (C:=C) hn hR
    (fun j => (hz j).2.1) (fun j => (hz j).2.2.1)
    (fun j => (hz j).2.2.2.1) (fun j => (hz j).2.2.2.2.1)
    (fun _ => rfl) (fun j => (hz j).2.2.2.2.2.1)
    (fun j => (hz j).2.2.2.2.2.2.1) hd₁ ht he
  let F := fun j => LV.scaled (X j) (w j) (δ j)
  have hh (j) : C j ⊆ closedBall 0 R := (hz j).2.2.2.2.2.1
  have hvol : Tendsto (fun j => volume.real (C j)) atTop (𝓝 1) := by
    have hl (j) : 1 ≤ volume.real (C j) := mix_lb hn (hz j).2.1 (hz j).2.2.1
      (hz j).2.2.2.1 (hz j).2.2.2.2.1 (by norm_num)
    have hu (j) : volume.real (C j) ≤ D*(δ j)^2 + 1 := sub_le_iff_le_add.mp (hz j).2.2.2.2.2.2.2.2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hl hu
    simpa using ((ht.pow 2).const_mul D).add_const 1
  obtain ⟨q,K,hq,hK,hb,hk,hd,_,ho⟩ := MD.compactness (C:=C ∘ p)
    (fun j => (hx (p j)).c) (fun j => hh (p j)) (hvol.comp hp'.tendsto_atTop)
  have hv'' (u : Velocity n) := (hv' u).comp hq.tendsto_atTop
  refine ⟨w,p ∘ q,K,hp'.comp hq,hK,hd,?_⟩
  let l := p ∘ q
  have hF := NJ.transport_family (A:=A ∘ l) (U:=C ∘ l) (X:=X ∘ l)
    (Y:=Y ∘ l) (δ:=δ ∘ l) (V:=V₀)
    (fun j => hx (l j)) (w ∘ l) (fun j => hd₁ (l j)) hD (fun j => he (l j)) hK hd hv''
  letI : NeZero n := ⟨hn.ne'⟩
  intro z₀ hz₀
  obtain ⟨W,hw₀,hw₁,hw₂,hw₃⟩ := NP.support_trace (A:=A ∘ l) (B:=B ∘ l)
    (C:=C ∘ l) (X:=X ∘ l) (Y:=Y ∘ l) (δ:=δ ∘ l) (w:=w ∘ l)
    (fun j => hx (l j)) (fun j => hg' (l j)) (fun _ => rfl)
    hR (fun j => hh (l j)) (fun j => hd₁ (l j)) (ht.comp (hp'.comp hq).tendsto_atTop)
    (fun j => he (l j)) hF hz₀
  have hfac := OP.factor_trace (A:=A ∘ l) (B:=B ∘ l) (C:=C ∘ l)
    (X:=X ∘ l) (Y:=Y ∘ l) (δ:=δ ∘ l) (w:=w ∘ l) hn (fun j => hx (l j))
    (fun j => hg' (l j)) (fun _ => rfl) (fun j => (hz (l j)).2.2.1)
    (fun j => (hz (l j)).2.2.2.2.1) hR (fun j => hh (l j)) (fun j => hd₁ (l j))
    (ht.comp (hp'.comp hq).tendsto_atTop) (fun j => he (l j)) hF hb hz₀ hw₁ hw₃
  have halign := OP.align_trace (A:=A ∘ l) (B:=B ∘ l) (C:=C ∘ l)
    (X:=X ∘ l) (Y:=Y ∘ l) (δ:=δ ∘ l) (w:=w ∘ l) hn (fun j => hx (l j))
    (fun j => hg' (l j)) (fun _ => rfl) (fun j => (hz (l j)).2.2.1)
    (fun j => (hz (l j)).2.2.2.2.1) hR (fun j => hh (l j)) (fun j => hd₁ (l j))
    (ht.comp (hp'.comp hq).tendsto_atTop) (fun j => he (l j)) hF hD hk hz₀ hw₁
  exact ⟨W,hfac,halign⟩

end Planar.LU
