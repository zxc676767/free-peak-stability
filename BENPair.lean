import BENExpand
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEN
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {f g : Dual (m+2) → ℝ} {p q : Dual (m+2)} {S : Finset (Dual (m+2))}
open BEM
variable {ι κ : Type} [Fintype ι] [Fintype κ] {l : ι → Dual (m+2)}
    {v : κ → Dual (m+2)} {b : ι → ℝ} {c : κ → ℝ}
variable {μ α w : ι → ℝ} {a' b' d : κ → ℝ} {M τ : ℝ}

theorem polytope (hf : BCW.Facets K l w μ) : Polytope K :=
  ⟨ι, inferInstance, l, w, (BDW.geometry hf).1⟩

theorem pairing (hk : PR.Solid K) (hz : 0∈interior K) (hv : volume.real K=1)
    (hf : BCW.Facets K l (fun _ => 1) μ)
    (hx : PR.Solid X) (hu : BCW.Facets X l w (fun i => (1-τ*α i)*μ i))
    (ha : ∀ i, |α i|≤M) (hb : ∑ i,μ i*α i=0) (ht : 0<τ) (hm : 0≤M)
    (hs : τ*M<1) (hy : PR.Solid Y) (hd : PR.Solid Z)
    (hf' : ∀ p,supVal K p=1 → |supVal Z p-supVal Y p|≤r) :
    let N := ((m+2:ℕ):ℝ)
    let R := ((m+1:ℕ):ℝ)
    |N*R*(cross K X Z-cross K X Y)/τ -
      ∑ i,μ i*α i*(supVal Z (l i)-supVal Y (l i))| ≤
      2*r*(|lin K X/N-1|+(τ*M)^2)*N/(1/R*τ) := by
  intro N R
  obtain ⟨κ,inst,v,A,B,D,H⟩ := atoms hk hz hx (polytope hf) (polytope hu)
  obtain ⟨u,he,hp⟩ := extend hf hm ha
  have hR : 1≤R := by unfold R; exact_mod_cast (by omega : 1≤m+1)
  have hq : 0<1/R := one_div_pos.mpr (zero_lt_one.trans_le hR)
  have h₀ (i : κ) : 0<1-τ*u (v i) :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hp _)) ht.le).trans_lt hs)
  have h₁ : ∑ i,u (v i)*A i=0 := by
    have hh := weights hk hf H u
    simp only [he,hb] at hh
    simpa only [mul_comm] using hh.symm
  let f := fun p => supVal Z p-supVal Y p
  have h₂ : ∑ i,μ i*α i*f (l i)=∑ i,f (v i)*u (v i)*A i := by
    have hh := weights hk hf H (fun p => f p*u p)
    simp only [he] at hh
    convert hh using 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hu' := BDR.pairing (q:=1/R) ⟨hq.le,(div_le_one (zero_lt_one.trans_le hR)).mpr hR⟩ hq ht H.mass
    (fun i => hp (v i)) h₀ h₁ (mixed_total hk hv hx H) (bound hk hf hx hu H u he)
    (f:=fun i => f (v i)) (fun i => hf' _ (H.norm i))
  rw [total hk hv H] at hu'
  have hex := expand hv H hy hd ht
  dsimp only at hex
  unfold f at h₂
  unfold N R
  rw [←hex,h₂]
  exact hu'

end Planar.BEN
