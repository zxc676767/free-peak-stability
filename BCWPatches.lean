import BCWCells
import BBWFit
import BCDActual
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise Function
namespace Planar.BCW
open Dimension ND Ref HG BAP BBF NP
variable {n : ℕ} {s c d y t a z β r u C : ℝ} {K P W A : Set (Space (n+1))}
    {F G : Set (Space n)} {e : NI.Chart n} {p x : Space (n+1)}
    {l : Dual (n+1)} {b D R : ℕ → ℝ} {Z : ℕ → Space (n+1)}

open YH BAT BAV
variable {ι : Type*} [Fintype ι] {v : ι → Dual (n+1)} {h g m z₀ : ι → ℝ}
    {L : ℕ → Set (Space (n+1))} {G₀ H₀ : ℕ → Space (n+1) → ℝ}
    {q : ι → Space (n+1)} {o : Space (n+1)} {E : ι → NI.Chart n}


set_option maxHeartbeats 950000 in
theorem patches (hn : 1<n+1) (hs : 0<1+((n+1:ℕ):ℝ)*s) (hc : c∈Ioo (-1:ℝ) 1)
    (hk : PR.Solid K) (h₀ : 0∈K) (hp : PR.Solid P)
    (ha : ∀ i, v i o<h i) (w : ∀ i, Patch K (v i)) (hq : ∀ i, v i (w i).q=h i)
    (hw : ∀ i, (w i).region⊆BCF.zone v h o i)
    (hfit : BBW.Fit s C K P β x) :
    BCL.bill s v h (fun i => supVal P (v i)) (fun i => weight (w i) (h i)) c β x
      ≤ 2*C*volume.real K := by
  obtain ⟨D,b,Z,L,G,H,hd,hD,hb,hZ,hl,hG,hH,hf,hC⟩ := hfit
  refine le_of_mul_le_mul_right ?_ (FG.J_pos hs)
  apply le_of_forall_gt_imp_ge_of_dense
  intro B hB
  let V := fun i => cell (w i) (h i)
  let A := fun i => weight (w i) (h i)*(supVal P (v i)-v i x-β*h i)
  have hn' (i) : 0≤h i := by
    rw [←hq i,← map_zero (v i)]
    exact (w i).hsup 0 h₀
  have hdis := separate ha hn' w hw
  have hcomp (i) : IsCompact (V i) := by
    dsimp only [V,cell]
    split
    · exact closed_fan (w i)
    exact (properties (w i)).1
  have eq (i) (hi : h i=0) : V i=fan (w i).region := if_pos hi
  have ho (i) (hi : h i=0) : Convex ℝ (V i) := by rw [eq i hi];exact fan_convex _
  have h0 (i) (hi : h i=0) : 0∈V i := by rw [eq i hi];exact tip _
  have hflat (i) (hi : h i=0) : Flat (V i) K := by
    rw [eq i hi]
    exact radial (w i) ((hq i).trans hi) hk.convex h₀
  have hx (i) (y) (hy : 0<y) (t) (ht : t∈Ioc (0:ℝ) 1) (hr : t=1 ∨ h i=0) :
      Tendsto (fun j => probe (V i) K
        (pull K P (T s y) (D j) (T s y+D j*b j) (Z j)) (D j) t)
      atTop (𝓝 (A i*(T s y)⁻¹*t^n)) := by
    have he := ((w i).support hk).symm.trans (hq i)
    by_cases hi : h i=0
    · simpa only [V,cell,A,weight,if_pos hi,he] using
        projected (w i) ((hq i).trans hi) hn hk h₀ hp hd hD hb hZ (T_pos s hy) ht
    simpa only [V,cell,A,weight,if_neg hi,he] using
      BBW.projected (w i) hk hp hd hD hb hZ (T_pos s hy) ht (Or.inl (hr.resolve_right hi))
  have hx₀ (i y) (hy : 0<y) := hx i y hy 1 ⟨zero_lt_one,le_rfl⟩ (Or.inl rfl)
  simp only [one_pow,mul_one] at hx₀
  have hres := BCD.actual (A₀:=A) (r:=fun j y => T s y+D j*b j) (fun i => h i=0)
    hn hs hc hk.compact hp.compact hcomp hdis ho h0 hflat hd hx₀
    (fun i hi y hy t ht => hx i y hy t ht (Or.inr hi)) (fun y _ => BBW.scale hD hb (T s y))
    hl hG hH hf (hC B hB)
  refine le_trans (le_of_eq ?_) hres
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hm := BBW.homogeneous (n:=n+1) s c (supVal P (v i)-v i x-β*h i)
    (le_trans (div_nonneg measureReal_nonneg (w i).hz.le) (weight_ge (w i) (h i)))
  dsimp only [A]
  split <;> simp only [hm.1,hm.2]

end Planar.BCW
