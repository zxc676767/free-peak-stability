import YMFull
import YLResult
import ZZSplit
import ZWResult
import YUResult
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.YM
open Ref YR
open Dimension ND NP NJ OQ OR HG BL OX
variable {m : ℕ} {Y : Set (Space (m+2))} {G : ℕ → Space (m+2) → ℝ}
  {H : ℕ → ℝ → Set (Space (m+2))} {x : Space (m+2)} {W : ℕ → Set (Space (m+2))} {β y t s C C' : ℝ}
  {d l : ℕ → ℝ} {E : ℝ} {R : ℕ → Trial m} {F : Dir (m+2) → ℝ}


open OP
variable {U : Dir (m+2) → ℝ} {g : ℕ → Space (m+2) → ℝ}
  {b : ℕ → ℝ} {X : ℕ → Space (m+2)} {c v u : ℝ}

theorem sequence (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B))
    (hg : ∀ᶠ j in atTop, Law s (g j) ∧ BL.mean (g j) = Center.mu (m+2) s)
    (htv : ∀ᶠ j in atTop, BL.tv (G j) (g j) ≤ C*(l j*d j)) :
    YJ.joint s Y F/(2*volume.real Y) ≤ C := by
  obtain ⟨p,W,b,X,β,x,t,B,hp,hb,hx,ht,hw⟩ :=
    YL.extract hk hz hf hr hd hd' hl hl' hs hG hg htv
  have hu := hp.tendsto_atTop
  have hV := hk.pos
  have hJ := FG.J_pos hs
  have hm := ZT.recovery_motion hk hz hf hr hd hd'
  have ha := XU.peak_limit hk hr hl hl' hs hG
  by_contra! hbad
  have he : 2*C/(1/(volume.real Y*FG.J (m+2) s 0)) <
      YJ.joint s Y F*FG.J (m+2) s 0 := by
    rw [div_eq_mul_inv,one_div,inv_inv]
    convert mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity : 0<2*volume.real Y)).mp hbad) hJ using 1
    ring
  obtain ⟨A,hA,hA'⟩ := exists_between he
  have hp' := ((tendsto_const_nhds (x:=2*C)).div ha
    (by positivity)).eventually_lt_const hA
  have hC : ∀ᶠ j in atTop, 2*BL.tv (G j) (g j)/(M (G j)*(l j*d j)) ≤ A := by
    filter_upwards [hG,htv,hp'] with j hj hj' hk'
    have hu' := mul_pos (hl j) (hd j)
    apply le_trans _ hk'.le
    apply (div_le_div_iff₀ (mul_pos hj.1.M_eq.1 hu') hj.1.M_eq.1).mpr
    convert mul_le_mul_of_nonneg_right hj' (mul_pos two_pos hj.1.M_eq.1).le using 1 <;> ring
  have hbottom := full (G:=G ∘ p) (g:=g ∘ p) (d:=d ∘ p) (l:=l ∘ p) (R:=R ∘ p)
    (W:=W) (C:=B) hk hz hf (ZZ.subrecovery hr hu) (fun _ => hd _) (hd'.comp hu)
    (fun _ => hl _) (hl'.comp hu) hs (hu.eventually hG) hb hx ht hw
    (hu.eventually (hg.mono fun _ h => h.1)) (hu.eventually hC)
  exact (not_le.mpr hA') ((mul_le_mul_of_nonneg_right (YJ.joint_le hm hs β x) hJ.le).trans hbottom)

theorem lower (hk : PR.Solid Y) (hz : 0∈interior Y)
    (hf : MemLp F 2 (σ (m+2))) (hr : Recovery Y 0 2 F E d R)
    (hd : ∀ j, 0<d j) (hd' : Tendsto d atTop (𝓝 0))
    (hl : ∀ j, 0<l j) (hl' : Tendsto l atTop (𝓝 0))
    (hs : 0<1+((m+2:ℕ):ℝ)*s)
    (hG : ∀ᶠ j in atTop, Law s (G j) ∧ ∀ y≥0, level (G j) y=T s y •
      OQ.mid (R j).A (R j).B + l j • ((2:ℝ) • (R j).B)) :
    ∀ r : ℝ, r<YJ.joint s Y F/(2*volume.real Y) →
      ∀ᶠ j in atTop, r<FP.dist s (G j)/(l j*d j) := by
  intro r hr'
  obtain ⟨a,ha,ha'⟩ := exists_between hr'
  by_contra hbad
  obtain ⟨p,hp,h₁⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hbad).and_eventually hG)
  have h₂ (j) : ∃ g, Law s g ∧ BL.mean g = Center.mu (m+2) s ∧
      BL.tv (G (p j)) g < a*(l (p j)*d (p j)) := by
    by_contra! hn
    exact (h₁ j).1 (ha.trans_le ((le_div_iff₀ (mul_pos (hl _) (hd _))).mpr
      (FP.lower (h₁ j).2.1 (by omega) hs hn)))
  choose g hg hm he using h₂
  have hu := hp.tendsto_atTop
  exact (not_le.mpr ha') (sequence (G:=G ∘ p) (g:=g) (d:=d ∘ p) (l:=l ∘ p) (R:=R ∘ p)
    hk hz hf (ZZ.subrecovery hr hu) (fun _ => hd _) (hd'.comp hu)
    (fun _ => hl _) (hl'.comp hu) hs (hu.eventually hG)
    (Eventually.of_forall fun j => ⟨hg j,hm j⟩) (Eventually.of_forall fun j => (he j).le))

end Planar.YM
