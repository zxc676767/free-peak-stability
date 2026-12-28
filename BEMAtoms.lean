import BEMUnit
import BEMEnergy
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEM
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {ι : Type} [Fintype ι] {l : ι → Dual (m+2)} {h w μ g : ι → ℝ}

structure Atoms (K X : Set (Space (m+2))) (l : ι → Dual (m+2)) (a b d : ι → ℝ) : Prop where
  injective : Function.Injective l
  norm : ∀ i,supVal K (l i)=1
  left : ∀ Y, PR.Solid Y → lin K Y=∑ i,a i*supVal Y (l i)
  right : ∀ Y, PR.Solid Y → lin X Y=∑ i,b i*supVal Y (l i)
  derivative : ∀ Y, PR.Solid Y → mixed K X Y=∑ i,d i*supVal Y (l i)
  mass : ∀ i,0≤a i
  extra : ∀ i,0≤d i
  lower : ∀ i,0<a i → ((m+1:ℕ):ℝ)*(b i/a i)^(1/((m+1:ℕ):ℝ))*a i≤d i

theorem integrate (H : Fan K X l h w) (F : ∀ i, NN.Frame (l i))
    (hd : ∀ i,Tendsto (fun t : ℝ => ((F i).area (h+t • w)-(F i).area h)/t)
        (𝓝[>] 0) (𝓝 (g i))) (hy : PR.Solid Y) :
    mixed K X Y=∑ i,g i*supVal Y (l i) := by
  have hu := tendsto_finset_sum Finset.univ fun i _ => ((hd i).comp step).mul_const (supVal Y (l i))
  refine tendsto_nhds_unique (derivative H.left H.right hy) (hu.congr fun j => ?_)
  rw [layers H F hy (shrink_in j).1,endpoint H F hy,←Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring

theorem atoms (hk : PR.Solid K) (hz : 0∈interior K) (hx : PR.Solid X)
    (hp : Polytope K) (hq : Polytope X) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → Dual (m+2)) (a b d : ι → ℝ), Atoms K X l a b d := by
  obtain ⟨ι,inst,L,h,w,H⟩ := common hk hx hp hq
  obtain ⟨l,c,H⟩ := normalize H hz
  let F : ∀ i, NN.Frame (l i) := fun i => Classical.choice (NN.frame_exists (H.nonzero i))
  choose d hd hs hl using fun i => BEG.atom H (by omega) (F i)
  have hin : Function.Injective l := by
    intro i j he
    by_contra hn
    obtain ⟨x,hx,hs⟩ := H.face _ (shrink_in 0) i
    obtain ⟨y,hy,hu⟩ := H.face _ (shrink_in 0) j
    have h₁ := hs j (Ne.symm hn)
    have h₂ := hu i hn
    rw [he] at hx h₂
    exact (not_lt.mpr (hx.symm.trans_le h₁.le)) (hy.symm.trans_lt h₂)
  refine ⟨ι,inst,l,_,_,d,hin,fun i => (BEG.bounds H i).1,fun _ hy => endpoint H F hy,
    fun _ hy => endpoint (reverse H) F hy,fun _ hy => integrate H F hs hy,?_,hd,hl⟩
  intro i
  rw [←BEG.mass_left H (F i)]
  exact BEF.mass_nn K (F i)

end Planar.BEM
