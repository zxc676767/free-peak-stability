import BENBase
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology Classical Pointwise
namespace Planar.BEN
open Dimension NI ND NP NJ ON OQ BBC
variable {m : ℕ} {K A B C D X Y Z W : Set (Space (m+2))} {r s t u v a b : ℝ}

variable {f g : Dual (m+2) → ℝ} {p q : Dual (m+2)} {S : Finset (Dual (m+2))}

theorem separate (hk : PR.Solid K) (hp : supVal K p=1) (hq : supVal K q=1)
    (hne : p≠q) (r : ℝ) : ∃ g, SupportDiff g ∧ g p=r ∧ g q=0 := by
  obtain ⟨x,hx⟩ : ∃ x,p x≠q x := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  let y := (r/(p x-q x)) • x
  refine ⟨_,(point hk y).add (const hk (-q y)),?_,by dsimp only;rw [hq];ring⟩
  simp only [y,map_smul,smul_eq_mul,hp]
  field_simp [sub_ne_zero.mpr hx]
  ring

theorem hat (hk : PR.Solid K) (hp : supVal K p=1)
    (hs : ∀ q∈S, supVal K q=1) (hn : p∉S) (hr : 0≤r) :
    ∃ g, SupportDiff g ∧ g p=r ∧ ∀ q∈S, g q=0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,const hk r,by rw [hp,mul_one],by simp⟩
  | @insert q S _ ih =>
    rw [Finset.forall_mem_insert] at hs
    rw [Finset.mem_insert,not_or] at hn
    obtain ⟨g,hg,hgp,hgS⟩ := ih hs.2 hn.2
    obtain ⟨u,hu,hup,huq⟩ := separate hk hp hs.1 hn.1 r
    refine ⟨_,(hg.min hu).max (zero hk),by simp [hgp,hup,max_eq_left hr],?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨max_eq_right ((min_le_right ..).trans_eq huq),
      fun i hi => max_eq_right ((min_le_left ..).trans_eq (hgS i hi))⟩

theorem arrow (hk : PR.Solid K) (hp : supVal K p=1)
    (hs : ∀ q∈S, supVal K q=1) (hn : p∉S) (r : ℝ) :
    ∃ g, SupportDiff g ∧ g p=r ∧ ∀ q∈S, g q=0 := by
  rcases le_total 0 r with hr|hr
  · exact hat hk hp hs hn hr
  obtain ⟨g,hg,hp',hs'⟩ := hat hk hp hs hn (neg_nonneg.mpr hr)
  exact ⟨_,hg.neg,by simp [hp'],fun q hq => by simp [hs' q hq]⟩

theorem interpolate (hk : PR.Solid K) (hs : ∀ p∈S, supVal K p=1)
    (f : Dual (m+2) → ℝ) :
    ∃ g, SupportDiff g ∧ ∀ p∈S, g p=f p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨_,zero hk,by simp⟩
  | @insert p S hn ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨g,hg,hS⟩ := ih hs.2
    obtain ⟨u,hu,hu',huS⟩ := arrow hk hs.1 hs.2 hn (f p-g p)
    refine ⟨_,hg.add hu,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨by simp [hu'],fun q hq => by simp [hS q hq,huS q hq]⟩

end Planar.BEN
