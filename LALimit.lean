import LASharp

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LA
open Dimension ND BP Ref CX JS JGTV
variable {s u v a b x y t l r c d e : ℝ} {z : Space 2} {f : Space 2 → ℝ}

def eligible (u v x y : ℝ) : Prop := 0<x ∧ x≤u ∧ v≤y ∧ (x=u ∨ y=v)

def least (s u v : ℝ) (f : Space 2 → ℝ) :=
  ⨆ z, ⨅ x : ℝ, ⨅ y : ℝ, ⨅ _ : eligible u v x y, ((ratio s u v f z x y : ℝ) : EReal)

theorem least_limsup (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) :
    limsup (least s u v) (near 2 s) ≤ (1:EReal) := by
  apply (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro t ht
  obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real ht
  obtain ⟨a,b,ha,hu,hv,hw⟩ := sharp hs h (show 1<r by exact_mod_cast hr)
  filter_upwards [hw] with f hf
  refine iSup_le fun z => ?_
  obtain ⟨x,y,hx,hy⟩ := hf z
  obtain ⟨hx',_,hx₁,hy₁⟩ := hx.bounds h hu hv
  have he : eligible u v x y := by
    refine ⟨ha.trans_le hx'.1,hx₁,hy₁,?_⟩
    exact hx.elim (fun p => Or.inr p.2.2) (fun p => Or.inl p.1)
  exact iInf_le_of_le x (iInf_le_of_le y (iInf_le_of_le he
    ((EReal.coe_lt_coe_iff.mpr hy.2).trans hr').le))

theorem compact_pair (hs : 0<1+((2:ℕ):ℝ)*s) (h : Roots 2 s u v) (hr : 1<r)
    {F : ℕ → Space 2 → ℝ} (hF : Tendsto F atTop (near 2 s)) (Z : ℕ → Space 2) :
    ∃ (φ : ℕ → ℕ) (x y : ℕ → ℝ) (l t : ℝ), StrictMono φ ∧
      Tendsto x atTop (𝓝 l) ∧ Tendsto y atTop (𝓝 t) ∧ eligible u v l t ∧
      ∀ᶠ n in atTop, eligible u v (x n) (y n) ∧
        ratio s u v (F (φ n)) (Z (φ n)) (x n) (y n) ∈ Ico 0 r := by
  obtain ⟨a,b,ha,hu,hv,hw⟩ := sharp hs h hr
  let K := Icc a u ×ˢ ({v} : Set ℝ) ∪ ({u} : Set ℝ) ×ˢ Icc v b
  have hc : IsCompact K := (isCompact_Icc.prod isCompact_singleton).union
    (isCompact_singleton.prod isCompact_Icc)
  have hk {x y} (hp : (x,y)∈K) : eligible u v x y := by
    rcases hp with ⟨hx,hy⟩|⟨hx,hy⟩
    · change y=v at hy
      exact ⟨ha.trans_le hx.1,hx.2,hy.ge,Or.inr hy⟩
    change x=u at hx
    exact ⟨hx.symm ▸ h.lo,hx.le,hy.1,Or.inl hx⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hF.eventually hw)
  have hex : ∀ n : ℕ, ∃ w ∈ K,
      ratio s u v (F (n+N)) (Z (n+N)) w.1 w.2 ∈ Ico 0 r := by
    intro n
    obtain ⟨x,y,hxy,he⟩ := hN (n+N) (by omega) (Z _)
    refine ⟨(x,y),?_,he⟩
    exact hxy.elim (fun h => Or.inl ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
      (fun h => Or.inr ⟨h.1,h.2⟩)
  choose p hp hp' using hex
  obtain ⟨q,hq,φ,hφ,ht⟩ := hc.tendsto_subseq hp
  exact ⟨fun i => φ i+N,fun i => (p (φ i)).1,fun i => (p (φ i)).2,q.1,q.2,
    fun _ _ h => Nat.add_lt_add_right (hφ h) _,ht.fst_nhds,ht.snd_nhds,hk hq,
    Eventually.of_forall fun n => ⟨hk (hp (φ n)),hp' (φ n)⟩⟩

end Planar.LA
