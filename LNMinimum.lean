import LNPool

noncomputable section
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped ENNReal Topology Classical RealInnerProductSpace
namespace Planar.LN
open Dimension
variable {n : ℕ} {A B : Set (Space n)} {f g : Space n → ℝ} {x y : Space n}

variable {L : ℝ}

structure Test (A B : Set (Space n)) (f g : Space n → ℝ) : Prop where
  feasible : Valid A B f g
  bound : Bdd B g
  left : IntegrableOn f A
  right : IntegrableOn g B

structure Minimum (A B : Set (Space n)) (f g : Space n → ℝ) : Prop where
  first : Continuous f
  second : Continuous g
  convex : ConvexOn ℝ A f
  feasible : Valid A B f g
  minimal : ∀ u v, Test A B u v → score A B (f,g) ≤ score A B (u,v)

/-- Double conjugation gives an equi-Lipschitz feasible pair below the
    original one; shifting by opposite constants preserves the score. -/
theorem reduce (ha : IsCompact A) (hb : IsCompact B) (hc : Convex ℝ A)
    (hna : A.Nonempty) (hnb : B.Nonempty)
    (hA : volume.real A = 1) (hB : volume.real B = 1)
    (hL : 0<L) (hr : Radius A L) (hs : Radius B L)
    (ht : Test A B f g) :
    ∃ u v, (u,v) ∈ pairs A B L ∧ ConvexOn ℝ A u ∧ score A B (u,v) ≤ score A B (f,g) := by
  let p := conjugate B g
  let q := conjugate A p
  have hp : Regular L p := conj_regular hnb hs ht.bound
  have hp' := Regular.cont hL hp
  have hpb := Bdd.of_cont ha hp'
  have hq : Regular L q := conj_regular hna hr hpb
  have hq' := Regular.cont hL hq
  have hpq : Valid A B p q := conj_reverse hr hpb
  have h₁ (x) (hx : x ∈ A) : p x ≤ f x :=
    conj_le hnb fun y hy => by linarith only [ht.feasible x hx y hy]
  have h₂ (y) (hy : y ∈ B) : q y ≤ g y := by
    refine conj_le hna fun x _ => ?_
    rw [real_inner_comm]
    have h : ⟪x,y⟫-g y ≤ p x := conj_ge hs ht.bound hy x
    linarith only [h]
  let u := fun x => p x - p 0
  let v := fun y => q y + p 0
  have hu : u ∈ pool n L := by
    refine ⟨fun x y => ?_,by simp [u,mul_self_nonneg]⟩
    rw [show u x - u y = p x - p y by unfold u;ring]
    exact hp x y
  have hv : v ∈ pool n L := by
    refine ⟨fun x y => ?_,conj_shift hp hna hr hL hpb⟩
    rw [show v x - v y = q x - q y by unfold v;ring]
    exact hq x y
  refine ⟨u,v,⟨⟨hu,hv⟩,?_⟩,?_,?_⟩
  · intro x hx y hy
    change ⟪x,y⟫ ≤ p x - p 0 + (q y+p 0)
    linarith only [hpq x hx y hy]
  · refine ⟨hc,?_⟩
    intro x hx y hy r t hr' ht' he
    have hp₁ : ConvexOn ℝ A p := conj_convex hc hnb hs ht.bound
    have h := hp₁.2 hx hy hr' ht' he
    simp only [u,smul_eq_mul] at h ⊢
    linarith only [h,congrArg (fun z => z*p 0) he]
  have hi := hp'.continuousOn.integrableOn_compact (μ:=volume) ha
  have hj := hq'.continuousOn.integrableOn_compact (μ:=volume) hb
  have h₃ := setIntegral_mono_on hi ht.left ha.measurableSet h₁
  have h₄ := setIntegral_mono_on hj ht.right hb.measurableSet h₂
  have h₅ : IntegrableOn (fun _ => p 0) A :=
    integrableOn_const.mpr (Or.inr ha.measure_lt_top)
  have h₆ : IntegrableOn (fun _ => p 0) B :=
    integrableOn_const.mpr (Or.inr hb.measure_lt_top)
  simp only [score,u,v]
  rw [integral_sub hi h₅,integral_add hj h₆,setIntegral_const,setIntegral_const,hA,hB]
  linarith only [h₃,h₄]


theorem unit_nonempty (hA : volume.real A=1) : A.Nonempty := by
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he] at hA
  simp at hA

theorem minimum_exists (ha : IsCompact A) (hb : IsCompact B) (hc : Convex ℝ A)
    (hA : volume.real A=1) (hB : volume.real B=1) :
    ∃ f g, Minimum A B f g := by
  obtain ⟨M,hM⟩ := (ha.union hb).exists_bound_of_continuousOn continuous_id.continuousOn
  let L := |M|+1
  have hL : 0<L := by unfold L;positivity
  have h : M≤L := (le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)
  have hr : Radius A L := fun _ hx => (hM _ (Or.inl hx)).trans h
  have hs : Radius B L := fun _ hx => (hM _ (Or.inr hx)).trans h
  obtain ⟨⟨u,v⟩,hu,hm⟩ := (pairs_compact A B L).exists_isMinOn
    (pairs_nonempty hL hr hs) (score_cont ha hb hA hB hL)
  have h₁ : Continuous u := Regular.cont hL hu.1.1.1
  have h₂ : Continuous v := Regular.cont hL hu.1.2.1
  have ht : Test A B u v := ⟨hu.2,Bdd.of_cont hb h₂,
    h₁.continuousOn.integrableOn_compact ha,h₂.continuousOn.integrableOn_compact hb⟩
  have hna := unit_nonempty hA
  have hnb := unit_nonempty hB
  obtain ⟨f,g,hf,hc',he⟩ := reduce ha hb hc hna hnb hA hB hL hr hs ht
  refine ⟨f,g,Regular.cont hL hf.1.1.1,Regular.cont hL hf.1.2.1,hc',hf.2,?_⟩
  intro a b ht'
  obtain ⟨w,z,hz,_,hw⟩ := reduce ha hb hc hna hnb hA hB hL hr hs ht'
  exact he.trans ((hm hz).trans hw)

end Planar.LN

