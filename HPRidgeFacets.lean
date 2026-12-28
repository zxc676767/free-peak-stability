import HPRidge

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}

/-- Coordinates for the Hessian of a polytope with facet index ι and
ridge index κ. The ambient space for translation parameters is E.
The geometric Hessian and inertia theorem enter via 'Laws' below. -/
structure Facets (ι κ E : Type*) [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] where
  n : ℕ
  vol : ℝ
  m : ι → ℝ
  h : ι → ℝ
  normal : ι → E →ₗ[ℝ] ℝ
  i : κ → ι
  j : κ → ι
  size : κ → ℝ
  angle : κ → ℝ

namespace Facets

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : Facets ι κ V)

def mean (W : ι → ℝ) := (∑ i, D.m i*W i)/((D.n:ℝ)*D.vol)
def quadratic (W : ι → ℝ) :=
  (∑ k, D.size k * ((2*W (D.i k)*W (D.j k) -
    Real.cos (D.angle k)*((W (D.i k))^2+(W (D.j k))^2))/Real.sin (D.angle k))) /
    ((D.n:ℝ)*((D.n:ℝ)-1)*D.vol)
def Q (W : ι → ℝ) := D.mean W ^2 - D.quadratic W

def test (c : ℝ) (α : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun W := (∑ i, D.m i*(α i-c)*W i)/D.vol
  map_add' X Y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  map_smul' t W := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

def ratio (c : ℝ) (α W : ι → ℝ) := D.test c α W / Real.sqrt (D.Q W)
def value (c : ℝ) (α : ι → ℝ) := sSup (D.ratio c α '' {W | 0<D.Q W})

/-- Polarized volume identities and identification of the kernel of the
normalized volume Hessian. No assertion about the nullspace of Q or
about its optimization is required here. -/
structure Laws (A : Form (ι → ℝ)) : Prop where
  unit : A.B D.h D.h=1
  mixed : ∀ W, A.B W D.h = D.mean W
  hessian : ∀ W, A.B W W=D.quadratic W
  translations : ∀ W, A.Radical W ↔ ∃ z : V, ∀ i, W i = D.normal i z

structure Balance (c : ℝ) (α : ι → ℝ) : Prop where
  faces : (∑ i, D.m i*D.h i*α i) = (D.n:ℝ)*D.vol*c
  normal : ∀ z : V, (∑ i, D.m i*α i*D.normal i z)=0

variable {D} {A : Form (ι → ℝ)} {α : ι → ℝ}

theorem Laws.energy (H : D.Laws A) (W : ι → ℝ) :
    A.ridge D.h W W=D.Q W := by
  rw [A.ridge_formula,H.mixed,H.hessian,Q,sq]

theorem Laws.psd (H : D.Laws A) (W : ι → ℝ) : 0 ≤ D.Q W := by
  rw [← H.energy W]
  exact A.ridge_psd H.unit W

theorem Laws.pos_vol (H : D.Laws A) : (D.n:ℝ)*D.vol ≠ 0 := by
  have hu := H.unit
  rw [H.mixed,mean] at hu
  exact fun hz => by simp [hz] at hu

theorem Laws.valid (H : D.Laws A) (h : D.Balance c α) : D.test c α ∈ A.feasible D.h := by
  have hm : (∑ i, D.m i*D.h i)=(D.n:ℝ)*D.vol :=
    (div_eq_iff H.pos_vol).mp ((H.mixed D.h).symm.trans H.unit) |>.trans (one_mul _)
  constructor
  · have he (i : ι) : D.m i*(α i-c)*D.h i=D.m i*D.h i*α i - c*(D.m i*D.h i) := by ring
    change (∑ i, D.m i*(α i-c)*D.h i)/D.vol=0
    simp_rw [he]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hm,h.faces,mul_comm c,sub_self,zero_div]
  intro W hw
  have hn : (∑ i, D.m i*W i)=0 := by
    have ht := hw D.h
    rw [H.mixed,mean,div_eq_zero_iff] at ht
    exact ht.resolve_right H.pos_vol
  obtain ⟨z,hz⟩ := (H.translations W).mp hw
  have he (i : ι) : D.m i*(α i-c)*W i=D.m i*α i*D.normal i z - c*(D.m i*W i) := by
    rw [hz];ring
  change (∑ i, D.m i*(α i-c)*W i)/D.vol=0
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hn,h.normal]
  simp

theorem Laws.optimal (H : D.Laws A) (h : D.Balance c α) :
    ∃ P : ι → ℝ, (∀ W, D.test c α W = A.ridge D.h W P) ∧
      D.value c α=Real.sqrt (D.test c α P) ∧
      (0<D.value c α → ∀ W, D.ratio c α W=D.value c α ↔
         ∃ t : ℝ, 0<t ∧ ∃ u : ℝ, ∃ z : V, ∀ i, W i = t*P i + u*D.h i + D.normal i z) := by
  have hv : D.ratio c α = A.ratio D.h (D.test c α) := by ext W;rw [ratio,Form.ratio,H.energy]
  have hs : D.value c α = A.score D.h (D.test c α) := by simp_rw [value,hv,Form.score,H.energy]
  rw [hv,hs]
  obtain ⟨P,hp,hm,ht⟩ := A.maximizing H.unit (H.valid h)
  refine ⟨P,hp,hm,?_⟩
  intro hh W
  rw [ht hh W]
  simp_rw [H.translations]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  apply exists_congr
  intro u
  apply exists_congr
  intro z
  apply forall_congr'
  intro i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> intro he <;> linarith only [he]

theorem Laws.null_iff (H : D.Laws A) (W : ι → ℝ) :
    D.Q W=0 ↔ ∃ t : ℝ, ∃ z : V, ∀ i, W i=t*D.h i+D.normal i z := by
  rw [← H.energy,A.null_space H.unit]
  simp_rw [H.translations]
  apply exists_congr
  intro t
  apply exists_congr
  intro z
  apply forall_congr'
  intro i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  constructor <;> intro he <;> linarith only [he]

theorem Laws.invariant (H : D.Laws A) (h : D.Balance c α)
    (W Z : ι → ℝ) (hz : D.Q Z=0) :
    D.Q (W+Z)=D.Q W ∧ D.test c α (W+Z)=D.test c α W ∧
      D.ratio c α (W+Z)=D.ratio c α W := by
  have hn : A.ridge D.h Z = 0 := LinearMap.mem_ker.mp ((A.ridge_ker_iff H.unit Z).mp
    ((H.energy Z).trans hz))
  have hq : D.Q (W+Z) = D.Q W := by
    rw [← H.energy,map_add (A.ridge D.h) W Z,hn,add_zero,map_add,A.ridge_symm D.h W Z,hn,
      LinearMap.zero_apply,add_zero,H.energy]
  have ht : D.test c α (W+Z) = D.test c α W := by
    obtain ⟨P,hp,_⟩ := H.optimal h
    rw [hp,hp,map_add,hn,add_zero]
  exact ⟨hq,ht,by rw [ratio,hq,ht,ratio]⟩

/-- If p has strictly positive slack at every facet, every velocity is
equivalent to one with all offsets positive, by adding a homothety about p. -/
theorem Laws.positive (H : D.Laws A) (h : D.Balance c α)
    (p : V) (hst : ∀ i, D.normal i p < D.h i) (W : ι → ℝ) :
    ∃ R : ℝ, 0<R ∧ ∃ Y : ι → ℝ,
      (∀ i, Y i=W i+R*(D.h i-D.normal i p)) ∧ (∀ i, 0<Y i) ∧
      D.Q Y=D.Q W ∧ D.test c α Y=D.test c α W ∧
      D.ratio c α Y=D.ratio c α W := by
  let b := fun i => |W i| / (D.h i-D.normal i p)
  have hb (i : ι) : 0 ≤ b i := div_nonneg (abs_nonneg _) (sub_pos.mpr (hst i)).le
  let R := (∑ i, b i)+1
  have hr : 0<R := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hb i) one_pos
  let Z := fun i => R*(D.h i-D.normal i p)
  have hz : D.Q Z=0 := by
    refine (H.null_iff Z).mpr ⟨R,(-R) • p,?_⟩
    intro i
    rw [map_smul,smul_eq_mul]
    dsimp [Z]
    ring
  refine ⟨R,hr,W+Z,fun _ => rfl,?_,H.invariant h W Z hz⟩
  intro i
  have ht : b i < R :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i))
      (lt_add_one _)
  have hs : |W i| < Z i := (div_lt_iff₀ (sub_pos.mpr (hst i))).mp ht
  change 0<W i + Z i
  linarith only [hs,neg_le_abs (W i)]

end Facets

end Planar.HP
