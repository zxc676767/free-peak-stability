import Z7NShape
import Z7NCoupled
import Z7DFirst
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical
namespace Planar.Z7N
variable {n : ℕ} {a b x y z t : ℝ}

open QP Z7P
variable {c D : ℝ} {p : Family}

def weights (c D : ℝ) (m : ℕ) := wt c (gam c) (rad D m) m
def blocks (c D : ℝ) : Blocks := fun j =>
  block c (gam c) (rad D (msize j)) (weights c D (msize j))
def Rlaw (c D : ℝ) (j : ℕ) :=
  centeredLaw c (gam c) (rad D (msize j)) (weights c D (msize j)) (msize j)
def standard (c D : ℝ) := Real.sqrt (residual c D)*(1/Real.sqrt (c^2))
def skew (c D : ℝ) := gam c / D * (1 / Real.sqrt (c^2))
def target (c D : ℝ) := limitLaw c (standard c D) (skew c D)
instance target_prob (c D : ℝ) : IsProbabilityMeasure (target c D) :=
  limit_prob _ _ _

def ready (c D : ℝ) : Prop := ∀ m : ℕ, 0 < m → ∀ k ≤ m, ∃ a : ℝ,
    JP.Cert (part c (gam c) (rad D m) (weights c D m) k)
      (centeredLaw c (gam c) (rad D m) (weights c D m) k) (c^2*((k:ℝ)+1)) a

theorem good_blocks (h : Z7P.Good c D) (H : ready c D) :
    Good (blocks c D) (Rlaw c D) (c^2) := by
  refine ⟨sq_pos_of_pos h.hc.1,fun j => block_meas _ _ _ (h.wt_pos (msize_pos j)),?_,?_⟩
  · intro j t ht ht'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    rw [← msize_succ j] at ht'
    obtain ⟨a,ha⟩ := H _ (msize_pos j) k (Nat.le_of_succ_le_succ ht')
    rw [Nat.cast_succ]
    exact ⟨_,a,ha⟩
  intro j
  rw [← msize_succ j,Nat.cast_succ]
  exact H _ (msize_pos j) _ le_rfl

theorem limiting_moments (h : Z7P.Good c D) :
    ∃ t : ℝ, t ≠ 0 ∧ Moments (target c D) (fun x => x) 1 t := by
  obtain ⟨p,t,hp,ht⟩ := first_moments h.hc
  have hcore : Moments CX.noise (core c) p t := hp
  have hs : sigma c = p := hcore.variance
  have hv : 0 < skew c D := by
    have hγ := h.hγ
    have hD := h.D_pos
    have hc := h.hc.1
    unfold skew; positivity
  have hu : (skew c D)^2 * p + (standard c D)^2 * 1 = 1 := by
    have hc := h.hc.1
    have hd := h.D_pos
    unfold skew standard
    rw [mul_pow,mul_pow,div_pow (1:ℝ),Real.sq_sqrt (sq_nonneg _),
      Real.sq_sqrt (residual_pos h).le,residual,hs]
    field_simp
    ring
  have hh : Moments (target c D) (fun x => x)
      ((skew c D)^2*p+(standard c D)^2*1) ((skew c D)^3*t+(standard c D)^3*0) :=
    QE.push_moments ((QE.scale_moments hcore (skew c D)).prod
      (QE.scale_moments QE.normal_moments (standard c D)))
  rw [hu,mul_zero,add_zero] at hh
  exact ⟨_,mul_ne_zero (pow_ne_zero _ hv.ne') ht,hh⟩

theorem skew_pos (h : Z7P.Good c D) : 0 < skew c D :=
  mul_pos (div_pos h.hγ h.D_pos) (one_div_pos.mpr (Real.sqrt_pos.mpr (sq_pos_of_pos h.hc.1)))

theorem target_not_normal (h : Z7P.Good c D) (m s : ℝ) :
    target c D ≠ QE.normal.map (fun x => m+s*x) := by
  obtain ⟨p,t,hp,ht⟩ := first_moments h.hc
  exact nongaussian (c:=c) hp ht _ (skew_pos h) m s

theorem weak (h : Z7P.Good c D) (H : ready c D)
    (g : Series (process (blocks c D)) p) :
    Tendsto (g.normalized ∘ JP.endAt 1) atTop (𝓝 (asProb (target c D) (target_prob _ _))) := by
  obtain ⟨P,hp,hi,ht,he⟩ := (good_blocks h H).decompose g
  apply weak_of_cdf (fun j => g.law_prob (JP.endAt 1 j))
  intro t
  simp_rw [he]
  have hv := one_div_pos.mpr (Real.sqrt_pos.mpr (sq_pos_of_pos h.hc.1))
  have hu := mul_pos (Real.sqrt_pos.mpr (residual_pos h)) hv
  exact coupled h.hc.2 h.D_pos (gam c) hp hi ht msize_top (shape_top h)
    (scale_top (sq_pos_of_pos h.hc.1)) hu hv (shape_scale h) (size_scale (sq_pos_of_pos h.hc.1)) t

theorem failure (h : Z7P.Good c D) (H : ready c D)
    (g : Series (process (blocks c D)) p) :
    ¬ Tendsto g.normalized atTop (𝓝 (asProb QE.normal QE.normal_prob)) := by
  intro ht
  have he := tendsto_nhds_unique (weak h H g) (ht.comp ends_strict.tendsto_atTop)
  have hn := target_not_normal h 0 1
  simp only [one_mul,zero_add] at hn
  have hh : target c D = QE.normal :=
    congrArg (fun P : ProbabilityMeasure ℝ => (P : Measure ℝ)) he
  exact hn (by rw [hh];exact Measure.map_id.symm)

end Planar.Z7N
