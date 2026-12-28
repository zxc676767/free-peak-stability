import HPRidgeForm

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HP
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {K P U W Y Z : V} {a b c f g h t : ℝ}

namespace Form
variable (A : Form V)
variable {L : V →ₗ[ℝ] ℝ}

def ratio (K : V) (L : V →ₗ[ℝ] ℝ) (W : V) := L W / Real.sqrt (A.ridge K W W)
def radius (K : V) (L : V →ₗ[ℝ] ℝ) := sSup (Set.range (A.ratio K L))

theorem ridge_cs (hk : A.B K K = 1) (W P : V) :
    A.ridge K W P ^ 2 ≤ A.ridge K W W * A.ridge K P P := by
  rw [A.ridge_diag hk,A.ridge_diag hk,A.ridge_diag hk,neg_sq,neg_mul_neg]
  exact A.cs hk (A.orth_tang hk W) (A.orth_tang hk P)

theorem ratio_le (hk : A.B K K=1) (hp : ∀ W, L W = A.ridge K W P) (W : V) :
    A.ratio K L W ≤ Real.sqrt (A.ridge K P P) := by
  rw [ratio,hp]
  rcases (A.ridge_psd hk W).eq_or_lt with h|h
  · rw [← h,Real.sqrt_zero,div_zero]
    exact Real.sqrt_nonneg _
  rw [div_le_iff₀ (Real.sqrt_pos.mpr h)]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt (A.ridge_psd hk P),Real.sq_sqrt h.le,mul_comm]
  exact A.ridge_cs hk W P

theorem ratio_self (hk : A.B K K=1) (hp : ∀ W, L W = A.ridge K W P) :
    A.ratio K L P = Real.sqrt (A.ridge K P P) := by
  rw [ratio,hp]
  rcases (A.ridge_psd hk P).eq_or_lt with h|h
  · rw [← h,Real.sqrt_zero,div_zero]
  rw [div_eq_iff (Real.sqrt_pos.mpr h).ne',← sq,Real.sq_sqrt h.le]

theorem radius_eq (hk : A.B K K=1) (hp : ∀ W, L W = A.ridge K W P) :
    A.radius K L = Real.sqrt (A.ridge K P P) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨P,A.ratio_self hk hp⟩,?_⟩
  rintro _ ⟨W,rfl⟩
  exact A.ratio_le hk hp W

theorem ridge_expand (K W P : V) (t : ℝ) :
    A.ridge K (W-t • P) (W-t • P) =
      A.ridge K W W-2*t*A.ridge K W P+t^2*A.ridge K P P := by
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [A.ridge_symm K P W]
  ring

theorem ratio_exact (hk : A.B K K=1) (hp : ∀ W, L W = A.ridge K W P)
    (ht : 0 < A.ridge K P P) (W : V) :
    A.ratio K L W = A.radius K L ↔
      ∃ t : ℝ, 0<t ∧ ∃ u : ℝ, A.Radical ((W-t • P)-u • K) := by
  rw [A.radius_eq hk hp,ratio,hp]
  have hs := Real.sqrt_pos.mpr ht
  constructor
  · intro he
    have hb : 0 < A.ridge K W W := by
      rcases (A.ridge_psd hk W).eq_or_lt with h|h
      · rw [← h,Real.sqrt_zero,div_zero] at he
        exact (hs.ne he).elim
      exact h
    have hw := Real.sqrt_pos.mpr hb
    rw [div_eq_iff hw.ne'] at he
    refine ⟨_,div_pos hw hs,(A.null_space hk _).mp ?_⟩
    rw [A.ridge_expand,he]
    have hw' := Real.sq_sqrt hb.le
    have hs' := Real.sq_sqrt ht.le
    generalize Real.sqrt (A.ridge K W W) = w at *
    generalize Real.sqrt (A.ridge K P P) = p at *
    rw [← hw',← hs']
    field_simp
    ring
  rintro ⟨t,ht',u,hu⟩
  have hv := (A.null_space hk _).mpr ⟨u,hu⟩
  have hm := congrArg (fun l : V →ₗ[ℝ] ℝ => l P) (LinearMap.mem_ker.mp ((A.ridge_ker_iff hk _).mp hv))
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.zero_apply,sub_eq_zero] at hm
  rw [A.ridge_expand,hm] at hv
  have hw : A.ridge K W W = t^2*A.ridge K P P := by linarith only [hv]
  rw [hw,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht'.le,hm,div_eq_iff (mul_pos ht' hs).ne']
  rw [← mul_assoc,mul_comm _ t,mul_assoc,← sq,Real.sq_sqrt ht.le]

end Form

end Planar.HP
