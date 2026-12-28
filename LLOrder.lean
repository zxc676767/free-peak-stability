import LLBox

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical Pointwise
namespace Planar.LL
open Dimension ND BP Ref

variable {n : ℕ} {s u v a b t r C D ε : ℝ}
  {A B : Set (LI.E n)} {f : Space (n+1) → ℝ}

theorem square_scale (n : ℕ) (hu : 0<u) (hv : 0<v) :
    square n u = (fun x : LI.Z n => (0 : LI.Z n)+(u/v) • x) '' square n v := by
  have hr := div_pos hu hv
  ext x
  constructor
  · intro hx
    refine ⟨(u/v)⁻¹ • x,?_,by simp only [zero_add,smul_inv_smul₀ hr.ne']⟩
    intro i
    rw [PiLp.smul_apply,smul_eq_mul,← div_eq_inv_mul,mem_Icc]
    exact ⟨div_nonneg (hx i).1 hr.le,(div_le_iff₀ hr).mpr (by
      rw [mul_div_cancel₀ _ hv.ne']
      exact (hx i).2)⟩
  rintro ⟨y,hy,rfl⟩ i
  change ((0:LI.Z n)+(u/v) • y) i ∈ Icc 0 u
  rw [zero_add,PiLp.smul_apply,smul_eq_mul]
  exact ⟨mul_nonneg hr.le (hy i).1,
    (mul_le_mul_of_nonneg_left (hy i).2 hr.le).trans_eq (div_mul_cancel₀ _ hv.ne')⟩

theorem family (hs : 0 < 1+((n+1:ℕ):ℝ)*s) (ha : 0≤a) :
    Projected s (HB.lawFn n s a) := by
  obtain ⟨u,v,h⟩ := JS.roots_exist (Nat.succ_pos n) hs
  have hl := (HB.law hs ha).2.2
  have hu := h.lo
  have hv := h.lo.trans h.hi
  have hu' := T_pos s hu
  have hv' := T_pos s hv
  refine projected_of_pair h (coord n).symm (coord_mp n) (w:=0) (div_pos hu' hv') ?_
  rw [hl u hu,hl v hv,projected_box n ha hu',projected_box n ha hv',square_scale n hu' hv']

theorem lower (hn : 0<n) (hs : 0<1+((n+1:ℕ):ℝ)*s) :
    ∃ b>0, ∀ᶠ ε in 𝓝[>] (0:ℝ), b*Real.sqrt ε ≤ modulus n s ε := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hp := HI.ob_pos (m:=m) hs
  refine ⟨HI.ob m s*((m+2:ℕ):ℝ),by positivity,?_⟩
  filter_upwards [HB.adjust_ready (Nat.succ_pos _) hs,
    (HB.adjust_limit (Nat.succ_pos _) hs).eventually (HI.small_gap (m:=m) hs)] with ε he hd
  obtain ⟨_,hc,hl,hv⟩ := he
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hl hp.le).trans (hd.trans ?_)
  have hf := (HB.law (m:=m+1) hs hc.le).1
  unfold modulus
  refine le_csSup ⟨1,?_⟩ ⟨_,hf,family hs hc.le,((HB.exact_gap (m:=m+1) hs hc.le).trans hv).le,rfl⟩
  rintro _ ⟨f,hf',_,_,rfl⟩
  exact JGTV.dist_le_one hf' (Nat.succ_pos _) hs

open Asymptotics

theorem no_faster (hn : 0<n) (hs : 0<1+((n+1:ℕ):ℝ)*s) {p : ℝ} (hp : (1:ℝ)/2 < p) :
    ¬ modulus n s =O[𝓝[>] (0:ℝ)] (fun ε => ε ^ p) := by
  intro ho
  obtain ⟨C,_,hC⟩ := isBigO_iff'.mp ho
  obtain ⟨b,hb,h⟩ := lower hn hs
  have h₀ : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,he,hl,hv⟩ :=
    (h₀.and (hC.and (h.and ((HB.power_small hp C).eventually (gt_mem_nhds hb))))).exists
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (Real.rpow_pos_of_pos hε p).le] at he
  exact (not_le.mpr ((div_lt_iff₀ (Real.sqrt_pos.mpr hε)).mp hv))
    (hl.trans ((le_abs_self _).trans he))

theorem sqrt_order (hn : 0<n) (hs : 0<1+((n+1:ℕ):ℝ)*s)
    (hC : 0<C) (hU : Upper n C) (hG : Gap n) (hS : Shift n) :
    modulus n s =Θ[𝓝[>] (0:ℝ)] Real.sqrt := by
  obtain ⟨B,hB,hb⟩ := lower hn hs
  obtain ⟨D,_,hd⟩ := global_modulus hs hC hU hG hS
  constructor
  · refine isBigO_iff.mpr ⟨D,?_⟩
    filter_upwards [self_mem_nhdsWithin,hb] with ε he hl
    have hp := (mul_nonneg hB.le (Real.sqrt_nonneg ε)).trans hl
    rw [Real.norm_of_nonneg hp,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hd ε (show 0<ε from he).le
  refine isBigO_iff.mpr ⟨B⁻¹,?_⟩
  filter_upwards [hb] with ε hl
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg ε),Real.norm_eq_abs,le_inv_mul_iff₀ hB]
  exact hl.trans (le_abs_self _)

end Planar.LL
