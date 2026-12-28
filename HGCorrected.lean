import HGRough
import HGOrigin

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology Classical
namespace Planar.HG
open Dimension ND BP BL Ref HB
variable {n m : ℕ} {s c t u v a b d y y' : ℝ} {U V W : Set (Space n)} {z : Space n}

variable {f : Space n → ℝ} {k r w : ℝ}

theorem body_nested (hf : Law s f) (hc : 0 ≤ c) (k : ℝ) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (hab : a<b) :
    ∀ y ∈ body s f k c z a, ((a+c)/(b+c)) • y ∈ body s f k c z b := by
  intro y hy
  change z+(k*(b+c)) • (((a+c)/(b+c)) • y) ∈ BP.K s f b
  rw [smul_smul,mul_assoc,mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg hb.1 hc).ne']
  have hle : BP.time s a ≤ BP.time s b := by
    rw [← (T_strict s).le_iff_le,T_time ha,T_time hb]
    exact hab.le
  exact PR.nested hf hle hy

theorem correct_origin (hf : Law s f) (hc : 0 ≤ c) (hk : 0<k) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (hab : a<b)
    (hsmall : delta (body s f k c z a) (body s f k c z b) < volume.real (body s f k c z b)) :
    let H := body s f k c z
    delta (H b) (augment (H b)) ≤ ((b+c)/(b-a))^n * delta (H a) (H b) := by
  intro H
  have hp := add_pos_of_pos_of_nonneg hb.1 hc
  have hr := div_nonneg (add_pos_of_pos_of_nonneg ha.1 hc).le hp.le
  have hr' : (a+c)/(b+c)<1 := (div_lt_one hp).mpr (add_lt_add_right hab c)
  have h := augment_bound (body_solid hf hk hc z ha) (body_solid hf hk hc z hb) hr hr'
    (body_nested hf hc k z ha hb hab) hsmall
  rw [show 1-(a+c)/(b+c)=(b-a)/(b+c) by field_simp,inv_div] at h
  exact h

/-- A single comparison body containing the vertex works simultaneously for
every level, with no regularity assumptions beyond Law. -/
theorem rough_corrected (hf : Law s f) (hc : 0 ≤ c) (hk : 0<k) (z : Space n)
    (ha : a ∈ BP.interval s) (hb : b ∈ BP.interval s) (hab : a<b)
    (hsmall : delta (body s f k c z a) (body s f k c z b) < volume.real (body s f k c z b)) :
    let H := body s f k c z
    PR.Solid (augment (H b)) ∧ 0 ∈ augment (H b) ∧ ∀ t ∈ BP.interval s,
      delta (BP.K s f t) (shell (augment (H b)) z (k*(t+c))) ≤
        |volume.real (BP.K s f t) - (k*(t+c))^n * volume.real (H b)| +
        (4*(k*(b+c)*(t+b)/(b-a))^n + (k*(t+c))^n*((b+c)/(b-a))^n) * delta (H a) (H b) := by
  intro H
  have hV := body_solid hf hk hc z hb
  have hW := augment_solid hV
  refine ⟨hW,zero_augment _,?_⟩
  intro t ht
  have hp := mul_pos hk (add_pos_of_pos_of_nonneg ht.1 hc)
  refine (delta_triangle (hf.level_compact _) (BL.shell_compact hV z (k*(t+c))) (BL.shell_compact hW _ _)).trans ?_
  rw [delta_shell _ _ _ hp,add_mul (4*_ ),mul_assoc ((k*(t+c))^n),← add_assoc]
  exact add_le_add (rough hf hc hk z ha hb ht hab)
    (mul_le_mul_of_nonneg_left (correct_origin hf hc hk z ha hb hab hsmall) (pow_pos hp n).le)

end Planar.HG
