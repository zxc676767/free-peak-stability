import BLLogRegion
import BLWidth
import BLDomain
import BLUniform

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.JI
open Dimension ND BL
variable {n : ℕ} {s a b c m k v : ℝ} {f g : Space n → ℝ}

/-- The full prescribed-peak region in the log-concave case, including
both singular endpoint means and strict separation in the interior. -/
theorem log_region (hn : 0 < n) (hk : 0 < k) :
    Region n 0 k 0 = {0} ∧ Region n 0 k n = {(n:ℝ)} ∧
    (∀ f : Space n → ℝ, Law 0 f → mean f ∈ Icc (0:ℝ) n) ∧
    ∀ m ∈ Ioo (0:ℝ) n,
      ∃ a c : ℝ, (0 < a ∧ (n:ℝ)-m = HD.deficit n a) ∧
        (0 < c ∧ (n:ℝ)-m = c-HD.r n c) ∧
        (∀ x > 0, (n:ℝ)-m = HD.deficit n x → x = a) ∧
        (∀ x > 0, (n:ℝ)-m = x-HD.r n x → x = c) ∧
        Region n 0 k m = Icc (m-(a-m)*((n:ℝ)-m)) ((n:ℝ)-m*HD.r n c) ∧
        m-(a-m)*((n:ℝ)-m) < (n:ℝ)-m*HD.r n c ∧
        (m-(a-m)*((n:ℝ)-m)) ∈ Region n 0 k m ∧
        ((n:ℝ)-m*HD.r n c) ∈ Region n 0 k m ∧
        ∀ f : Space n → ℝ, Law 0 f → mean f = m →
          (variance f = m-(a-m)*((n:ℝ)-m) ↔ PR.Model (level f) (Ici 0) (fun y => min y a)) ∧
          (variance f = (n:ℝ)-m*HD.r n c ↔ PR.Model (level f) (Ici 0) (fun y => y+c)) := by
  have hs : 0 < (1:ℝ)+(n:ℝ)*0 := by simp
  obtain ⟨h₁,h₂⟩ := region_ends hn hs hk
  rw [mu_log,sigma_log] at h₂
  refine ⟨h₁,h₂,fun _ hf => by simpa only [mu_log] using admissible_mean hf hn hs,?_⟩
  intro m hm
  obtain ⟨a,c,⟨ha,he⟩,⟨hc,hg⟩,hr,hl⟩ := BL.log_region hn hk hm
  obtain ⟨h₃,h₄⟩ := HD.parameters hn hm
  obtain ⟨hp,hq,hu,hv⟩ := HD.log_endpoints hn ha hc he hg
  obtain ⟨l,u,⟨hll,_,hpl,hml,hvl⟩,⟨hlu,_,hpu,hmu,hvu⟩,_⟩ := extremal hn hs hk ha hc hp hq
  have hh := (strict_region hll hlu hn hs ha (by simp) hc hpl hpu (hml.trans hmu.symm)).2.2
  rw [hvl,hvu,hu,hv] at hh
  exact ⟨a,c,⟨ha,he⟩,⟨hc,hg⟩,fun _ hx ht => h₃.unique ⟨hx,ht⟩ ⟨ha,he⟩,
    fun _ hx ht => h₄.unique ⟨hx,ht⟩ ⟨hc,hg⟩,hr,hh,
    by rw [hr]; exact left_mem_Icc.mpr hh.le,by rw [hr];exact right_mem_Icc.mpr hh.le,hl⟩

theorem interval_one (hk : 0 < k) (hm : m ∈ Ioo (0:ℝ) 1) :
    ∃ a > 0, 1-m = HD.deficit 1 a ∧
      Region 1 0 k m = Icc (m-(a-m)*(1-m)) (2*m-m^2) := by
  obtain ⟨a,c,⟨ha,he⟩,⟨hc,hg⟩,hr,_⟩ :=
    BL.log_region (n:=1) one_pos hk (m:=m) (by simpa using hm)
  obtain ⟨_,hp,_,hv⟩ := HD.log_endpoints one_pos ha hc he hg
  rw [← hv,HD.high_dim_one hc hp] at hr
  exact ⟨a,ha,by simpa using he,by simpa using hr⟩

end Planar.JI
