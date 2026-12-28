import VSmall
import VLower

noncomputable section
open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal Classical
namespace Planar.V
open BP Ref ND Dimension
variable {n : ℕ} {s c m x y d ε : ℝ} {f : Space n → ℝ}


def attainable (n : ℕ) (s ε : ℝ) (P : ℝ → Prop) :=
  {v : ℝ | ∃ f : Space n → ℝ, Law s f ∧ P (M f) ∧ errorV s f ≤ ε ∧ TD.dist s f = v}

def modulus (n : ℕ) (s ε : ℝ) (P : ℝ → Prop) := sSup (attainable n s ε P)

theorem bounded (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : FlatScale n s) (hcmp : Compare n s) {b : ℝ} (hb : constant n s < b) (P : ℝ → Prop) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ v ∈ attainable n s ε P, v ≤ b * root n ε := by
  have hbp := (constant_pos hn hs).trans hb
  obtain ⟨δ,hδ,hf⟩ := near_estimate hn hs h hcmp hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (eventually_lt_nhds hδ)] with ε hε he v hv
  obtain ⟨f,hg,_,hle,rfl⟩ := hv
  have hn' : 0 ≤ errorV s f := sub_nonneg.mpr (hg.var_sharp hn hs).1
  rcases hn'.eq_or_lt with hz|hp
  · rw [(zero_dist hg hn hs).mpr hz.symm]
    exact (mul_pos hbp (root_pos n hε)).le
  exact (hf f hg hp (hle.trans_lt he)).trans
    (mul_le_mul_of_nonneg_left (root_mono n hp.le hle) hbp.le)

theorem modulus_limit_of (hn : 0 < n) (hs : 0 < 1+(n:ℝ)*s)
    (h : FlatScale n s) (hcmp : Compare n s) (P : ℝ → Prop) (hm : 0 < m) (hp : P m) :
    Tendsto (fun ε => modulus n s ε P / root n ε) (𝓝[>] 0) (𝓝 (constant n s)) := by
  have lo := fun a ha => realizing hn hs h hm (a:=a) ha
  have hi := fun b hb => bounded hn hs h hcmp (b:=b) hb P
  have hit : ∀ ε (f : Space n → ℝ), Law s f → M f = m → errorV s f = ε → TD.dist s f ∈ attainable n s ε P :=
    fun _ f hf he hg => ⟨f,hf,he.symm ▸ hp,hg.le,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin,lo a ha,hi _ (lt_add_one _)] with ε hε hl hu
    obtain ⟨f,hf,he,hg,ht⟩ := hl
    exact ht.trans_le (div_le_div_of_nonneg_right (le_csSup
      ⟨_,fun _ hv => hu _ hv⟩ (hit ε f hf he hg)) (root_pos n hε).le)
  intro b hb
  obtain ⟨c,hc,he⟩ := exists_between hb
  filter_upwards [self_mem_nhdsWithin,lo _ (constant_pos hn hs),hi c hc] with ε hε hl hu
  obtain ⟨f,hf,hM,hg,_⟩ := hl
  have hr := root_pos n (show 0 < ε from hε)
  exact lt_of_le_of_lt ((div_le_iff₀ hr).mpr
    (csSup_le (show (attainable n s ε P).Nonempty from ⟨_,hit ε f hf hM hg⟩) hu)) he

end Planar.V
