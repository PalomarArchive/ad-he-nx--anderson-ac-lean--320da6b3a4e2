module

public import General.LemmaTwo
public import General.Box

-- Adapted for Lean 4.35.0 using explicit module visibility.
@[expose] public section
/-! The common probability space for the preliminary deletion pass and
the ordinary reveals. All randomness at a site is sampled independently
of every other site. No comparison of product densities enters the proof. -/
noncomputable section
namespace Anderson
open MeasureTheory Set ProbabilityTheory Seeds
open scoped ENNReal

structure Split (P : Law) (p : ℝ) where
  hp : 0 < p
  small : p < 1
  ρ : Law
  τ : Law
  C : ℝ
  pos : 0 < C
  mix : P.μ = ENNReal.ofReal (1-p) • ρ.μ + ENNReal.ofReal p • τ.μ
  ρm : ρ.mean = 0
  τm : τ.mean = 0
  ρv : ρ.variance = 1
  τv : τ.variance = 1
  reveal : Realization ρ C

theorem has_split (P : Law) (hm : P.mean = 0) (hv : P.variance = 1)
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) : Nonempty (Split P p) := by
  obtain ⟨ρ,τ,C,mix,ρm,τm,ρv,τv,pos,⟨w⟩⟩ := lemmaTwo P hm hv p hp hp'
  exact ⟨⟨hp,hp',ρ,τ,C,pos,mix,ρm,τm,ρv,τv,w⟩⟩

namespace Split
variable {P : Law} {p : ℝ} (W : Split P p)

abbrev Input := ℝ × ℝ × Stream
def site : Measure Input := unitSeed.prod (W.τ.μ.prod streamLaw)
instance : IsProbabilityMeasure W.site := by unfold site; infer_instance

def tag (p : ℝ) := Ioc (0:ℝ) p
def tagged (p : ℝ) : Set Input := Prod.fst ⁻¹' tag p

theorem tag_meas (p : ℝ) : MeasurableSet (tag p) := measurableSet_Ioc
theorem tagged_meas (p : ℝ) : MeasurableSet (tagged p) := (tag_meas p).preimage measurable_fst

include W in
theorem tag_mass : unitSeed (tag p) = ENNReal.ofReal p := by
  rw [unitSeed, Measure.restrict_apply (tag_meas p), tag, inter_eq_left.mpr
    (Ioc_subset_Ioc_right W.small.le),Real.volume_Ioc,sub_zero]

include W in
theorem clear_mass : unitSeed (tag p)ᶜ = ENNReal.ofReal (1-p) := by
  rw [measure_compl (tag_meas p) (measure_ne_top _ _), measure_univ, tag_mass W,
    ENNReal.ofReal_sub _ W.hp.le, ENNReal.ofReal_one]

theorem tagged_mass : W.site (tagged p) = ENNReal.ofReal p := by
  have he : tagged p = tag p ×ˢ (univ : Set (ℝ × Stream)) := by ext; simp [tagged]
  rw [he,site,Measure.prod_prod,measure_univ,mul_one,tag_mass W]

def sample (z : Input) : ℝ := by
  classical
  exact if z ∈ tagged p then z.2.1 else W.reveal.X z.2.2

theorem sample_meas : Measurable W.sample := by
  classical
  unfold sample
  exact Measurable.ite (tagged_meas p) (measurable_fst.comp measurable_snd)
    (W.reveal.sample.measurable.comp (measurable_snd.comp measurable_snd))

theorem sample_distribution : W.site.map W.sample = P.μ := by
  classical
  ext B hB
  let L := (tag p)ᶜ ×ˢ ((univ : Set ℝ) ×ˢ (W.reveal.X ⁻¹' B))
  let R := tag p ×ˢ (B ×ˢ (univ : Set Stream))
  have he : W.sample ⁻¹' B = L ∪ R := by
    ext z
    by_cases h : z.1 ∈ tag p <;> simp [sample,tagged,L,R,h]
  have hd : Disjoint L R := disjoint_left.mpr fun _ hl hr => hl.1 hr.1
  have hr : MeasurableSet R := (tag_meas p).prod (hB.prod MeasurableSet.univ)
  rw [Measure.map_apply W.sample_meas hB, he, measure_union hd hr, W.mix,
    Measure.add_apply, Measure.smul_apply, Measure.smul_apply,smul_eq_mul,smul_eq_mul]
  unfold site L R
  rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,
    W.tag_mass,W.clear_mass,measure_univ,measure_univ,one_mul,mul_one,
    ← Measure.map_apply W.reveal.sample.measurable hB, W.reveal.sample.map_eq]

theorem real_sample : MeasurePreserving W.sample W.site P.μ :=
  ⟨W.sample_meas, W.sample_distribution⟩

def packed (z : Input) : OAI.Anderson.SingleSite := P.pack (W.sample z)

theorem packed_sample : MeasurePreserving W.packed W.site (@OAI.Anderson.boxSite P.boxed) :=
  (show MeasurePreserving P.pack P.μ (@OAI.Anderson.boxSite P.boxed) from
    ⟨P.pack_meas,rfl⟩).comp W.real_sample

def ensemble (ι : Type) : Measure (ι → Input) := Measure.infinitePi fun _ : ι => W.site

instance (ι : Type) : IsProbabilityMeasure (W.ensemble ι) := by unfold ensemble; infer_instance

theorem iid (ι : Type) : iIndepFun (fun (i : ι) (ω : ι → Input) => ω i) (W.ensemble ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => W.site) (X := fun _ => id) (fun _ => measurable_id)

theorem coordinate (ι : Type) (i : ι) : (W.ensemble ι).map (fun ω => ω i) = W.site :=
  Measure.infinitePi_map_eval (fun _ : ι => W.site) i

theorem iid_sample (ι : Type) :
    MeasurePreserving (fun ω : ι → Input => fun i => W.sample (ω i))
      (W.ensemble ι) (Measure.infinitePi fun _ : ι => P.μ) where
  measurable := Measurable.of_eval fun i => W.sample_meas.comp (measurable_pi_apply i)
  map_eq := by
    unfold ensemble
    rw [Measure.infinitePi_map_pi (f := fun _ => W.sample) _ (fun _ => W.sample_meas)]
    simp_rw [W.sample_distribution]

def field (d m : ℕ) (ω : OAI.Anderson.Torus d m → Input) :
    OAI.Anderson.TorusConfiguration d m := fun i => W.packed (ω i)

theorem true_field (d m : ℕ) :
    MeasurePreserving (W.field d m) (W.ensemble (OAI.Anderson.Torus d m))
      (@OAI.Anderson.boxTorusLaw P.boxed d m) where
  measurable := Measurable.of_eval fun i => W.packed_sample.measurable.comp (measurable_pi_apply i)
  map_eq := by
    unfold ensemble field
    rw [Measure.infinitePi_map_pi (f := fun _ => W.packed) _ (fun _ => W.packed_sample.measurable)]
    simp_rw [W.packed_sample.map_eq, Measure.infinitePi_eq_pi]
    rfl

end Split
end Anderson
