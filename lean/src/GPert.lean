import GOff
open Set MeasureTheory Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Morrey

abbrev Par := Fin 2 × Fin 5 × Fin 5 × Fin 5 → ℝ
/-- the torus embedding with the constant -/
def emb (p : Plane) : Fin 5 → ℝ :=
  ![1,Real.cos (2*Real.pi*p 0),Real.sin (2*Real.pi*p 0),Real.cos (2*Real.pi*p 1),Real.sin (2*Real.pi*p 1)]
def pert (w : Par) (p : Plane) : Plane :=
  WithLp.toLp 2 fun a => ∑ i, ∑ j, ∑ k, w (a,i,j,k)*(emb p i*emb p j*emb p k)

theorem embSmooth (i : Fin 5) : ContDiff ℝ ∞ (fun p => emb p i) := by
  have h (j : Fin 2) : ContDiff ℝ ∞ (fun p : Plane => 2*Real.pi*p j) := by fun_prop
  fin_cases i
  · exact contDiff_const
  · exact (h 0).cos
  · exact (h 0).sin
  · exact (h 1).cos
  · exact (h 1).sin

theorem pertSmooth : ContDiff ℝ ∞ (fun z : Plane × Par => pert z.2 z.1) := by
  rw [contDiff_euclidean]
  intro a
  change ContDiff ℝ ∞ (fun z : Plane × Par => ∑ i, ∑ j, ∑ k, z.2 (a,i,j,k)*(emb z.1 i*emb z.1 j*emb z.1 k))
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ContDiff.sum fun k _ => ?_
  have e (i) : ContDiff ℝ ∞ (fun z : Plane × Par => emb z.1 i) := (embSmooth i).comp contDiff_fst
  have w : ContDiff ℝ ∞ (fun z : Plane × Par => z.2 (a,i,j,k)) := by fun_prop
  exact w.mul (((e i).mul (e j)).mul (e k))

theorem embPer (p : Plane) (n : Z) : emb (p+shift n) = emb p := by
  have h (j : Fin 2) : 2*Real.pi*(p+shift n) j = 2*Real.pi*p j+(n j:ℝ)*(2*Real.pi) := by
    simp only [PiLp.add_apply,shift];ring
  funext i
  unfold emb
  rw [h,h,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi,Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]

theorem pertPer (w : Par) : Periodic2 (pert w) := fun p n => by unfold pert;rw [embPer]

theorem pertAdd (w w' : Par) (s : ℝ) (p : Plane) : pert (w+s • w') p = pert w p+s • pert w' p := by
  ext a
  simp only [pert,PiLp.add_apply,PiLp.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem pertProd (l₁ l₂ l₃ : Fin 5 → ℝ) (t : Plane) : ∃ w : Par, ∀ p,
    pert w p = ((∑ i, l₁ i*emb p i)*(∑ j, l₂ j*emb p j)*(∑ k, l₃ k*emb p k)) • t := by
  refine ⟨fun x => t x.1*(l₁ x.2.1*l₂ x.2.2.1*l₃ x.2.2.2),fun p => ?_⟩
  ext a
  change ∑ i, ∑ j, ∑ k, t a*(l₁ i*l₂ j*l₃ k)*(emb p i*emb p j*emb p k) = ((∑ i, l₁ i*emb p i)*(∑ j, l₂ j*emb p j)*(∑ k, l₃ k*emb p k))*t a
  rw [Finset.sum_mul_sum,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- a trigonometric function vanishing at `p` with gradient `2π v` there -/
def wave (p v x : Plane) : ℝ := v 0*Real.sin (2*Real.pi*(x 0-p 0))+v 1*Real.sin (2*Real.pi*(x 1-p 1))

theorem waveForm (p v : Plane) : ∃ l : Fin 5 → ℝ, ∀ x, ∑ i, l i*emb x i = wave p v x := by
  refine ⟨![0,-v 0*Real.sin (2*Real.pi*p 0),v 0*Real.cos (2*Real.pi*p 0),
    -v 1*Real.sin (2*Real.pi*p 1),v 1*Real.cos (2*Real.pi*p 1)],fun x => ?_⟩
  unfold wave emb
  rw [mul_sub,mul_sub,Real.sin_sub,Real.sin_sub]
  simp [Fin.sum_univ_five];ring

theorem oneForm : ∃ l : Fin 5 → ℝ, ∀ x, ∑ i, l i*emb x i = 1 :=
  ⟨![1,0,0,0,0],fun x => by simp [Fin.sum_univ_five,emb]⟩

theorem waveSmooth (p v : Plane) : ContDiff ℝ ∞ (wave p v) := by unfold wave;fun_prop
theorem waveZero (p v : Plane) : wave p v p = 0 := by simp [wave]
theorem waveGrad (p v w : Plane) : fderiv ℝ (wave p v) p w = 2*Real.pi*(v 0*w 0+v 1*w 1) := by
  have h (j : Fin 2) : HasFDerivAt (fun x : Plane => 2*Real.pi*(x j-p j))
      ((2*Real.pi) • (EuclideanSpace.proj j : Plane →L[ℝ] ℝ)) p :=
    (((EuclideanSpace.proj j : Plane →L[ℝ] ℝ).hasFDerivAt).sub_const _).const_mul _
  have := (((h 0).sin.const_mul (v 0)).add ((h 1).sin.const_mul (v 1))).fderiv
  change fderiv ℝ (wave p v) p = _ at this
  rw [this];simp;ring

theorem pertOne (p v t : Plane) : ∃ w : Par, ∀ x, pert w x = wave p v x • t := by
  obtain ⟨l,hl⟩ := waveForm p v
  obtain ⟨o,ho⟩ := oneForm
  obtain ⟨w,hw⟩ := pertProd l o o t
  exact ⟨w,fun x => by rw [hw,hl,ho,mul_one,mul_one]⟩
theorem pertTwo (p v v' t : Plane) : ∃ w : Par, ∀ x, pert w x = (wave p v x*wave p v' x) • t := by
  obtain ⟨l,hl⟩ := waveForm p v
  obtain ⟨l',hl'⟩ := waveForm p v'
  obtain ⟨o,ho⟩ := oneForm
  obtain ⟨w,hw⟩ := pertProd l l' o t
  exact ⟨w,fun x => by rw [hw,hl,hl',ho,mul_one]⟩
theorem pertThree (p v t : Plane) : ∃ w : Par, ∀ x, pert w x = (wave p v x*wave p v x*wave p v x) • t := by
  obtain ⟨l,hl⟩ := waveForm p v
  obtain ⟨w,hw⟩ := pertProd l l l t
  exact ⟨w,fun x => by rw [hw,hl]⟩
#print axioms pertSmooth
#print axioms pertThree
