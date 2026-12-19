import Mathlib
import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  intro h
  let uniform : MeasureTheory.Measure ℝ :=
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 1)
  let f : ℝ → ℝ × ℝ := fun x => (x, 1 - x)
  let μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.Measure.map f uniform
  have hf_cont : Continuous f := continuous_id.prodMk (continuous_const.sub continuous_id)
  have hf_meas : Measurable f := hf_cont.measurable
  have h_vol_Icc : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc 0 1) = 1 := by
    rw [Real.volume_Icc]
    norm_num
  have h_prob_μ : MeasureTheory.IsProbabilityMeasure μ :=
    ⟨by
      rw [MeasureTheory.Measure.map_apply hf_meas MeasurableSet.univ]
      simp [uniform, h_vol_Icc]⟩
  have h_fst : MeasureTheory.Measure.map Prod.fst μ = uniform := by
    rw [MeasureTheory.Measure.map_map measurable_fst hf_meas]
    exact MeasureTheory.Measure.map_id
  have h_snd : MeasureTheory.Measure.map Prod.snd μ = uniform := by
    rw [MeasureTheory.Measure.map_map measurable_snd hf_meas]
    have hcomp : Prod.snd ∘ f = fun x : ℝ => 1 - x := rfl
    rw [hcomp]
    have hg_meas : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
    have hadd_meas : Measurable (fun y : ℝ => 1 + y) := measurable_const.add measurable_id
    ext s hs
    rw [MeasureTheory.Measure.map_apply hg_meas hs]
    rw [MeasureTheory.Measure.restrict_apply (hg_meas hs)]
    rw [MeasureTheory.Measure.restrict_apply hs]
    have hset : ((fun x : ℝ => 1 - x) ⁻¹' s) ∩ Set.Icc (0 : ℝ) 1 =
        (fun x : ℝ => 1 - x) ⁻¹' (s ∩ Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      constructor
      · rintro ⟨hx1, hx2, hx3⟩
        exact ⟨hx1, by linarith, by linarith⟩
      · rintro ⟨hx1, hx2, hx3⟩
        exact ⟨hx1, by linarith, by linarith⟩
    rw [hset]
    have hmap : MeasureTheory.Measure.map (fun x : ℝ => 1 - x)
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) = MeasureTheory.volume := by
      have heq : (fun x : ℝ => 1 - x) = (fun y : ℝ => 1 + y) ∘ (fun x : ℝ => -x) := by
        ext x
        dsimp only [Function.comp_apply]
        ring
      rw [heq, ← MeasureTheory.Measure.map_map hadd_meas measurable_neg]
      rw [MeasureTheory.Measure.map_neg_eq_self]
      exact MeasureTheory.map_add_left_eq_self MeasureTheory.volume 1
    rw [← MeasureTheory.Measure.map_apply hg_meas (hs.inter measurableSet_Icc), hmap]
  have h_cdf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      (μ (Set.prod (Set.Iic u) (Set.Iic v))).toReal = max (u + v - 1) 0 := by
    intro u hu v hv
    have hmeas : MeasurableSet (Set.prod (Set.Iic u) (Set.Iic v)) :=
      measurableSet_Iic.prod measurableSet_Iic
    rw [MeasureTheory.Measure.map_apply hf_meas hmeas]
    rw [MeasureTheory.Measure.restrict_apply (hf_meas hmeas)]
    have hset : f ⁻¹' (Set.prod (Set.Iic u) (Set.Iic v)) ∩ Set.Icc (0 : ℝ) 1 =
        Set.Icc (1 - v) u := by
      ext x
      constructor
      · rintro ⟨⟨hx1, hx2⟩, _, _⟩
        change x ≤ u at hx1
        change 1 - x ≤ v at hx2
        exact ⟨by linarith, hx1⟩
      · rintro ⟨hx1, hx2⟩
        refine ⟨⟨hx2, ?_⟩, by linarith [hv.2], by linarith [hu.2]⟩
        change 1 - x ≤ v
        linarith
    rw [hset, Real.volume_Icc]
    have hsub : u - (1 - v) = u + v - 1 := by ring
    rw [hsub]
    by_cases hpos : 0 ≤ u + v - 1
    · rw [ENNReal.toReal_ofReal hpos, max_eq_left hpos]
    · have hneg : u + v - 1 ≤ 0 := le_of_not_ge hpos
      rw [ENNReal.ofReal_of_nonpos hneg, ENNReal.toReal_zero, max_eq_right hneg]
  have h_arch : ∃ ψ : ℝ → ℝ,
      ContinuousOn ψ (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) ψ ∧
      AntitoneOn ψ (Set.Ici 0) ∧
      ψ 0 = 1 ∧
      (∀ t ∈ Set.Ici 0, ψ t ∈ Set.Icc 0 1) ∧
      Filter.Tendsto ψ Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ s ∈ Set.Ici 0, ∀ t ∈ Set.Ici 0,
        (μ (Set.prod (Set.Iic (ψ s)) (Set.Iic (ψ t)))).toReal = ψ (s + t) := by
    refine ⟨fun t => max (1 - t) 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((continuous_const.sub continuous_id).max continuous_const).continuousOn
    · refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul]
      refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
      have hx : 1 - x ≤ max (1 - x) 0 := le_max_left _ _
      have hy : 1 - y ≤ max (1 - y) 0 := le_max_left _ _
      have h1 : a * (1 - x) ≤ a * max (1 - x) 0 := mul_le_mul_of_nonneg_left hx ha
      have h2 : b * (1 - y) ≤ b * max (1 - y) 0 := mul_le_mul_of_nonneg_left hy hb
      nlinarith
    · intro x _ y _ hxy
      exact max_le_max (by linarith) le_rfl
    · norm_num
    · intro t ht
      exact ⟨le_max_right _ _, max_le (by linarith [Set.mem_Ici.mp ht]) (by norm_num)⟩
    · refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩)
      exact (max_eq_right (by linarith : 1 - t ≤ 0)).symm
    · intro s hs t ht
      dsimp only
      have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
      have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
      have hu : max (1 - s) 0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
      have hv : max (1 - t) 0 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
      rw [h_cdf _ hu _ hv]
      rcases le_total s 1 with hs1 | hs1 <;> rcases le_total t 1 with ht1 | ht1
      · rw [max_eq_left (by linarith : (0 : ℝ) ≤ 1 - s),
            max_eq_left (by linarith : (0 : ℝ) ≤ 1 - t)]
        congr 1
        ring
      · rw [max_eq_right (by linarith : 1 - t ≤ 0)]
        rw [max_eq_right (by linarith [max_le (by linarith : 1 - s ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)] :
          max (1 - s) 0 + 0 - 1 ≤ 0)]
        rw [max_eq_right (by linarith : 1 - (s + t) ≤ 0)]
      · rw [max_eq_right (by linarith : 1 - s ≤ 0)]
        rw [max_eq_right (by linarith [max_le (by linarith : 1 - t ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)] :
          0 + max (1 - t) 0 - 1 ≤ 0)]
        rw [max_eq_right (by linarith : 1 - (s + t) ≤ 0)]
      · rw [max_eq_right (by linarith : 1 - s ≤ 0),
            max_eq_right (by linarith : 1 - t ≤ 0)]
        rw [max_eq_right (by linarith : (0 : ℝ) + 0 - 1 ≤ 0)]
        rw [max_eq_right (by linarith : 1 - (s + t) ≤ 0)]
  have h_res := h μ h_prob_μ h_fst h_snd h_arch
  have h_ae_zero : ∀ᵐ p ∂μ, (μ (Set.prod (Set.Iic p.1) (Set.Iic p.2))).toReal = 0 := by
    let S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = 1 - p.1}
    have hS_closed : IsClosed S :=
      (isClosed_Icc.preimage continuous_fst).inter
        (isClosed_eq continuous_snd (continuous_const.sub continuous_fst))
    have hS_compl : μ Sᶜ = 0 := by
      rw [MeasureTheory.Measure.map_apply hf_meas hS_closed.measurableSet.compl]
      rw [MeasureTheory.Measure.restrict_apply (hf_meas hS_closed.measurableSet.compl)]
      have hempty : f ⁻¹' Sᶜ ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
        ext x
        simp [S, f]
      rw [hempty, MeasureTheory.measure_empty]
    have hS_ae : ∀ᵐ p ∂μ, p ∈ S := by
      rw [MeasureTheory.ae_iff]
      exact hS_compl
    filter_upwards [hS_ae] with p hp
    have hu : p.1 ∈ Set.Icc (0 : ℝ) 1 := hp.1
    have hv : p.2 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hp.2]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [h_cdf p.1 hu p.2 hv, hp.2]
    norm_num
  have h_int_cdf : MeasureTheory.integral μ
      (fun p => (μ (Set.prod (Set.Iic p.1) (Set.Iic p.2))).toReal) = 0 := by
    rw [MeasureTheory.integral_congr_ae h_ae_zero, MeasureTheory.integral_zero]
  have h_int_prod : MeasureTheory.integral μ (fun p => p.1 * p.2) = 1 / 6 := by
    have hprod_meas : MeasureTheory.AEStronglyMeasurable (fun p : ℝ × ℝ => p.1 * p.2) μ :=
      (continuous_fst.mul continuous_snd).aestronglyMeasurable
    rw [MeasureTheory.integral_map hf_meas.aemeasurable hprod_meas]
    change MeasureTheory.integral
      ((MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 1))
      (fun x : ℝ => x * (1 - x)) = 1 / 6
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hfun : (fun x : ℝ => x * (1 - x)) = (fun x : ℝ => x - x ^ 2) := by
      ext x
      ring
    have hint1 : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun x : ℝ => x ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_pow 2).intervalIntegrable 0 1
    rw [hfun, intervalIntegral.integral_sub hint1 hint2]
    rw [integral_id, integral_pow]
    norm_num
  have h_upper := h_res.2
  dsimp only at h_upper
  rw [h_int_cdf, h_int_prod] at h_upper
  have h_ceil : Nat.ceil ((2 : ℝ) / (1 + -(4 * 0 - 1))) = 1 := by
    have h1 : (2 : ℝ) / (1 + -(4 * 0 - 1)) = 1 := by norm_num
    rw [h1]
    norm_num
  rw [h_ceil] at h_upper
  split_ifs at h_upper with h_eq
  · norm_num at h_eq
  · norm_num at h_upper
