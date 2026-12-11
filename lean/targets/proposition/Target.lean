import Mathlib

def wishpool_target_prop : Prop :=
  let uniform : MeasureTheory.Measure ℝ :=
    (MeasureTheory.volume : MeasureTheory.Measure ℝ).restrict (Set.Icc 0 1)
  let cdf (μ : MeasureTheory.Measure (ℝ × ℝ)) (u v : ℝ) : ℝ :=
    (μ (Set.prod (Set.Iic u) (Set.Iic v))).toReal
  let lowerBound (t : ℝ) : ℝ :=
    (@ite ℝ (t ∈ Set.Icc 0 1) (Classical.propDecidable _)
      ((7 * t - 2 * t ^ 3) / 5) 0) +
    (@ite ℝ (t ∈ Set.Ico (-1) 0) (Classical.propDecidable _)
      ((31 * t - 11 * t ^ 3) / 20) 0)
  let phi (x : ℝ) : ℝ :=
    let n : ℝ := ((max 2 (Nat.ceil (2 / (1 + x))) : ℕ) : ℝ)
    @ite ℝ (x = -1) (Classical.propDecidable _) (-1)
      (-1 - 4 / n ^ 2 + 3 / n + 3 * x / n -
        (n - 2) * Real.rpow (n - 2 + n * x) (3 / 2) /
          (Real.sqrt 2 * n ^ 2 * Real.sqrt (n - 1)))
  ∀ μ : MeasureTheory.Measure (ℝ × ℝ),
    MeasureTheory.IsProbabilityMeasure μ →
    MeasureTheory.Measure.map Prod.fst μ = uniform →
    MeasureTheory.Measure.map Prod.snd μ = uniform →
    (∃ ψ : ℝ → ℝ,
      ContinuousOn ψ (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) ψ ∧
      AntitoneOn ψ (Set.Ici 0) ∧
      ψ 0 = 1 ∧
      (∀ t ∈ Set.Ici 0, ψ t ∈ Set.Icc 0 1) ∧
      Filter.Tendsto ψ Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ s ∈ Set.Ici 0, ∀ t ∈ Set.Ici 0,
        cdf μ (ψ s) (ψ t) = ψ (s + t)) →
    let τ : ℝ := 4 * MeasureTheory.integral μ (fun p => cdf μ p.1 p.2) - 1
    let ρ : ℝ := 12 * MeasureTheory.integral μ (fun p => p.1 * p.2) - 3
    lowerBound τ ≤ ρ ∧ ρ < -(phi (-τ))
