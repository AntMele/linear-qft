import LinearQFT.Paper.Preparation
import LinearQFT.BitCode.Explicit

/-!
The same two finite programs serve every batch size, word width and
requested accuracy. They give the uniform forms of Lemmas IV.1 and IV.4.
-/

namespace LinearQFT
open Factory Decoder

theorem uniform_factory :
    ∃ (S : Setup) (E : Explicit S.family),
      S.family.d = 1024 ∧ S.family.ratio = 4 ∧
      (∀ t p : ℕ, 0 < p → DecodingBound E t p) ∧
      (∀ (p Q : ℕ) (ε : ℝ), 0 < p → 0 < Q → 0 < ε → ε ≤ 1 →
        PreparationBound S E p Q ε) := by
  obtain ⟨K⟩ := Expanders.seed_exists
  let S := Setup.ofFamily K.family
  let E : Explicit S.family := BitCode.explicit K
  exact ⟨S,E,rfl,rfl,modular_recovery_with_space E,
    fun _ _ _ hp hQ hε h1 => choi_preparation S E hp hQ hε h1⟩

end LinearQFT
