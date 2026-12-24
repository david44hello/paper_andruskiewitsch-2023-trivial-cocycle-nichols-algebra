# Kernel axiom audit

Lean reported dependencies for 11 distinct declarations in 11 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 1.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Nichols072.cor_1_2_question_25` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.cor_1_2_uniform` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.cor_3_2_nonquandle` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.cor_6_2_infinite_racks` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.lem_2_2_functoriality` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.lem_2_3_skew_deriv` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.lem_4_1_non_2_engel` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.prop_6_3_deg4_relations` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.thm_1_1_dichotomy` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.thm_3_1_diag_2d` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Nichols072.thm_4_2_quandle_recursion` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
